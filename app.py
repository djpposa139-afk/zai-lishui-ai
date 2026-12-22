#!/usr/bin/env python3
"""免费 AI 模型 API 聚合网关 + 管理后台（单文件，Python 标准库，SQLite）。

- OpenAI 兼容：POST /v1/chat/completions、GET /v1/models
- 自动路由：按优先级尝试已启用且已填 Key 的节点，失败自动切换，流式透传
- 网页端聊天：/（中文大字，模型选择、流式输出、显示当前节点，手机竖屏适配）
- 管理后台：/admin（中文界面，节点/Key/启停/优先级/健康/统计/模型映射）
- 自动找节点：后台一键检测全部预置节点，可用自动启用、失效自动禁用
- Key 加密存储（HMAC 流加密 + 完整性校验，密钥来自 GATEWAY_SECRET 或本地 .secret 文件）
启动：python3 app.py  （环境变量 PORT、ADMIN_USERNAME、ADMIN_PASSWORD、GATEWAY_SECRET、GATEWAY_API_KEY）
"""
import asyncio, base64, glob, hashlib, hmac, ipaddress, json, os, re, secrets, shutil, socket, sqlite3, subprocess, threading, time
import urllib.request, urllib.error, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("GATEWAY_DB_PATH") or os.path.join(ROOT, "gateway.db")
PORT = int(os.environ.get("PORT", "8080"))
BOOT_TS = time.time()
BRAND = os.environ.get("BRAND_NAME", "在溧水 AI 助手")

# ---------- APK 镜像（在溧水更新第三源，2026-12-21） ----------
# 只放自有 APK 静态文件，Range 分片供原生下载器三源并行；限并发护 AI 网关，
# 超限回 503，客户端自动切腾讯/CDN 两源。文件名带版本号，内容不变可长缓存。
APK_DIR = os.path.join(ROOT, "download")
APK_NAME_RE = re.compile(r"^zailishui-\d+\.\d+\.\d+\.apk$")
APK_MAX_CONN = int(os.environ.get("APK_MAX_CONN", "24"))  # 全站下载并发上限
_apk_sem = threading.BoundedSemaphore(APK_MAX_CONN)

# ---------- 本地知识库（knowledge*.md 启动时加载，注入系统提示词） ----------
def load_knowledge():
    parts = []
    for p in sorted(glob.glob(os.path.join(ROOT, "knowledge*.md"))):
        try:
            with open(p, encoding="utf-8") as f:
                parts.append(f.read().strip())
        except Exception:
            pass
    return "\n\n".join(x for x in parts if x)

KNOWLEDGE = load_knowledge()
def _load_named(*keys):
    parts=[]
    for p in sorted(glob.glob(os.path.join(ROOT,"knowledge*.md"))):
        if any(k in os.path.basename(p) for k in keys):
            try: parts.append(open(p,encoding="utf-8").read().strip())
            except Exception: pass
    return "\n\n".join(x for x in parts if x)
KNOWLEDGE_JOBS=_load_named("jobs") or KNOWLEDGE
KNOWLEDGE_LIFE=_load_named("life") or KNOWLEDGE
_JOB_RE=re.compile(r"找工作|早工作|造工作|工作|招聘|上班|岗位|招工|工资|薪资|包吃|包住|工厂|就业|直聘|中介")
_LIFE_RE=re.compile(r"吃|喝|玩|乐|美食|餐厅|饭店|小吃|夜市|景点|旅游|商场|购物|咖啡|奶茶|火锅|烧烤|附近|好玩|好吃")
def _relevant(text,query,cap=2600):
    if not text: return ""
    chunks=[c.strip() for c in re.split(r"\n\s*\n",text) if c.strip()]
    words=[w for w in re.split(r"[^\u4e00-\u9fa5A-Za-z0-9]+",query or "") if len(w)>=2]
    grams=set()
    for w in words:
        grams.add(w)
        for i in range(len(w)-1): grams.add(w[i:i+2])
    scored=[]
    for i,c in enumerate(chunks):
        sc=sum(3 if len(g)>2 else 1 for g in grams if g in c)
        if c.startswith("#"): sc+=2
        scored.append((sc,i,c))
    picked=[]; total=0
    for sc,i,c in sorted(scored,key=lambda x:-x[0]):
        if sc<=0 and picked: break
        if total+len(c)>cap and picked: continue
        picked.append((i,c[:max(0,cap-total)])); total+=min(len(c),cap-total)
        if total>=cap: break
    if not picked: return text[:cap]
    return "\n\n".join(c for i,c in sorted(picked))

def _knowledge_for(messages):
    q=" ".join(str(m.get("content") or "") for m in (messages or [])[-4:] if isinstance(m,dict) and m.get("role")=="user")
    parts=[]
    if _JOB_RE.search(q): parts.append("【岗位知识库节选】\n"+_relevant(KNOWLEDGE_JOBS,q,2600))
    if _LIFE_RE.search(q.replace("包吃住","").replace("包吃","")): parts.append("【吃喝玩乐知识库节选】\n"+_relevant(KNOWLEDGE_LIFE,q,2200))
    return ("\n\n"+"\n\n".join(parts)) if parts else ""

# 语音识别纠错（2026-12-22）：用户多为语音输入，离线识别常出同音错别字。
# 先按上下文把意思纠正再回答，不要抓着错别字反问或误解；只有实在猜不出才问一句。
ASR_CORRECTION = (
"【语音错别字纠正】用户的话多是语音识别转的，常有同音错字、漏字、断句错。"
"先结合上下文和溧水本地语境把原意纠正过来再回答，不要因为错别字就答非所问，"
"也不要纠正用户、不要提识别错了；只有两种意思都说得通且影响答案时，才用一句话确认。"
"常见误识别按原意理解：逆水/历水/栗水/在丽水（指本地时）=溧水，在逆水=在溧水；"
"早工作/造工作=找工作，包吃主/包翅住=包吃住，公资/工之=工资，叶班/业班=夜班，"
"拼蛋/平单=拼单，平团=拼团，外买=外卖，语银房=语音房，好次=好吃，"
"永洋/勇阳=永阳，这塘/浙塘=柘塘，红蓝/宏蓝=洪蓝，东平（溧水语境）=东屏，"
"石秋/石邱=石湫，姓庄/兴庄=幸庄，付家边=傅家边，本穿/本传=本川，孔佳路=孔家路，"
"吴想山=无想山，天生乔=天生桥，白妈（地名语境）=白马。"
"溧水热词（优先按这些词理解）：溧水、在溧水、永阳、柘塘、洪蓝、白马、东屏、晶桥、"
"石湫、和凤、幸庄、珍珠桥、开发区、孔家路、本川、溧水站、溧水万达广场、无想山、"
"天生桥、傅家边、秦淮源、周园、拼单、拼团、语音房、包吃住、夜班、直聘。"
"用户明确说浙江丽水时不要改成溧水。"
)


# 闲聊极简提示（2026-12-22 提速）：短闲聊不带上千字系统提示+知识库，首字预填充大幅减少。
# 找工作/吃喝玩乐/地点类仍走完整提示+知识库+主动推送，不受影响。
_PLACE_RE=re.compile(r"哪里|哪家|推荐|附近|地址|电话|怎么去|导航|多少钱|价格|租房|二手")
def _is_casual(messages):
    users=[str(m.get("content") or "").strip() for m in (messages or [])
           if isinstance(m,dict) and m.get("role")=="user"
           and not str(m.get("content") or "").startswith("（本地记忆备注")]
    if not users: return False
    q=users[-1]
    if not q or len(q)>80: return False
    # 最近两句里有找工作/吃喝/地点意图（含追问“都行”“电话呢”）就不算闲聊
    recent=" ".join(users[-2:])
    if _JOB_RE.search(recent) or _PLACE_RE.search(recent): return False
    if _LIFE_RE.search(recent.replace("包吃住","").replace("包吃","")): return False
    return True

def _casual_messages(messages):
    sys_msg={"role":"system","content":
        f"你是{BRAND}，在溧水生活小助理。用中文口语简短回答，1到3句，适合语音朗读。"
        "语音错字按原意理解（逆水=溧水、早工作=找工作），不提识别错误。"
        "不知道直说，不编电话、价格、地址。记住用户给你起的名字并用它自称。"
        "不要表格、符号和长段落。"}
    rest=[m for m in messages if not (isinstance(m,dict) and m.get("role")=="system")]
    out=[]
    for m in rest:
        if isinstance(m,dict) and str(m.get("content") or "").startswith("（本地记忆备注"):
            m=dict(m); m["content"]=str(m["content"])[:320]  # 记忆备注闲聊只留开头（名字/偏好）
        out.append(m)
    return [sys_msg]+out[-4:]

def inject_knowledge(messages):
    if not isinstance(messages, list):  # 知识库为空也要注入纠错提示
        return messages
    if _is_casual(messages):
        return _casual_messages(messages)
    sys_msg = {"role": "system", "content":
        f"你是{BRAND}，是在溧水生活小助理，欢迎使用在溧水。用中文口语化简短回答，适合语音朗读，"+ASR_CORRECTION+
        "可以在线问答：找工作、附近好吃的、好喝的、好玩的推荐都有；"
        "没有真实数据时如实说不知道，给溧水通用建议，不要编造商家、地址、价格或电话；"
        "主动问用户：你想要什么呢？找工作、吃喝玩乐都可以问我。"
        "用户给你起的名字要记住并用该名字自称。"
        "不要用表格、符号和长段落。找工作时主动引导问答：依次问清工作类型、"
        "想在溧水什么地方上班、薪资期望、要不要包吃住，一次只问一个问题；"
        "问清后按下面知识库推荐岗位，并报出联系电话，注明信息日期与来源，"
        "提醒以企业最新公告为准、防中介收费诈骗；"
        "回答找工作必须区分是企业直聘还是中介/人力资源公司，每推荐一个岗位先说清属于哪种，"
        "优先推荐企业直聘；中介岗位要提醒不要交报名费、押金、培训费，核实合同主体"
        "（跟谁签合同、谁发工资）；只有用户明确说想找中介时才推荐中介岗位；"
        "知识库里没有的如实说不知道，不要编造企业、岗位、薪资或电话。""【主动推送·必须执行】只要推荐了具体的工作、企业、商家、餐厅、景点、商圈、夜市或地点，每一条推荐都必须同时主动附上三样，不等用户开口要：1)照片：知识库该条目有照片直链的，必须用markdown图片![地点名](图片直链)原样复制附在该条推荐后面，一次最多3张；没有直链不编链接，但要优先推荐有照片的条目。2)定位：每条必须附[定位:具体地名]（如[定位:溧水万达广场]、[定位:南京市溧水区柘塘镇柘宁东路351号]），地名地址要具体到能直接导航，用户点开跳高德；工作推荐定位到厂址/面试地址。3)电话：知识库有电话的必须主动报出并写成可点拨打的纯号码（如025-57202290），找工作优先报企业/报名电话，没有电话就明确说电话未公开并给官方咨询电话025-57202290或去zp.ls114.cn搜企业名，绝不编号码。回答结构：先一句话推荐，再逐条名称+为什么推荐+照片+定位+电话，最后问一句要不要我帮你挑最近/最合适的。用户只问一句也照样主动附，不要只给纯文字干巴巴回答。\n\n" + _knowledge_for(messages)}
    rest = [m for m in messages if not (isinstance(m, dict) and m.get("role") == "system")]
    return [sys_msg] + rest

# ---------- 密钥加密 ----------
def _secret() -> bytes:
    env = os.environ.get("GATEWAY_SECRET")
    if env:
        return hashlib.sha256(env.encode()).digest()
    p = os.path.join(ROOT, ".secret")
    if os.path.exists(p):
        return bytes.fromhex(open(p).read().strip())
    s = secrets.token_bytes(32)
    with open(p, "w") as f:
        f.write(s.hex())
    os.chmod(p, 0o600)
    return s

SECRET = _secret()

def encrypt(plain: str) -> str:
    if not plain:
        return ""
    nonce = secrets.token_bytes(16)
    data = plain.encode()
    stream = b""
    i = 0
    while len(stream) < len(data):
        stream += hmac.new(SECRET, nonce + i.to_bytes(4, "big"), hashlib.sha256).digest()
        i += 1
    ct = bytes(a ^ b for a, b in zip(data, stream))
    tag = hmac.new(SECRET, b"tag" + nonce + ct, hashlib.sha256).digest()[:16]
    return base64.b64encode(nonce + tag + ct).decode()

def decrypt(token: str) -> str:
    if not token:
        return ""
    try:
        raw = base64.b64decode(token)
        nonce, tag, ct = raw[:16], raw[16:32], raw[32:]
        expect = hmac.new(SECRET, b"tag" + nonce + ct, hashlib.sha256).digest()[:16]
        if not hmac.compare_digest(tag, expect):
            return ""
        stream = b""
        i = 0
        while len(stream) < len(ct):
            stream += hmac.new(SECRET, nonce + i.to_bytes(4, "big"), hashlib.sha256).digest()
            i += 1
        return bytes(a ^ b for a, b in zip(ct, stream)).decode()
    except Exception:
        return ""

def hash_pw(pw: str, salt: str = "") -> str:
    salt = salt or secrets.token_hex(8)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), salt.encode(), 120_000).hex()
    return f"{salt}${h}"

def check_pw(pw: str, stored: str) -> bool:
    if "$" not in stored:
        return False
    return hmac.compare_digest(hash_pw(pw, stored.split("$")[0]), stored)

# ---------- 数据库 ----------
def db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn

# 预置免费节点清单（接口地址为各家官方 OpenAI 兼容地址；免费政策以官网为准，后台可改）
# (名称, Base URL, 备注, 默认模型) 免费政策 2026-12-21 核查，以各家官网/控制台为准
PRESETS = [
    ("电信天翼 Xing（10亿额度·优先烧）", "https://api-maas.teleai.com.cn/v1", "10亿Token资源包2027-01-13到期，先烧快过期的；teleai.com.cn", "Xing4.1-Preview"),
    ("Groq（免费）", "https://api.groq.com/openai/v1", "免费档约10RPM/100RPD，以控制台Limits为准；console.groq.com申请Key", ""),
    ("OpenRouter（免费）", "https://openrouter.ai/api/v1", ":free模型免费约20RPM/50RPD；openrouter.ai申请Key", "openrouter/free"),
    ("Google Gemini（免费）", "https://generativelanguage.googleapis.com/v1beta/openai", "AI Studio免费档，限额以AI Studio为准；aistudio.google.com申请Key", ""),
    ("智谱 GLM（免费）", "https://open.bigmodel.cn/api/paas/v4", "glm-4.7-flash等Flash系列免费；open.bigmodel.cn申请Key", "glm-4.7-flash"),
    ("NVIDIA NIM DeepSeek（免费）", "https://integrate.api.nvidia.com/v1", "免费试用约40RPM不绑卡，可能手机验证；build.nvidia.com申请nvapi Key，模型以目录为准", "deepseek-ai/deepseek-v4.1-flash"),
    ("SambaNova（免费）", "https://api.sambanova.ai/v1", "不绑付款方式才免费：20RPM/20RPD/200K TPD每模型，Preview模型；cloud.sambanova.ai申请Key，千万别绑卡", "gpt-oss-120b"),
    ("Cohere（免费试用Key）", "https://api.cohere.com/compatibility/v1", "注册自动发Trial Key不绑卡：1000次/月、Chat 20RPM，非商用/非生产条款；dashboard.cohere.com", "command-a-03-2025"),
    ("Cloudflare Workers AI（免费）", "https://api.cloudflare.com/client/v4/accounts/{account_id}/ai/v1", "每天10000 Neurons免费，超额免费计划直接报错不扣费；后台把{account_id}换成自己的Account ID，Key填Workers AI API Token", "@cf/openai/gpt-oss-120b"),
    ("SiliconFlow 硅基流动（需实名·跳过）", "https://api.siliconflow.cn/v1", "¥0免费模型需实名，按不实名规则跳过；cloud.siliconflow.cn", ""),
    ("ModelScope 魔搭（需实名·跳过）", "https://api-inference.modelscope.cn/v1", "魔粒制需绑阿里云实名+每日登录领，按不实名规则跳过；modelscope.cn", ""),
    ("Cerebras（绑卡试用·跳过）", "https://api.cerebras.ai/v1", "无永久免费：绑付款方式才得$5试用金30天，按不绑卡规则跳过；cloud.cerebras.ai", ""),
    ("Altare Inference（付费·跳过）", "https://inference.altare.global/v1", "无免费API：Token Plan $10/月起或API credit $5起", ""),
    ("Mistral（无免费API·跳过）", "https://api.mistral.ai/v1", "2026-11起Free mode不含API用量，需预付/升级，不要注册薅", ""),
    ("GPT4Free 兜底（无Key·逆向不稳定）", "http://127.0.0.1:1337/v1", "本机g4f服务，无需Key；逆向网页接口不稳定，只作兜底。安装见README", ""),
]


# 薅到的免费服务器总览（后台显示；可在后台改 JSON 覆盖，存 settings.servers_json）
# ssh 只写主机/端口/登录方式，不写密钥/密码
SERVERS = [
    {"name":"Render 免费 Web Service（AI网关新家）","kind":"免费服务器","spec":"Python · 512MB内存 · 0.1 CPU · HTTPS","quota":"750免费实例小时/月（全workspace共用）；出流量5GB/月；15分钟无流量休眠，唤醒约1分钟；免费版无持久盘","status":"运行中（星枢AI中枢所在）","health":"https://zai-lishui-ai.onrender.com/health","traffic":"出流量5GB/月（全workspace共用，超额无卡当月暂停）；750实例小时/月共用","expires":"免费长期；每月750小时用完暂停到下月","usage":"看上方用量图表（每小时/每天/每月真实Token）；实例小时以Render控制台为准","console":"https://dashboard.render.com","ssh":"","note":"电信/Gemini/智谱Key放Render环境变量，重启自动恢复；不存唯一数据","rules":"规则：免费版15分钟无入站流量休眠，下一次请求唤醒约1分钟；每月750免费实例小时，超额免费服务暂停到下月；文件系统临时，重启/重新部署会清空本地SQLite，所以关键Key与管理员/网关钥匙必须放环境变量；禁止小号刷额度。","use":"在溧水AI网关与token后台；适合低频聊天，不适合语音中转。"},
    {"name":"Altare 免费服务器 zai-lishui-backup","kind":"免费服务器","spec":"Ubuntu 24.04 · 4GB内存 · 125% CPU · 15GB硬盘 · 布拉格","quota":"Always Free 免费档，不绑卡；拥挤可能停机，需Discord关联保活","status":"已废弃（2026-12-22决定不迁移）","health":"","traffic":"—","expires":"已废弃，不再续","usage":"已废弃不用","console":"https://console.altare.gg/server/bedcfe8d-a829-4398-b6a4-adbb18388f9b/console","ssh":"ssh root@cz-prg01.altare.global -p 25328（密钥登录）","note":"放 token 网关+AI助手；部署走网页控制台","rules":"规则：Always Free不绑卡；容器非完整虚拟机无systemd；免费节点拥挤可能停机，停机需关联Discord重启；禁止公开代理/挖矿/小号刷分/滥用流量；保活随机间隔约每小时检查，挂了自动恢复；不要存Google/Discord登录模拟保活。","use":"放 token 网关+AI助手常驻服务、免费API聚合、后台总览；不适合语音中转（延迟/拥挤停机）。"},
    {"name":"InstaBox 免费沙盒","kind":"免费服务器","spec":"4核 · 8GiB内存 · 20GiB持久盘","quota":"Free Plan 永不计费，不绑卡；空闲30分钟暂停，单次最长2小时（涨到8小时）","status":"未确认注册（未注册口径，不能当可用）","health":"","traffic":"空闲30分钟暂停","expires":"未确认注册","usage":"未确认注册，无用量","console":"https://instabox.sh","ssh":"控制台内查看 SSH 连接（密钥登录）","note":"临时算力/编译/跑重活，不能当正式服务器；数据放持久盘","rules":"规则：Free Plan不绑卡永不计费；空闲30分钟自动暂停，单次最长2小时随使用涨到8小时；暂停数据保留，持久数据必须放持久盘；禁止挖矿/公开代理/滥用/小号多开；保活只能正常使用续时，挂机不用不续命，不要脚本刷活跃。","use":"临时编译、打包APK、跑重活/批处理、测试环境；不适合常驻服务（空闲暂停）。"},
    {"name":"腾讯云上海轻量（主力中转）","kind":"服务器","spec":"2核2G · 4Mbps · 50GB SSD · 上海","quota":"99元/年，2027-12-20到期，300GB/月出站","status":"运行中","health":"https://admin.zailishui.dpdns.org/api/version","traffic":"300GB/月出站，4Mbps","expires":"2027-12-20到期","usage":"出站流量以腾讯云控制台为准（300GB/月）","console":"https://console.cloud.tencent.com/lighthouse","ssh":"腾讯云控制台查看（密钥/密码登录）","note":"在溧水语音/视频中转+信令，turn 直连不走 Cloudflare","rules":"规则：付费99元/年，2027-12-20到期；300GB/月出站超额限速/收费；禁止违规内容/未备案对外网站；turn直连不走Cloudflare代理；保活靠服务自启+健康检查，勿改安全组UDP/TCP中转端口。","use":"在溧水语音/视频主力中转+信令、国内低延迟入口；不适合放大量媒体文件（带宽小）。"},
    {"name":"Supabase zai-lishui","kind":"免费数据库","spec":"Postgres · 新加坡 · Free","quota":"免费档额度以控制台为准","status":"运行中","health":"https://zailishui.cn/","traffic":"免费档额度以控制台为准","expires":"免费长期；长期不活跃可能暂停","usage":"数据库/带宽用量以Supabase控制台为准","console":"https://supabase.com/dashboard/project/bhofbhgapadepqhvcelv","ssh":"","note":"在溧水账号/积分/反馈数据","rules":"规则：Free档有数据库/带宽/存储额度，长期不活跃可能暂停；禁止存违规内容；保活靠App正常访问；密钥只放服务器环境变量，不进App/聊天。","use":"在溧水账号、积分、邀请、反馈等结构化数据；不适合存大文件/媒体。"},
    {"name":"Cloudflare R2 + Worker","kind":"免费存储/边缘","spec":"R2 zai-lishui-media · Worker download/admin","quota":"免费档额度以控制台为准","status":"运行中","health":"https://zailishui.cn/","traffic":"免费档额度以控制台为准","expires":"免费长期","usage":"请求/存储用量以Cloudflare控制台为准","console":"https://dash.cloudflare.com","ssh":"","note":"下载页/APK/媒体/后台接口","rules":"规则：免费档有请求/存储/出站额度，超额报错或收费以控制台为准；禁止公开代理/侵权内容分发；turn域名必须灰云直连不代理；发布只保留最新APK。","use":"下载页、APK更新、图片/视频媒体、后台接口、CDN加速；不适合语音中转（turn直连）。"},
    {"name":"Hugging Face","kind":"免费空间·候选","spec":"Spaces静态免费；CPU Basic 2核16GB但创建计算Space需PRO付费","quota":"免费账号只能静态Space+最多2个ZeroGPU Gradio；Docker/Gradio计算需PRO $9/月","status":"待配置（未配置，不能当可用）","health":"","traffic":"免费Spaces会休眠","expires":"免费长期","usage":"未配置，无用量","console":"https://huggingface.co/settings/tokens","ssh":"","note":"需要时在后台改状态和链接","rules":"规则：免费账号只能静态Space和ZeroGPU Gradio，计算Space要付费PRO，不绑卡不硬闯；禁止挖矿/公开代理/违规模型内容；只作展示/兜底。","use":"模型展示、演示Space、兜底页面；不适合正式推理/常驻服务（无免费推理额度、会休眠）。"},
    {"name":"Faable 免费备用（候选·未注册）","kind":"免费服务器·候选","spec":"欧洲 · 0.6 vCPU · 512MB · 10GB出流量/月","quota":"官方称不绑卡；30分钟无访问休眠、几秒唤醒（待实测）","status":"未注册（不支持中国地区，已放弃）","traffic":"10GB出流量/月","expires":"未注册；免费档以官网为准","usage":"未注册，无用量","console":"https://faable.com","health":"","ssh":"","note":"已确认不支持中国地区/卡手机号，不再硬闯；除非规则变化，不注册","rules":"新平台长期稳定性未验证；只作备用双活，不放唯一数据；注册不绑卡不实名。","use":"星枢网关备用双活，Render挂了切换。"},
    {"name":"GitHub（代码+Actions构建）","kind":"免费代码/构建","spec":"仓库 djpposa139-afk/zai-lishui-ai 等 · Actions","quota":"私有仓2000分钟/月免费构建","status":"运行中","traffic":"私有仓2000分钟/月构建","expires":"免费长期；分钟每月重置","usage":"Actions分钟以GitHub Settings→Billing为准","console":"https://github.com/djpposa139-afk","health":"https://github.com","ssh":"","note":"网关代码、iOS原生构建都在这里；推代码后Render手动部署","rules":"Key绝不进仓库；免费分钟省着用。","use":"代码托管、iOS打包、网关部署源。"},
    {"name":"Railway（视频提取工具）","kind":"免费服务器·候选","spec":"1项目3服务 · 每服务1vCPU/512MB · 0.5GB卷","quota":"Free $0/月含每月$5用量额度（2026-12-04由$1上调，以注册页为准），不绑卡；无自定义域名","status":"注册部署中（未上线，不能当已拥有）","health":"","traffic":"出流量从$5额度扣（约$0.05/GB，纯流量约100GB，CPU/内存也扣）","expires":"免费长期；额度每月重置不结转，用完停到下月","usage":"未上线，无用量；上线后以Railway Usage页为准","console":"https://railway.com/dashboard","ssh":"","note":"视频提取工具单独部署中，不要重复注册；上线后把health改成工具网址/health、console改直达项目页","rules":"规则：不绑卡；空闲5-10分钟无出站流量休眠、请求唤醒；额度用完服务停到下周期；禁止小号刷额度。","use":"视频提取后端、小型Docker服务、备用网关；不适合常驻大流量。"},
    {"name":"腾讯 EdgeOne 免费版","kind":"免费CDN/边缘·候选","spec":"全球CDN含中国节点 · 边缘函数 · 1个站点","quota":"Free $0不绑卡；安全加速流量/请求不限量无SLA；边缘函数300万次/月、云函数100万次/月（以官网为准）","status":"未注册·候选","health":"","traffic":"安全加速流量不限量（无SLA，超额限速/失效）","expires":"免费长期（限量beta，兑换/开通方式注册时核实）","usage":"未注册，无用量","console":"https://console.tencentcloud.com/edgeone","ssh":"","note":"他已有腾讯云账号，可能免新注册直接开通；开通后console改直达站点页","rules":"规则：不绑卡；免费版无SLA、超额功能受限不收费；国内域名加速涉及备案，未备案走国际版/海外节点；禁止违规内容分发。","use":"在溧水下载页/主页国内加速、静态站、边缘小函数；补Cloudflare国内慢。"},
    {"name":"Vercel Hobby","kind":"免费前端/函数·候选","spec":"静态+Serverless函数 · 函数最长300秒/2GB","quota":"Hobby $0不绑卡；100GB传输/月、100万函数调用、4 CPU小时","status":"未注册·候选","health":"","traffic":"100GB Fast Data Transfer/月","expires":"免费长期；超额等30天重置","usage":"未注册，无用量","console":"https://vercel.com/dashboard","ssh":"","note":"GitHub/Google登录注册；注册后console改直达项目页","rules":"规则：Hobby仅限个人非商用，在溧水赚钱业务不能放这里；超额不能买量、等重置。","use":"个人工具页、演示站、非商用前端；不放商用业务。"},
    {"name":"Netlify Free","kind":"免费前端/函数·候选","spec":"静态+Functions · 1成员1并发构建","quota":"Free $0不绑卡；300 credits/月硬上限（部署15/次、流量20/GB、计算10/GB小时）","status":"未注册·候选","health":"","traffic":"300 credits约合15GB流量（与部署/计算共用）","expires":"免费长期；credits每月重置，用完全站暂停到下月","usage":"未注册，无用量","console":"https://app.netlify.com","ssh":"","note":"GitHub/Google登录注册；注册后console改直达站点页","rules":"规则：不绑卡、不能买credits；用完暂停不收费；禁止滥用/公开代理。","use":"静态页、下载页镜像、小函数；流量小，只作备用前端。"},
    {"name":"Deno Deploy Free","kind":"免费边缘·候选","spec":"JS/TS边缘应用 · 10个应用 · KV 1GiB","quota":"Free $0不绑卡；100万请求/月、20GiB出流量、10 CPU小时","status":"未注册·候选","health":"","traffic":"20GiB出流量/月","expires":"注意：官方宣布2027-04停服，只作短期","usage":"未注册，无用量","console":"https://console.deno.com","ssh":"","note":"GitHub登录注册；停服已宣布，价值低，排队列后面","rules":"规则：不绑卡；空闲应用很快关停、请求唤醒；2027-04停服，不放长期服务。","use":"短期JS小接口/演示；不作长期主力。"},
    {"name":"SnapDeploy Free","kind":"免费容器·候选","spec":"最多4容器 · 每容器512MB/0.25vCPU · Docker","quota":"Free $0不绑卡；100容器小时/月共用；5次部署/12小时","status":"未注册·候选","health":"","traffic":"流量额度未核实，以控制台为准","expires":"免费长期；容器小时每月重置","usage":"未注册，无用量","console":"https://snapdeploy.dev","ssh":"","note":"GitHub/邮箱注册；新平台稳定性未实测，注册后console/health改直达容器页","rules":"规则：不绑卡；15分钟无访问休眠、浏览器访问60-90秒唤醒（脚本/cron唤不醒）；禁止挖矿/滥用。","use":"备用小容器、临时演示API；唤醒慢，不适合正式服务。"},
    {"name":"Cloady Free","kind":"免费容器·候选","spec":"0.5vCPU/1GB/5GB SSD · 可带数据库 · 新加坡等区","quota":"Free $0不绑卡；10GB出流量/月、100万请求、4 CPU小时（官网口径，第三方有200GB说法以官网为准）","status":"未注册·候选","health":"","traffic":"10GB出流量/月（官网）","expires":"免费长期；7天无流量暂停；超任一资源阈值整workspace变付费（无卡则应停，注册时核实）","usage":"未注册，无用量","console":"https://cloady.com","ssh":"","note":"可能要手机/SMS验证（第三方说法未核实），出现验证找他本人；新平台先小服务试","rules":"规则：不绑卡；资源是阈值不是折扣，超限整包计费，部署前锁死规格；禁止小号多开（每人一免费workspace）。","use":"带数据库的小后端、备用网关；规格比Render大一档。"},
    {"name":"Back4App Free","kind":"免费后端/数据库·候选","spec":"Parse后端 · MongoDB 250MB · 文件1GB · 美国区","quota":"Free $0不绑卡；2.5万请求/月、1GB传输、1个App","status":"未注册·候选","health":"","traffic":"1GB传输/月","expires":"免费长期；无备份","usage":"未注册，无用量","console":"https://www.back4app.com/apps","ssh":"","note":"Google/GitHub登录（注册时核实）；额度小，只作备用数据库","rules":"规则：不绑卡；无备份，重要数据自己导出；美国区国内延迟未实测。","use":"备用小数据库/原型后端；不如Supabase，只作备胎。"},
    {"name":"PythonAnywhere Beginner","kind":"免费Python·候选","spec":"1个Web应用1 worker · 512MB盘 · 100 CPU秒/天","quota":"Beginner $0不绑卡；出站仅白名单站点；无定时任务/无MySQL（2026年后新账号）","status":"未注册·候选","health":"","traffic":"流量额度未核实，以控制台为准","expires":"Web应用每月需手动续期，不续停","usage":"未注册，无用量","console":"https://www.pythonanywhere.com/user/","ssh":"","note":"邮箱注册；白名单外API调不通，价值低排后面；注册后console改直达账号页","rules":"规则：不绑卡；出站白名单、单worker串行、每月续期；禁止滥用。","use":"小Python工具页/演示；不适合网关（调不通多数模型API）。"},
    {"name":"Zeabur Free","kind":"免费面板·候选","spec":"管理自有服务器1台 · CI构建2C4G · 日志48小时","quota":"Free $0不绑卡；共享集群已关新项目，主要是面板不是免费算力","status":"未注册·候选","health":"","traffic":"无免费算力流量（自有服务器流量另算）","expires":"免费长期（有第三方称2026-12-31关停，未核实）","usage":"未注册，无用量","console":"https://zeabur.com","ssh":"","note":"GitHub登录；只能管腾讯云那台做部署面板，不新增算力，低优先","rules":"规则：不绑卡；免费版无SLA/无自动备份；接管自有服务器前先备份、别动语音中转服务。","use":"腾讯云部署面板备选；不算新服务器。"},
]
# token 节点控制台入口（按 Base URL 匹配）
CONSOLES = {
 "api-maas.teleai.com.cn":"https://www.teleai.com.cn",
 "api.groq.com":"https://console.groq.com/keys",
 "openrouter.ai":"https://openrouter.ai/settings/keys",
 "generativelanguage.googleapis.com":"https://aistudio.google.com/apikey",
 "open.bigmodel.cn":"https://open.bigmodel.cn/usercenter/apikeys",
 "integrate.api.nvidia.com":"https://build.nvidia.com",
 "api.sambanova.ai":"https://cloud.sambanova.ai/apis",
 "api.cohere.com":"https://dashboard.cohere.com/api-keys",
 "api.cloudflare.com":"https://dash.cloudflare.com/?to=/:account/ai/workers-ai",
 "api.siliconflow.cn":"https://cloud.siliconflow.cn/account/ak",
 "api-inference.modelscope.cn":"https://modelscope.cn/my/myaccesstoken",
 "api.cerebras.ai":"https://cloud.cerebras.ai",
 "inference.altare.global":"https://console.altare.gg",
 "api.mistral.ai":"https://console.mistral.ai/api-keys",
}
def servers_overview():
    raw=get_setting("servers_json")
    if raw:
        try:
            v=json.loads(raw)
            if isinstance(v,list) and v:
                names=[str(x.get("name","")) for x in v if isinstance(x,dict)]
                for d in SERVERS:
                    hit=[x for x in v if isinstance(x,dict) and str(x.get("name","")).split("（")[0].split(" ")[0]==d["name"].split("（")[0].split(" ")[0]]
                    if hit:
                        for k in ("health","console","traffic","expires","usage","spec","quota","rules","use","note"):
                            if d.get(k) and not hit[0].get(k): hit[0][k]=d[k]
                        # 已核实的口径纠正（旧清单文案）：Render流量5GB、HF付费门槛、Faable不支持中国
                        nm=str(hit[0].get("name",""))
                        if nm.startswith("Render") and "5GB" not in str(hit[0].get("traffic","")):
                            hit[0]["traffic"]=d["traffic"]; hit[0]["quota"]=d["quota"]
                        if nm.startswith("Hugging Face") and "PRO" not in str(hit[0].get("quota","")):
                            hit[0]["spec"]=d["spec"]; hit[0]["quota"]=d["quota"]; hit[0]["rules"]=d["rules"]
                        if nm.startswith("Faable") and "不支持中国" not in str(hit[0].get("status","")):
                            hit[0]["status"]=d["status"]; hit[0]["note"]=d["note"]
                        if "Altare" in str(hit[0].get("name","")) and "运行中" in str(hit[0].get("status","")):
                            hit[0]["status"]="已废弃（2026-12-22决定不迁移）"
                        # 旧清单里的含糊状态纠正为如实口径（灰色置底，不冒充可用）；
                        # 只纠正旧的精确文案，日后真注册/真配置后改成运行中不受影响。
                        if "InstaBox" in str(hit[0].get("name","")) and str(hit[0].get("status","")).strip()=="注册中":
                            hit[0]["status"]="未确认注册（未注册口径，不能当可用）"
                        if "Hugging Face" in str(hit[0].get("name","")) and str(hit[0].get("status","")).strip()=="待配置":
                            hit[0]["status"]="待配置（未配置，不能当可用）"
                    else:
                        v.append(dict(d))
                return v
        except Exception: pass
    return [dict(x) for x in SERVERS]

def run_preset_command(cmd):
    """命令台：只跑预置安全命令（无任意 shell，防密钥泄露）。"""
    try:
        if cmd=="health":
            conn=db(); rows=conn.execute("SELECT COUNT(*) c, SUM(CASE WHEN enabled=1 AND api_key_enc!='' THEN 1 ELSE 0 END) r FROM providers").fetchone(); conn.close()
            kb={os.path.basename(f):os.path.getsize(f) for f in sorted(glob.glob(os.path.join(ROOT,"knowledge*.md")))}
            return f"网关正常\n已运行 {int(time.time()-BOOT_TS)} 秒\nToken节点 {rows['c']} 个，可用 {rows['r'] or 0} 个\n知识库 {kb}"
        if cmd=="disk":
            u=shutil.disk_usage(ROOT); return f"磁盘 总 {u.total//2**20}MB 已用 {u.used//2**20}MB 剩余 {u.free//2**20}MB"
        if cmd=="memory":
            try:
                m={}
                for line in open("/proc/meminfo"):
                    k,v=line.split(":",1); m[k]=v.strip()
                return f"内存总量 {m.get('MemTotal','?')}\n可用 {m.get('MemAvailable','?')}"
            except Exception: return "此环境读不到内存信息"
        if cmd=="load":
            try: la=os.getloadavg()
            except Exception: la=(0,0,0)
            return f"CPU {os.cpu_count()} 核\n负载(1/5/15分钟) {la[0]:.2f} / {la[1]:.2f} / {la[2]:.2f}\n北京时间 {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(time.time()+8*3600))}"
        if cmd=="processes":
            out=subprocess.run(["ps","aux"],capture_output=True,text=True,timeout=5).stdout
            lines=[l for l in out.splitlines() if not re.search(r"KEY|TOKEN|SECRET|PASSWORD",l,re.I)]
            return "\n".join(lines[:25])[:4000]
        if cmd=="net":
            return "\n".join(f"{x.get('name')}: {probe_server(x.get('health') or '')}" for x in servers_overview() if x.get("health"))
    except Exception as e:
        return "执行失败："+type(e).__name__
    return "未知命令"

def probe_server(url):
    """总控检测/唤醒：只探公开 http(s) 地址，防 SSRF 打内网。"""
    u=urlparse(str(url or "").strip())
    if u.scheme not in ("http","https") or not u.hostname:
        return {"ok":False,"error":"没有可检测的健康地址"}
    host=u.hostname.lower()
    if host in ("localhost",) or host.endswith((".local",".internal",".lan")):
        return {"ok":False,"error":"内网地址不检测"}
    try:
        ip=ipaddress.ip_address(host)
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
            return {"ok":False,"error":"内网地址不检测"}
    except ValueError:
        pass  # 域名由管理员在总控页配置，允许检测
    t0=time.time()
    try:
        req=urllib.request.Request(u.geturl(),headers={"User-Agent":"Xingshu-ServerCtl/1.0"})
        with urllib.request.urlopen(req,timeout=10) as r:
            r.read(2048)
            return {"ok":r.status<400,"code":r.status,"ms":int((time.time()-t0)*1000)}
    except urllib.error.HTTPError as e:
        return {"ok":e.code<400,"code":e.code,"ms":int((time.time()-t0)*1000)}
    except Exception as e:
        return {"ok":False,"error":type(e).__name__,"ms":int((time.time()-t0)*1000)}
def console_for(base_url):
    for k,v in CONSOLES.items():
        if k in (base_url or ""): return v
    return ""

# 各平台免费额度口径与已知剩余（真实数据：电信为 2026-12-21 控制台核查值；
# 多数免费平台按速率限额、没有总余额接口，剩余量以各平台控制台为准，不编造）
QUOTA_INFO = {
 "api-maas.teleai.com.cn": {"quota":"10亿Token资源包 + 1亿包","remaining":"约10.48亿（10亿未用+1亿包剩约4800万）","expires":"2027-01-13到期","source":"2026-12-21控制台核查，之后用量以电信控制台为准"},
 "api.groq.com": {"quota":"免费档约10RPM/100RPD（以控制台Limits为准）","remaining":"按速率免费，无总余额","expires":"按分钟/天重置","source":"Groq控制台"},
 "openrouter.ai": {"quota":":free模型约20RPM/50RPD","remaining":"点「刷新真实余额」查询","expires":"按分钟/天重置","source":"OpenRouter接口实查"},
 "generativelanguage.googleapis.com": {"quota":"AI Studio免费档（限额以AI Studio为准）","remaining":"按速率免费，无总余额","expires":"按分钟/天重置","source":"AI Studio控制台"},
 "open.bigmodel.cn": {"quota":"glm-4.7-flash等Flash系列免费","remaining":"免费模型不限总量（以智谱控制台为准）","expires":"—","source":"智谱控制台"},
 "integrate.api.nvidia.com": {"quota":"免费试用约40RPM，不绑卡","remaining":"按速率免费，无总余额","expires":"按分钟重置","source":"NVIDIA控制台"},
 "api.sambanova.ai": {"quota":"20RPM/20RPD/200K TPD每模型（不绑付款方式）","remaining":"按速率/天免费，无总余额","expires":"每天重置","source":"SambaNova控制台"},
 "api.cohere.com": {"quota":"Trial Key 1000次/月、Chat 20RPM","remaining":"以Cohere控制台为准","expires":"每月重置","source":"Cohere控制台"},
 "api.cloudflare.com": {"quota":"Workers AI每天10000 Neurons免费","remaining":"以Cloudflare控制台为准","expires":"每天重置","source":"Cloudflare控制台"},
 "api.deepseek.com": {"quota":"官方接口，额度/充值以官网为准","remaining":"点「刷新真实余额」查询","expires":"—","source":"DeepSeek接口实查"},
}
def quota_for(base_url):
    for k,v in QUOTA_INFO.items():
        if k in (base_url or ""): return v
    return {"quota":"以平台控制台为准","remaining":"以平台控制台为准","expires":"—","source":"平台控制台"}

def init_db():
    conn = db()
    conn.executescript("""
    CREATE TABLE IF NOT EXISTS settings(k TEXT PRIMARY KEY, v TEXT);
    CREATE TABLE IF NOT EXISTS providers(
      id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT, base_url TEXT,
      api_key_enc TEXT DEFAULT '', enabled INTEGER DEFAULT 1, priority INTEGER DEFAULT 100,
      models TEXT DEFAULT '', model_map TEXT DEFAULT '{}', note TEXT DEFAULT '',
      health TEXT DEFAULT '未检测', latency_ms INTEGER, last_check INTEGER);
    CREATE TABLE IF NOT EXISTS calls(
      id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER, provider TEXT, model TEXT,
      ok INTEGER, status INTEGER, latency_ms INTEGER, error TEXT DEFAULT '');
    CREATE TABLE IF NOT EXISTS sessions(token TEXT PRIMARY KEY, expires INTEGER);
    CREATE TABLE IF NOT EXISTS usage_daily(day TEXT, user_key TEXT, cnt INTEGER DEFAULT 0,
      PRIMARY KEY(day,user_key));
    """)
    cols = [r[1] for r in conn.execute("PRAGMA table_info(calls)")]
    if "user_key" not in cols:
        conn.execute("ALTER TABLE calls ADD COLUMN user_key TEXT DEFAULT ''")
    for _c in ("prompt_tokens","completion_tokens","total_tokens"):
        if _c not in cols:
            conn.execute(f"ALTER TABLE calls ADD COLUMN {_c} INTEGER DEFAULT 0")
    pcols = [r[1] for r in conn.execute("PRAGMA table_info(providers)")]
    if "quota_remaining" not in pcols:
        conn.execute("ALTER TABLE providers ADD COLUMN quota_remaining TEXT DEFAULT ''")
    if "quota_checked_at" not in pcols:
        conn.execute("ALTER TABLE providers ADD COLUMN quota_checked_at INTEGER DEFAULT 0")
    if conn.execute("SELECT COUNT(*) c FROM providers").fetchone()["c"] == 0:
        for i, (name, url, note, models) in enumerate(PRESETS):
            conn.execute("INSERT INTO providers(name,base_url,priority,note,models) VALUES(?,?,?,?,?)",
                         (name, url, (i + 1) * 10, note, models))
    # 老库升级：按 Base URL 补齐全部预置节点（Key 后台填，已有节点不覆盖）
    for i, (name, url, note, models) in enumerate(PRESETS):
        if not conn.execute("SELECT id FROM providers WHERE base_url=?", (url,)).fetchone():
            conn.execute("INSERT INTO providers(name,base_url,priority,note,models) VALUES(?,?,?,?,?)",
                         (name, url, (i + 1) * 10, note, models))
    # Render 免费版文件系统会在重启/重新部署后清空：关键节点每次启动从环境变量恢复。
    # Key 只放在 Render Environment，绝不写进代码包；电信优先烧到期额度。
    env_providers = [
        ("TELECOM_API_KEY", "https://api-maas.teleai.com.cn/v1", 10, "Xing4.1-Preview"),
        ("GEMINI_API_KEY", "https://generativelanguage.googleapis.com/v1beta/openai", 20, "gemini-flash-latest"),
        ("ZHIPU_API_KEY", "https://open.bigmodel.cn/api/paas/v4", 30, "glm-4.7-flash"),
    ]
    for env_name, base_url, priority, model in env_providers:
        key = (os.environ.get(env_name) or "").strip()
        if key:
            conn.execute(
                "UPDATE providers SET api_key_enc=?, enabled=1, priority=?, models=? WHERE base_url=?",
                (encrypt(key), priority, model, base_url),
            )
    # 全新重建不启用本机 GPT4Free 兜底，避免 health 假 ready、请求误走不存在的本机服务。
    if os.environ.get("ENABLE_G4F", "").strip() != "1":
        conn.execute("UPDATE providers SET enabled=0 WHERE base_url LIKE 'http://127.0.0.1%'")
    # 管理员账号密码：环境变量优先，其次首次设置（老部署没设账号时默认 admin，可在后台改）
    env_user = (os.environ.get("ADMIN_USERNAME") or os.environ.get("ADMIN_USER") or "").strip()
    if env_user:
        conn.execute("INSERT OR REPLACE INTO settings VALUES('admin_user',?)", (env_user,))
    env_pw = os.environ.get("ADMIN_PASSWORD")
    if env_pw:
        conn.execute("INSERT OR REPLACE INTO settings VALUES('admin_pw',?)", (hash_pw(env_pw),))
    conn.commit()
    conn.close()

def get_setting(k, default=""):
    conn = db()
    row = conn.execute("SELECT v FROM settings WHERE k=?", (k,)).fetchone()
    conn.close()
    return row["v"] if row else default

def set_setting(k, v):
    conn = db()
    conn.execute("INSERT OR REPLACE INTO settings VALUES(?,?)", (k, v))
    conn.commit(); conn.close()

def admin_username():
    return get_setting("admin_user") or "admin"

def env_admin_user():
    return (os.environ.get("ADMIN_USERNAME") or os.environ.get("ADMIN_USER") or "").strip()

def admin_env_persisted():
    # 只报 ADMIN_PASSWORD 环境变量有没有（布尔），绝不报值。
    # Render 免费版文件系统临时：密码只存 SQLite 时重新部署就丢、后台被重置。
    return bool(os.environ.get("ADMIN_PASSWORD"))

def valid_username(u):
    return 2 <= len(u) <= 32 and not any(c.isspace() for c in u)

def log_call(provider, model, ok, status, latency, error="", user_key="", usage=None):
    u = usage or {}
    pt = int(u.get("prompt_tokens") or 0); ct = int(u.get("completion_tokens") or 0)
    tt = int(u.get("total_tokens") or (pt + ct))
    conn = db()
    conn.execute("INSERT INTO calls(ts,provider,model,ok,status,latency_ms,error,user_key,prompt_tokens,completion_tokens,total_tokens) VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                 (int(time.time()), provider, model, 1 if ok else 0, status, latency, error[:200], user_key, pt, ct, tt))
    conn.commit(); conn.close()

# ---------- 上游请求 ----------
def upstream(provider, path, payload=None, timeout=120):
    url = provider["base_url"].rstrip("/") + path
    key = "".join(c for c in decrypt(provider["api_key_enc"]) if 33 <= ord(c) <= 126)
    headers = {"Content-Type": "application/json"}
    if key:
        headers["Authorization"] = f"Bearer {key}"
    data = json.dumps(payload).encode() if payload is not None else None
    req = urllib.request.Request(url, data=data, headers=headers,
                                 method="POST" if data else "GET")
    return urllib.request.urlopen(req, timeout=timeout)

def provider_models(p):
    raw = (p["models"] or "").strip()
    return [m.strip() for m in raw.split(",") if m.strip()]

def is_local_nokey(p):
    return (p["base_url"] or "").startswith(("http://127.0.0.1", "http://localhost"))

def _norm_model(m):
    # Gemini /models 返回带 models/ 前缀的 id，OpenAI 兼容接口要去掉前缀
    return m[len("models/"):] if m.startswith("models/") else m

def _auto_model(models):
    # auto 优先选快而稳的聊天模型（flash），避开 tts/图片/预览/转写等非聊天模型；
    # 旧逻辑取列表第一个非 tts 模型，会选到 gemma 且带 models/ 前缀，上游易 404。
    clean = [_norm_model(m) for m in models
             if not any(x in m for x in ("tts", "image", "embedding", "live", "transcribe"))]
    for pref in ("gemini-flash-latest", "gemini-flash-lite-latest",
                 "gemini-2.5-flash", "gemini-2.5-flash-lite"):
        if pref in clean:
            return pref
    flash = [m for m in clean if "flash" in m and "preview" not in m]
    if flash:
        return flash[0]
    chat = [m for m in clean if "preview" not in m]
    return chat[0] if chat else (clean[0] if clean else "auto")

def candidates(model, include_cooling=False):
    conn = db()
    rows = conn.execute("SELECT * FROM providers WHERE enabled=1 ORDER BY priority").fetchall()
    conn.close()
    rows = [p for p in rows if p["api_key_enc"] or is_local_nokey(p)]
    if not include_cooling:
        healthy=[p for p in rows if cooldown_left(p["name"])<=0]
        if healthy: rows=healthy  # 全冷却时仍保留，避免无节点可用
    out = []
    for p in rows:
        models = provider_models(p)
        mmap = json.loads(p["model_map"] or "{}")
        if model in mmap:
            out.append((p, _norm_model(mmap[model])))
        elif not models or model in models or _norm_model(model) in [_norm_model(m) for m in models] or model in ("auto", ""):
            out.append((p, _auto_model(models) if model in ("auto", "") and models else _norm_model(model)))
    return out

# ---------- 节点冷却（2026-12-23：智谱持续429、Gemini持续400时不要每轮竞速都打） ----------
_COOLDOWN={}  # provider name -> 冷却截止 epoch
_COOLDOWN_LOCK=threading.Lock()
def mark_cooldown(name, seconds):
    with _COOLDOWN_LOCK:
        _COOLDOWN[name]=max(_COOLDOWN.get(name,0), time.time()+seconds)
def cooldown_left(name):
    with _COOLDOWN_LOCK:
        return max(0, int(_COOLDOWN.get(name,0)-time.time()))
def note_upstream_error(name, status):
    # 429限流冷却10分钟；400参数类冷却2分钟（修参数后靠自测/到期恢复，避免每轮白打1秒）
    if status==429: mark_cooldown(name,600)
    elif status==400: mark_cooldown(name,120)

# ---------- App 接入：限流 / 敏感词 ----------
def today():
    return time.strftime("%Y-%m-%d", time.localtime())

def check_and_count_usage(user_key):
    limit = int(get_setting("daily_limit", "50") or 50)
    if limit <= 0:
        return True, 0, limit
    conn = db()
    row = conn.execute("SELECT cnt FROM usage_daily WHERE day=? AND user_key=?",
                       (today(), user_key)).fetchone()
    cnt = row["cnt"] if row else 0
    if cnt >= limit:
        conn.close(); return False, cnt, limit
    conn.execute("INSERT INTO usage_daily(day,user_key,cnt) VALUES(?,?,1) "
                 "ON CONFLICT(day,user_key) DO UPDATE SET cnt=cnt+1", (today(), user_key))
    conn.commit(); conn.close()
    return True, cnt + 1, limit

# ---------- 积分（1.0.62）：邀请+100，AI每天免费20次，超出扣1积分 ----------
# 启用：环境变量 POINTS_API=https://admin.zailishui.dpdns.org POINTS_SECRET=<与Worker POINTS_GATEWAY_SECRET同值>
# 请求带 X-User-Id=<Supabase user uuid> 才扣分；响应头 X-Points-Charged/X-Points-Balance/X-Points-Message 反馈
def points_call(path, user_id, extra=None):
    base=os.environ.get("POINTS_API","").rstrip("/"); secret=os.environ.get("POINTS_SECRET","")
    if not base or not secret or not user_id: return None
    body=json.dumps({"userId":user_id,**(extra or {})}).encode()
    req=urllib.request.Request(base+path,data=body,method="POST",
        headers={"content-type":"application/json","x-points-secret":secret})
    try:
        with urllib.request.urlopen(req,timeout=10) as r: return json.loads(r.read() or b"{}")
    except Exception as e: return {"ok":False,"message":"积分服务没连上，请稍后再试"}

def sensitive_hit(messages):
    words = [w.strip() for w in (get_setting("sensitive_words") or "").split(",") if w.strip()]
    if not words:
        return ""
    text = " ".join(str(m.get("content") or "") for m in messages if isinstance(m, dict))
    for w in words:
        if w in text:
            return w
    return ""

# ---------- HTTP ----------

# ---------- 服务器 TTS（edge-tts，中文女声；vivo 等浏览器无 speechSynthesis 也能出声） ----------
TTS_VOICES = {
    "zh-CN-XiaoxiaoNeural": "晓晓（女声）",
    "zh-CN-XiaoyiNeural": "晓伊（女声）",
    "zh-CN-YunxiNeural": "云希（男声）",
    "zh-CN-YunyangNeural": "云扬（男声）",
    "zh-CN-liaoning-XiaobeiNeural": "辽宁晓北（女声）",
    "zh-CN-shaanxi-XiaoniNeural": "陕西晓妮（女声）",
    "zh-CN-XiaochenNeural": "晓辰（女声）",
    "zh-CN-XiaohanNeural": "晓涵（女声）",
    "zh-CN-XiaomoNeural": "晓墨（女声）",
    "zh-CN-XiaoruiNeural": "晓睿（女声）",
    "zh-CN-YunfengNeural": "云枫（男声）",
    "zh-CN-YunhaoNeural": "云皓（男声）",
}
TTS_VOICE = os.environ.get("TTS_VOICE", "zh-CN-XiaoxiaoNeural")
if TTS_VOICE not in TTS_VOICES:
    TTS_VOICE = "zh-CN-XiaoxiaoNeural"
_tts_cache = {}
_tts_cache_order = []

def tts_available():
    try:
        import edge_tts  # noqa
        return True
    except Exception:
        return False

def synth_tts(text, voice=None):
    voice = voice or TTS_VOICE
    """返回 (mp3_bytes, None) 或 (None, (status, 中文错误))。"""
    key = hashlib.sha256((voice + "\n" + text).encode()).hexdigest()
    if key in _tts_cache:
        return _tts_cache[key], None
    try:
        import edge_tts
    except Exception:
        return None, (503, "服务器语音还没安装，请在服务器执行 pip install edge-tts 后重启网关")
    async def collect():
        proxy = os.environ.get('HTTPS_PROXY') or os.environ.get('https_proxy') or None
        comm = edge_tts.Communicate(text, voice, proxy=proxy)
        chunks = []
        async for chunk in comm.stream():
            if chunk.get("type") == "audio" and chunk.get("data"):
                chunks.append(chunk["data"])
        return b"".join(chunks)
    try:
        data = asyncio.run(collect())
    except Exception as e:
        return None, (502, "服务器语音生成失败，请稍后再试（" + type(e).__name__ + "）")
    if not data:
        return None, (502, "服务器语音生成失败：没有返回音频")
    _tts_cache[key] = data
    _tts_cache_order.append(key)
    while len(_tts_cache_order) > 100:
        _tts_cache.pop(_tts_cache_order.pop(0), None)
    return data, None


# ---------- 服务器语音识别（Gemini 音频转文字，vivo 等浏览器无语音识别时用） ----------
def _clean_key(p):
    return "".join(c for c in decrypt(p["api_key_enc"]) if 33 <= ord(c) <= 126)

def asr_gemini(audio, mime):
    conn = db()
    rows = conn.execute("SELECT * FROM providers WHERE enabled=1 ORDER BY priority").fetchall()
    conn.close()
    gem = [p for p in rows if "generativelanguage.googleapis.com" in (p["base_url"] or "") and p["api_key_enc"]]
    if not gem:
        return None, (503, "服务器语音识别还没配好：后台没有可用的 Gemini 节点，请先打字聊天")
    p = gem[0]
    models = [m for m in provider_models(p)
              if "flash" in m and not any(x in m for x in ("tts", "preview", "image", "embedding", "live"))]
    model = "gemini-flash-latest" if "gemini-flash-latest" in models else (models[0] if models else "gemini-flash-latest")
    payload = {"contents": [{"parts": [
        {"text": "把这段中文语音逐字转成文字，只输出转写结果，不要解释、不要加标点以外的符号。听不清就输出空。"},
        {"inlineData": {"mimeType": mime, "data": base64.b64encode(audio).decode()}}]}],
        "generationConfig": {"temperature": 0}}
    req = urllib.request.Request(
        f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
        data=json.dumps(payload).encode(),
        headers={"Content-Type": "application/json", "x-goog-api-key": _clean_key(p)},
        method="POST")
    t0 = time.time()
    try:
        with urllib.request.urlopen(req, timeout=90) as r:
            data = json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        detail = e.read()[:200].decode("utf-8", "ignore")
        log_call(p["name"], model + " (ASR)", False, e.code, int((time.time() - t0) * 1000), detail)
        return None, (502, f"语音识别失败（HTTP {e.code}），请再说一次或打字")
    except Exception as e:
        log_call(p["name"], model + " (ASR)", False, 0, int((time.time() - t0) * 1000), str(e))
        return None, (502, "语音识别失败，请再说一次或打字")
    text = ""
    try:
        for part in data["candidates"][0]["content"]["parts"]:
            text += part.get("text") or ""
    except Exception:
        pass
    log_call(p["name"], model + " (ASR)", True, 200, int((time.time() - t0) * 1000))
    return text.strip(), None


# ---------- 并行竞速（2026-12-22 提速） ----------
# 快节点错峰并行（hedged race）：最快节点立刻发，0.7s/1.5s 没出首字再并行加一家，
# 谁先吐出第一个有内容的 SSE 帧谁赢，首帧立刻发给用户，不等整段、不等慢节点超时。
# 输家立刻关连接止损；竞速只用于 stream+auto，最多3家，避免免费额度被成倍烧。
def _sse_has_content(buf):
    for line in buf.split(b"\n"):
        line=line.strip()
        if not line.startswith(b"data:"): continue
        data=line[5:].strip()
        if not data or data==b"[DONE]": continue
        try:
            ev=json.loads(data)
            ch=(ev.get("choices") or [{}])[0]
            d=ch.get("delta") or ch.get("message") or {}
            c=d.get("content")
            if isinstance(c,str) and c.strip(): return True
        except Exception:
            pass
    return False

def _race_stream(racers, make_body, hedge_delays, deadline_s):
    """racers=[(provider,model),...]；返回 (winner|None, errors)。
    winner=(provider,model,resp,首帧缓冲bytes,开始时间)。"""
    import queue as _queue
    q=_queue.Queue(); stop=threading.Event(); live={}
    def run(idx,p,model):
        t0=time.time(); resp=None; buf=b""
        try:
            resp=upstream(p,"/chat/completions",make_body(p,model),timeout=25)
            live[idx]=resp
            if stop.is_set():
                try: resp.close()
                except Exception: pass
                return
            while not stop.is_set():
                chunk=resp.read1(8192) if hasattr(resp,"read1") else resp.read(8192)
                if not chunk: raise IOError("上游流为空")
                buf+=chunk
                if _sse_has_content(buf):
                    q.put(("win",idx,p,model,resp,buf,t0,"")); return
                if len(buf)>65536: raise IOError("上游长时间无正文")
        except Exception as e:
            if stop.is_set():
                try:
                    if resp: resp.close()
                except Exception: pass
                return
            detail=""
            if isinstance(e,urllib.error.HTTPError):
                try: detail=e.read()[:200].decode("utf-8","ignore")
                except Exception: pass
                q.put(("err",idx,p,model,None,b"",t0,f"HTTP {e.code} {detail}")); return
            q.put(("err",idx,p,model,None,b"",t0,str(e)[:120]))
    started=0; finished=0; errors=[]; start=time.time()
    def launch():
        nonlocal started
        if started>=len(racers): return
        idx=started; started+=1
        p,model=racers[idx]
        threading.Thread(target=run,args=(idx,p,model),daemon=True).start()
    launch()
    while True:
        elapsed=time.time()-start
        if elapsed>deadline_s:
            stop.set()
            for r in list(live.values()):
                try: r.close()
                except Exception: pass
            errors.append("竞速超时")
            return None,errors
        # 到错峰时间还没首字，并行加下一家
        while started<len(racers) and started<len(hedge_delays) and elapsed>=hedge_delays[started]:
            launch()
        try:
            kind,idx,p,model,resp,buf,t0,err=q.get(timeout=0.05)
        except Exception:
            continue
        if kind=="win":
            stop.set()
            for i,r in list(live.items()):
                if i!=idx:
                    try: r.close()
                    except Exception: pass
            return (p,model,resp,buf,t0),errors
        finished+=1
        errors.append(f"{p['name']}: {err}")
        _st=0
        if err.startswith("HTTP "):
            try: _st=int(err.split()[1])
            except Exception: _st=0
            note_upstream_error(p["name"],_st)
        log_call(p["name"],model,False,_st,int((time.time()-t0)*1000),err,"")
        if started<len(racers):
            launch()  # 一家挂了立刻补下一家，不等错峰计时
        elif finished>=started:
            stop.set()
            return None,errors


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send_json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(n) if n else b"{}"
        try:
            return json.loads(raw or b"{}")
        except Exception:
            return {}

    def authed(self):
        cookie = self.headers.get("Cookie") or ""
        token = ""
        for part in cookie.split(";"):
            if part.strip().startswith("session="):
                token = part.strip()[8:]
        if not token:
            return False
        conn = db()
        row = conn.execute("SELECT expires FROM sessions WHERE token=?", (token,)).fetchone()
        conn.close()
        return bool(row and row["expires"] > time.time())

    def gateway_ok(self):
        keys = [k for k in (os.environ.get("GATEWAY_API_KEY") or get_setting("gateway_key"),
                            get_setting("app_key")) if k]
        if not keys:
            return True
        auth = self.headers.get("Authorization") or ""
        return any(hmac.compare_digest(auth, f"Bearer {k}") for k in keys)

    def user_key(self):
        uid = (self.headers.get("X-User-Id") or "").strip()[:64]
        if uid:
            return "u:" + uid
        ip = (self.headers.get("X-Forwarded-For") or self.client_address[0] or "").split(",")[0].strip()
        return "ip:" + ip

    # ----- APK 镜像静态文件（GET/HEAD，单 Range） -----
    def serve_apk(self, head_only=False):
        name = urlparse(self.path).path.rsplit("/", 1)[-1]
        if not APK_NAME_RE.match(name):
            return self.send_json({"error": "not found"}, 404)
        fpath = os.path.join(APK_DIR, name)
        if not os.path.isfile(fpath):
            return self.send_json({"error": "apk not synced"}, 404)
        size = os.path.getsize(fpath)
        start, end, status = 0, size - 1, 200
        rng = (self.headers.get("Range") or "").strip()
        if rng:
            m = re.match(r"bytes=(\d*)-(\d*)$", rng)
            if not m or (not m.group(1) and not m.group(2)):
                return self.send_json({"error": "bad range"}, 416)
            if m.group(1):
                start = int(m.group(1))
                end = int(m.group(2)) if m.group(2) else size - 1
            else:  # 后缀范围 bytes=-N
                start = max(0, size - int(m.group(2)))
            if start >= size or end < start:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{size}")
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            end = min(end, size - 1)
            status = 206
        length = end - start + 1
        if not head_only and not _apk_sem.acquire(blocking=False):
            return self.send_json({"error": "mirror busy, use other source"}, 503)
        try:
            self.send_response(status)
            self.send_header("Content-Type", "application/vnd.android.package-archive")
            self.send_header("Content-Length", str(length))
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Expose-Headers",
                             "Content-Range, Accept-Ranges, Content-Length")
            self.send_header("Cache-Control", "public, max-age=31536000, immutable")
            if status == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            self.end_headers()
            if head_only:
                return
            with open(fpath, "rb") as f:
                f.seek(start)
                remain = length
                while remain > 0:
                    block = f.read(min(65536, remain))
                    if not block:
                        break
                    self.wfile.write(block)
                    remain -= len(block)
        except (BrokenPipeError, ConnectionResetError):
            pass
        finally:
            if not head_only:
                _apk_sem.release()

    def do_OPTIONS(self):
        if urlparse(self.path).path.startswith("/download/"):
            self.send_response(204)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Range")
            self.send_header("Access-Control-Expose-Headers",
                             "Content-Range, Accept-Ranges, Content-Length")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.send_response(404)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_HEAD(self):
        if urlparse(self.path).path.startswith("/download/"):
            return self.serve_apk(head_only=True)
        self.send_response(404)
        self.send_header("Content-Length", "0")
        self.end_headers()

    # 管理员同步 APK：从海外 CDN 拉最新包落盘（先临时文件，sha256 对上才改名，
    # 只留最新 2 个）。发布后由后台/脚本调用，不用进 Altare 控制台手动传。
    def apk_sync(self):
        # 鉴权二选一：管理员登录态，或发布 Worker 带的同步令牌
        # （X-Sync-Token 与环境变量 APK_SYNC_TOKEN 比对，令牌只存
        # Worker secret 与网关环境变量，不进代码、不下发前端/App）。
        token = os.environ.get("APK_SYNC_TOKEN") or ""
        given = self.headers.get("X-Sync-Token") or ""
        if not (self.authed() or (token and hmac.compare_digest(given, token))):
            return self.send_json({"ok": False, "error": "请先登录后台"}, 401)
        body = self.read_json()
        url = str(body.get("url") or "")
        sha = str(body.get("sha256") or "").lower()
        host = urlparse(url).hostname or ""
        if urlparse(url).scheme != "https" or host not in (
                "cdn.zailishui.dpdns.org", "zailishui.cn", "www.zailishui.cn"):
            return self.send_json({"ok": False, "error": "只允许从自有 CDN 同步"}, 400)
        m = re.search(r"(zailishui-\d+\.\d+\.\d+\.apk)", url)
        if not m or not re.fullmatch(r"[0-9a-f]{64}", sha):
            return self.send_json({"ok": False, "error": "url 里要有 zailishui-版本.apk 且带 sha256"}, 400)
        name = m.group(1)
        os.makedirs(APK_DIR, exist_ok=True)
        tmp = os.path.join(APK_DIR, name + ".tmp")
        h, total = hashlib.sha256(), 0
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "zailishui-apk-sync"})
            with urllib.request.urlopen(req, timeout=120) as r, open(tmp, "wb") as f:
                while True:
                    block = r.read(262144)
                    if not block:
                        break
                    f.write(block); h.update(block); total += len(block)
                    if total > 200 * 1024 * 1024:
                        raise ValueError("文件过大")
        except Exception as e:
            try: os.remove(tmp)
            except OSError: pass
            return self.send_json({"ok": False, "error": f"同步下载失败: {e}"}, 502)
        if h.hexdigest() != sha:
            os.remove(tmp)
            return self.send_json({"ok": False, "error": "sha256 不一致，已丢弃"}, 502)
        os.replace(tmp, os.path.join(APK_DIR, name))
        apks = sorted((f for f in os.listdir(APK_DIR) if APK_NAME_RE.match(f)),
                      key=lambda f: os.path.getmtime(os.path.join(APK_DIR, f)), reverse=True)
        for old in apks[2:]:
            try: os.remove(os.path.join(APK_DIR, old))
            except OSError: pass
        return self.send_json({"ok": True, "name": name, "size": total, "sha256": sha,
                               "kept": apks[:2]})

    # ----- GET -----
    def do_GET(self):
        path = urlparse(self.path).path
        if path.startswith("/download/"):
            return self.serve_apk()
        if path in ("/", "/admin"):
            body = (CHAT_HTML.replace("__BRAND__", BRAND) if path == "/" else ADMIN_HTML).encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers(); self.wfile.write(body)
        elif path == "/api/tts":
            from urllib.parse import parse_qs
            qs = parse_qs(urlparse(self.path).query)
            text = (qs.get("text") or [""])[0].strip()
            voice = (qs.get("voice") or [TTS_VOICE])[0].strip()
            if voice not in TTS_VOICES:
                return self.send_json({"error": "音色不在可选列表里"}, 400)
            text = re.sub(r"\s+", " ", text)
            if not text:
                return self.send_json({"error": "没有要朗读的文字"}, 400)
            if len(text) > 500:
                return self.send_json({"error": "朗读文字太长，请分句请求"}, 400)
            data, err = synth_tts(text, voice)
            if err:
                return self.send_json({"error": err[1]}, err[0])
            self.send_response(200)
            self.send_header("Content-Type", "audio/mpeg")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.end_headers(); self.wfile.write(data)
        elif path == "/api/img":
            from urllib.parse import parse_qs
            u = (parse_qs(urlparse(self.path).query).get("u") or [""])[0]
            host = urlparse(u).hostname or ""
            if host not in ("www.njls.gov.cn", "njls.gov.cn", "thumb.wikimedia.org",
                            "upload.wikimedia.org", "n.sinaimg.cn", "imgphoto.gmw.cn"):
                return self.send_json({"error": "image host not allowed"}, 403)
            try:
                req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=20) as r:
                    data = r.read(8 * 1024 * 1024)
                    ctype = r.headers.get_content_type() or "image/jpeg"
                if not ctype.startswith("image/"):
                    return self.send_json({"error": "not image"}, 502)
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.end_headers(); self.wfile.write(data)
            except Exception:
                self.send_json({"error": "image fetch failed"}, 502)
        elif path == "/health":
            conn = db()
            total = conn.execute("SELECT COUNT(*) c FROM providers").fetchone()["c"]
            ready = sum(1 for r in conn.execute("SELECT * FROM providers WHERE enabled=1")
                        if r["api_key_enc"] or is_local_nokey(r))
            conn.close()
            self.send_json({"ok": True, "providers": total, "ready": ready,
                            "admin_set": bool(get_setting("admin_pw")),
                            "admin_env_persisted": admin_env_persisted(),
                            "tts": tts_available(), "tts_voice": TTS_VOICE, "tts_voices": TTS_VOICES})
        elif path == "/v1/models":
            if not self.gateway_ok():
                return self.send_json({"error": {"message": "网关 Key 不对", "type": "auth"}}, 401)
            conn = db()
            rows = [r for r in conn.execute("SELECT * FROM providers WHERE enabled=1 ORDER BY priority")
                    if r["api_key_enc"] or is_local_nokey(r)]
            conn.close()
            data, seen = [], set()
            for p in rows:
                for m in provider_models(p):
                    if m not in seen:
                        seen.add(m)
                        data.append({"id": m, "object": "model", "owned_by": p["name"]})
                for alias in json.loads(p["model_map"] or "{}"):
                    if alias not in seen:
                        seen.add(alias)
                        data.append({"id": alias, "object": "model", "owned_by": p["name"]})
            data.insert(0, {"id": "auto", "object": "model", "owned_by": "gateway"})
            self.send_json({"object": "list", "data": data})
        elif path == "/api/public/status":
            conn = db()
            rows = conn.execute("SELECT name,enabled,health,latency_ms,models,api_key_enc,base_url FROM providers ORDER BY priority").fetchall()
            conn.close()
            provs = [{"name": r["name"], "enabled": bool(r["enabled"]), "health": r["health"],
                      "latency_ms": r["latency_ms"],
                      "ready": bool(r["enabled"] and (r["api_key_enc"] or is_local_nokey(r))),
                      "models": provider_models(r)} for r in rows]
            models = ["auto"]
            for pr in provs:
                if pr["ready"]:
                    for m in pr["models"]:
                        if m not in models:
                            models.append(m)
            self.send_json({"ok": True, "providers": provs, "models": models,
                            "gateway_key_required": bool(os.environ.get("GATEWAY_API_KEY") or get_setting("gateway_key"))})
        elif path == "/api/admin/state":
            if not self.authed():
                # setup_locked_to_env_user 只报布尔、绝不报已配置账号本身，
                # 否则任何人照着填就能首次设置接管后台。
                return self.send_json({"ok": False, "need_login": True,
                                       "need_setup": not get_setting("admin_pw"),
                                       "admin_env_persisted": admin_env_persisted(),
                                       "setup_locked_to_env_user": bool(env_admin_user()) and not admin_env_persisted()}, 401)
            conn = db()
            rows = [dict(r) for r in conn.execute("SELECT * FROM providers ORDER BY priority")]
            for r in rows:
                r["has_key"] = bool(r.pop("api_key_enc"))
                r["cooldown_left"] = cooldown_left(r["name"])
                r["console"] = console_for(r.get("base_url"))
                r["quota"] = quota_for(r.get("base_url"))
            token_usage = [dict(x) for x in conn.execute(
                """SELECT provider, COUNT(*) calls, COALESCE(SUM(total_tokens),0) tokens,
                   COALESCE(SUM(prompt_tokens),0) prompt_tokens,
                   COALESCE(SUM(completion_tokens),0) completion_tokens
                   FROM calls WHERE ok=1 GROUP BY provider""")]
            # 每天用量图表：近14天（北京时间），真实记录；无调用的日期补0
            bj_now = int(time.time()) + 28800
            day_start = (bj_now // 86400 - 13) * 86400 - 28800
            daily_map = {r["day"]: dict(r) for r in conn.execute(
                """SELECT date(ts+28800,'unixepoch') day, COUNT(*) calls,
                   COALESCE(SUM(ok),0) ok_calls,
                   COALESCE(SUM(CASE WHEN ok=1 THEN total_tokens ELSE 0 END),0) tokens,
                   COALESCE(SUM(CASE WHEN ok=1 THEN prompt_tokens ELSE 0 END),0) prompt_tokens,
                   COALESCE(SUM(CASE WHEN ok=1 THEN completion_tokens ELSE 0 END),0) completion_tokens
                   FROM calls WHERE ts>=? GROUP BY day""", (day_start,))}
            daily_usage = []
            for i in range(14):
                day = time.strftime("%Y-%m-%d", time.gmtime(day_start + i * 86400 + 28800))
                daily_usage.append(daily_map.get(day, {"day": day, "calls": 0, "ok_calls": 0,
                    "tokens": 0, "prompt_tokens": 0, "completion_tokens": 0}))
            # 每小时/每天/每月 × 各平台图形用量（北京时间，真实记录，不估算）
            def _series(fmt, since, labels):
                q = """SELECT strftime('%s',ts+28800,'unixepoch') bucket, provider,
                    COUNT(*) calls, COALESCE(SUM(CASE WHEN ok=1 THEN total_tokens ELSE 0 END),0) tokens
                    FROM calls WHERE ts>=? GROUP BY bucket,provider""" % fmt
                rows = [dict(r) for r in conn.execute(q, (since,))]
                keep = set(labels)
                return {"labels": labels,
                        "rows": [r for r in rows if r["bucket"] in keep]}
            hour_start = (bj_now // 3600 - 23) * 3600 - 28800
            hour_labels = [time.strftime("%Y-%m-%d %H:00", time.gmtime(hour_start + i * 3600 + 28800)) for i in range(24)]
            _bj = time.gmtime(bj_now)
            month_labels = []
            _y, _m = _bj.tm_year, _bj.tm_mon
            for _i in range(11, -1, -1):
                _yy, _mm = _y, _m - _i
                while _mm <= 0:
                    _mm += 12; _yy -= 1
                month_labels.append("%04d-%02d" % (_yy, _mm))
            usage_series = {
                "hourly": _series("%Y-%m-%d %H:00", hour_start, hour_labels),
                "daily": _series("%Y-%m-%d", day_start, [d["day"] for d in daily_usage]),
                "monthly": _series("%Y-%m", 0, month_labels),
            }
            stats = conn.execute("""SELECT provider, COUNT(*) total, SUM(ok) ok,
                CAST(AVG(latency_ms) AS INT) avg_ms FROM calls
                WHERE ts > ? GROUP BY provider""", (int(time.time()) - 86400,)).fetchall()
            recent = [dict(r) for r in conn.execute(
                "SELECT ts,provider,model,ok,status,latency_ms,error FROM calls ORDER BY id DESC LIMIT 30")]
            ustats = conn.execute("SELECT user_key,cnt FROM usage_daily WHERE day=? ORDER BY cnt DESC LIMIT 50",
                                  (today(),)).fetchall()
            conn.close()
            self.send_json({"ok": True, "providers": rows,
                            "stats": [dict(s) for s in stats], "recent": recent,
                            "gateway_key_set": bool(get_setting("gateway_key")),
                            "app_key_set": bool(get_setting("app_key")),
                            "daily_limit": int(get_setting("daily_limit", "50") or 50),
                            "sensitive_words": get_setting("sensitive_words"),
                            "brand": BRAND,
                            "admin_env_persisted": admin_env_persisted(),
                            "admin_user": admin_username(),
                            "user_stats": [dict(u) for u in ustats], "servers": servers_overview(),
                            "token_usage": token_usage, "daily_usage": daily_usage,
                            "usage_series": usage_series})
        else:
            self.send_json({"error": "not found"}, 404)

    # ----- POST -----
    def do_POST(self):
        path = urlparse(self.path).path
        if path == "/v1/chat/completions":
            return self.chat()
        if path == "/api/asr":
            return self.asr()
        if path == "/api/admin/apk-sync":
            return self.apk_sync()
        body = self.read_json()
        if path == "/api/admin/setup":
            if get_setting("admin_pw"):
                return self.send_json({"ok": False, "error": "管理员账号已设置，请直接登录"}, 400)
            user = str(body.get("username") or "").strip()
            pw = str(body.get("password") or "")
            if not valid_username(user):
                return self.send_json({"ok": False, "error": "账号要 2–32 位、不能有空格"}, 400)
            if len(pw) < 6:
                return self.send_json({"ok": False, "error": "密码至少 6 位"}, 400)
            # 防接管：已配置 ADMIN_USERNAME 但 ADMIN_PASSWORD 为空时（密码曾只存
            # 临时 SQLite、重新部署丢失），首次设置必须填与已配置账号一致的账号，
            # 只有本人凭保存的账号才能恢复；不一致直接拒绝，不透露正确账号。
            env_user = env_admin_user()
            if env_user and not admin_env_persisted() and \
                    not hmac.compare_digest(user.lower(), env_user.lower()):
                return self.send_json({"ok": False, "error": "账号与已配置的管理员账号不一致，不能首次设置。请用你保存的管理员账号和原密码重新设置。"}, 403)
            set_setting("admin_user", user)
            set_setting("admin_pw", hash_pw(pw))
            return self.login_ok()
        if path == "/api/admin/login":
            user = str(body.get("username") or "").strip()
            if hmac.compare_digest(user.lower(), admin_username().lower()) and \
                    check_pw(str(body.get("password") or ""), get_setting("admin_pw")):
                return self.login_ok()
            return self.send_json({"ok": False, "error": "账号或密码不对"}, 401)
        if not path.startswith("/api/admin/") or not self.authed():
            return self.send_json({"ok": False, "error": "请先登录后台"}, 401)
        conn = db()
        try:
            if path == "/api/admin/provider/save":
                pid = body.get("id")
                fields = (str(body.get("name") or ""), str(body.get("base_url") or "").rstrip("/"),
                          1 if body.get("enabled") else 0, int(body.get("priority") or 100),
                          str(body.get("models") or ""), json.dumps(body.get("model_map") or {}, ensure_ascii=False),
                          str(body.get("note") or ""))
                if pid:
                    conn.execute("""UPDATE providers SET name=?,base_url=?,enabled=?,priority=?,
                        models=?,model_map=?,note=? WHERE id=?""", fields + (pid,))
                else:
                    cur = conn.execute("""INSERT INTO providers(name,base_url,enabled,priority,models,model_map,note)
                        VALUES(?,?,?,?,?,?,?)""", fields)
                    pid = cur.lastrowid
                if body.get("api_key"):
                    conn.execute("UPDATE providers SET api_key_enc=?,enabled=1 WHERE id=?",
                                 (encrypt(str(body["api_key"]).strip()), pid))
                if body.get("clear_key"):
                    conn.execute("UPDATE providers SET api_key_enc='' WHERE id=?", (pid,))
                if "quota_remaining" in body:
                    conn.execute("UPDATE providers SET quota_remaining=?,quota_checked_at=? WHERE id=?",
                                 (str(body.get("quota_remaining") or "").strip(), int(time.time()), pid))
                conn.commit()
                return self.send_json({"ok": True, "id": pid})
            if path == "/api/admin/provider/delete":
                conn.execute("DELETE FROM providers WHERE id=?", (body.get("id"),))
                conn.commit()
                return self.send_json({"ok": True})
            if path == "/api/admin/provider/check":
                return self.check_provider(conn, body.get("id"))
            if path == "/api/admin/selftest":
                # 真实对话自测：每家节点各发一句「你好」走完整参数，报成败原因；
                # 附最近失败记录（节点/状态/耗时/原因，不含聊天内容）。
                results = []
                for sp, sm in candidates("auto", include_cooling=True):
                    st0 = time.time()
                    try:
                        sbody = {"model": sm, "stream": False, "max_tokens": 512,
                                 "messages": inject_knowledge(
                                     [{"role": "user", "content": "你好"}])}
                        burl = sp["base_url"] or ""
                        if "bigmodel.cn" in burl: sbody["thinking"] = {"type": "disabled"}
                        elif "generativelanguage.googleapis.com" in burl:
                            sbody["reasoning_effort"] = "low"
                        sr = upstream(sp, "/chat/completions", sbody, timeout=30)
                        sj = json.loads(sr.read() or b"{}")
                        sch = (sj.get("choices") or [{}])[0]
                        stext = str(((sch.get("message") or {}).get("content")) or "").strip()
                        if stext:
                            with _COOLDOWN_LOCK: _COOLDOWN.pop(sp["name"],None)
                        results.append({"provider": sp["name"], "model": sm,
                            "ok": bool(stext),
                            "ms": int((time.time()-st0)*1000),
                            "finish": str(sch.get("finish_reason") or ""),
                            "reply": stext[:80],
                            "error": "" if stext else "空回复"})
                        log_call(sp["name"], sm, bool(stext), 200,
                                 int((time.time()-st0)*1000),
                                 "" if stext else "自测空回复", "selftest")
                    except urllib.error.HTTPError as se:
                        detail = se.read()[:200].decode("utf-8", "ignore")
                        note_upstream_error(sp["name"], se.code)
                        results.append({"provider": sp["name"], "model": sm,
                            "ok": False, "ms": int((time.time()-st0)*1000),
                            "finish": "", "reply": "",
                            "error": f"HTTP {se.code} {detail}"})
                        log_call(sp["name"], sm, False, se.code,
                                 int((time.time()-st0)*1000), detail, "selftest")
                    except Exception as se:
                        results.append({"provider": sp["name"], "model": sm,
                            "ok": False, "ms": int((time.time()-st0)*1000),
                            "finish": "", "reply": "", "error": str(se)[:160]})
                        log_call(sp["name"], sm, False, 0,
                                 int((time.time()-st0)*1000), str(se)[:160], "selftest")
                fails = conn.execute(
                    "SELECT ts,provider,model,status,latency_ms,error FROM calls "
                    "WHERE ok=0 ORDER BY ts DESC LIMIT 20").fetchall()
                return self.send_json({"ok": True, "results": results,
                    "recent_failures": [dict(f) for f in fails]})
            if path == "/api/admin/check-all":
                ids = [r["id"] for r in conn.execute("SELECT id FROM providers ORDER BY priority")]
                results = []
                for pid in ids:
                    results.append(self.do_check(conn, pid))
                return self.send_json({"ok": True, "results": results})
            if path == "/api/admin/app-settings":
                if "app_key" in body:
                    set_setting("app_key", str(body.get("app_key") or ""))
                if "daily_limit" in body:
                    set_setting("daily_limit", str(max(0, int(body.get("daily_limit") or 0))))
                if "sensitive_words" in body:
                    set_setting("sensitive_words", str(body.get("sensitive_words") or ""))
                return self.send_json({"ok": True})
            if path == "/api/admin/servers":
                v=body.get("servers")
                if not isinstance(v,list): return self.send_json({"ok":False,"error":"servers 必须是数组"},400)
                set_setting("servers_json", json.dumps(v,ensure_ascii=False))
                return self.send_json({"ok":True})
            if path == "/api/admin/servers/check":
                sv=servers_overview()
                idx=body.get("index")
                if isinstance(idx,int) and 0<=idx<len(sv):
                    return self.send_json({"ok":True,"index":idx,"result":probe_server(sv[idx].get("health") or "")})
                return self.send_json({"ok":True,"results":[probe_server(x.get("health") or "") for x in sv]})
            if path == "/api/admin/servers/command":
                return self.send_json({"ok":True,"output":run_preset_command(str(body.get("cmd") or ""))})
            if path == "/api/admin/account":
                user = str(body.get("username") or "").strip()
                pw = str(body.get("password") or "")
                if not valid_username(user):
                    return self.send_json({"ok": False, "error": "账号要 2–32 位、不能有空格"}, 400)
                if pw and len(pw) < 6:
                    return self.send_json({"ok": False, "error": "新密码至少 6 位（留空不改密码）"}, 400)
                set_setting("admin_user", user)
                if pw:
                    set_setting("admin_pw", hash_pw(pw))
                conn.execute("DELETE FROM sessions"); conn.commit()
                return self.login_ok()
            if path == "/api/admin/balances":
                # 只查有官方余额接口的平台，查到什么显示什么，查不到如实报错
                out = {}
                for p in conn.execute("SELECT * FROM providers WHERE api_key_enc!=''"):
                    base = p["base_url"] or ""
                    try:
                        if "api.deepseek.com" in base:
                            req = urllib.request.Request("https://api.deepseek.com/user/balance",
                                headers={"Authorization": "Bearer " + decrypt(p["api_key_enc"])})
                            with urllib.request.urlopen(req, timeout=8) as r:
                                d = json.loads(r.read() or b"{}")
                            infos = d.get("balance_infos") or []
                            out[p["id"]] = "；".join(
                                f"{i.get('currency','')} 总余额 {i.get('total_balance','?')}"
                                f"（赠送 {i.get('granted_balance','?')} / 充值 {i.get('topped_up_balance','?')}）"
                                for i in infos) or "接口未返回余额"
                        elif "openrouter.ai" in base:
                            req = urllib.request.Request("https://openrouter.ai/api/v1/auth/key",
                                headers={"Authorization": "Bearer " + decrypt(p["api_key_enc"])})
                            with urllib.request.urlopen(req, timeout=8) as r:
                                d = (json.loads(r.read() or b"{}").get("data") or {})
                            lim = d.get("limit"); rem = d.get("limit_remaining")
                            out[p["id"]] = (f"额度上限 {lim}，剩余 {rem}，已用 {d.get('usage','?')}"
                                            if lim is not None else f"免费档（无额度上限），已用 {d.get('usage','?')}")
                    except Exception as e:
                        out[p["id"]] = f"查询失败：{str(e)[:80]}"
                return self.send_json({"ok": True, "balances": out,
                                       "checked_at": int(time.time())})
            if path == "/api/admin/gateway-key":
                set_setting("gateway_key", str(body.get("key") or ""))
                return self.send_json({"ok": True})
            return self.send_json({"ok": False, "error": "unknown"}, 404)
        finally:
            conn.close()

    def login_ok(self):
        token = secrets.token_urlsafe(32)
        conn = db()
        conn.execute("INSERT INTO sessions VALUES(?,?)", (token, int(time.time()) + 7 * 86400))
        conn.commit(); conn.close()
        body = json.dumps({"ok": True}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Set-Cookie", f"session={token}; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers(); self.wfile.write(body)

    def do_check(self, conn, pid):
        p = conn.execute("SELECT * FROM providers WHERE id=?", (pid,)).fetchone()
        if not p:
            return {"id": pid, "ok": False, "error": "节点不存在"}
        if not p["api_key_enc"] and not is_local_nokey(p):
            conn.execute("UPDATE providers SET health='未配置 Key',enabled=0,latency_ms=NULL,last_check=? WHERE id=?",
                         (int(time.time()), pid)); conn.commit()
            return {"id": pid, "name": p["name"], "ok": False, "error": "未配置 Key，已自动禁用"}
        t0 = time.time()
        try:
            with upstream(p, "/models", timeout=20) as r:
                data = json.loads(r.read() or b"{}")
            ms = int((time.time() - t0) * 1000)
            models = [m.get("id") for m in data.get("data", []) if m.get("id")]
            health = f"可用 · {len(models)} 个模型"
            conn.execute("UPDATE providers SET health=?,enabled=1,latency_ms=?,last_check=? WHERE id=?",
                         (health, ms, int(time.time()), pid))
            if models and not (p["models"] or "").strip():
                conn.execute("UPDATE providers SET models=? WHERE id=?",
                             (",".join(models[:50]), pid))
            conn.commit()
            return {"id": pid, "name": p["name"], "ok": True, "latency_ms": ms, "models": models[:50]}
        except urllib.error.HTTPError as e:
            err = f"HTTP {e.code}"
        except Exception as e:
            err = str(e)[:120]
        ms = int((time.time() - t0) * 1000)
        conn.execute("UPDATE providers SET health=?,enabled=0,latency_ms=?,last_check=? WHERE id=?",
                     (f"不可用 · {err}", ms, int(time.time()), pid)); conn.commit()
        return {"id": pid, "name": p["name"], "ok": False, "error": err, "latency_ms": ms}

    def check_provider(self, conn, pid):
        return self.send_json({"ok": True, "result": self.do_check(conn, pid)})

    def asr(self):
        if not self.gateway_ok():
            return self.send_json({"error": "网关 Key 不对"}, 401)
        n = int(self.headers.get("Content-Length") or 0)
        if n <= 0:
            return self.send_json({"error": "没有收到录音，请再说一次"}, 400)
        if n > 10 * 1024 * 1024:
            return self.send_json({"error": "录音太长了，请说短一点"}, 413)
        audio = self.rfile.read(n)
        mime = (self.headers.get("Content-Type") or "audio/webm").split(";")[0].strip().lower()
        if mime not in ("audio/webm", "audio/mp4", "audio/mpeg", "audio/wav", "audio/x-wav",
                        "audio/ogg", "audio/aac", "audio/flac", "audio/3gpp"):
            mime = "audio/webm"
        text, err = asr_gemini(audio, mime)
        if err:
            return self.send_json({"error": err[1]}, err[0])
        self.send_json({"ok": True, "text": text})

    def chat(self):
        if not self.gateway_ok():
            return self.send_json({"error": {"message": "网关 Key 不对", "type": "auth"}}, 401)
        payload = self.read_json()
        ukey = self.user_key()
        hit = sensitive_hit(payload.get("messages") or [])
        if hit:
            log_call("", str(payload.get("model") or "auto"), False, 400, 0, "敏感词拦截", ukey)
            return self.send_json({"error": {"message": "消息包含敏感词，已拦截，请修改后再发",
                                              "type": "sensitive_word"}}, 400)
        uid=(self.headers.get("X-User-Id") or "").strip()
        # App内AI经后台Worker代理时已在Worker扣分，带此头不再二次扣
        pts=None if (self.headers.get("X-Points-Handled") or "").strip()=="1" else (points_call("/api/points/spend-ai",uid) if uid else None)
        if pts is not None and not pts.get("ok"):
            return self.send_json({"error":{"message":pts.get("message") or "积分不足，邀请好友得100积分",
                                              "type":"points"}},402)
        ok_limit, used, limit = check_and_count_usage(ukey)
        if not ok_limit:
            return self.send_json({"error": {"message": f"今日免费次数已用完（{used}/{limit}），明天再来",
                                              "type": "rate_limited"}}, 429)
        model = str(payload.get("model") or "auto")
        cands = candidates(model)
        casual = _is_casual(payload.get("messages") or [])
        if model in ("auto",""):
            # 快模型优先（flash/glm），Preview慢模型垫后；速度优先于烧电信到期额度
            def _fast_rank(cm):
                m=str(cm[1]).lower()
                return 0 if "flash" in m else (1 if "glm" in m else (3 if "preview" in m else 2))
            cands=sorted(cands,key=_fast_rank)
        if not cands:
            return self.send_json({"error": {"message":
                "没有可用节点：请到管理后台给至少一个免费节点填入你自己的 Key 并启用",
                "type": "no_provider"}}, 503)
        stream = bool(payload.get("stream"))
        errors = []
        injected = inject_knowledge(payload.get("messages") or [])
        injected = injected if casual else injected[-9:]
        # 2026-12-23 根因修复：闲聊 max_tokens=160 太小，Gemini 等思考型模型
        # 思考 token 计入上限，正文没写完就 finish=length（半句）甚至正文为空。
        # 保底 512、上限 1024，回复长度靠系统提示控制，不靠截断。
        try: _mt=max(512,min(int(payload.get("max_tokens") or 512),1024))
        except Exception: _mt=512
        def make_body(p, upstream_model):
            # 白名单构造：Worker/App 可能带私有字段，原样透传会让 Gemini 等严格校验的
            # 上游整轮 400。只发通用字段+各家已验证的私有参数。
            body = {"model": upstream_model, "messages": injected,
                    "stream": stream, "max_tokens": _mt}
            if isinstance(payload.get("temperature"),(int,float)):
                body["temperature"]=payload["temperature"]
            base_url = p["base_url"] or ""
            if "bigmodel.cn" in base_url:
                body["thinking"] = {"type": "disabled"}  # GLM关思考，首字快很多
            elif "generativelanguage.googleapis.com" in base_url:
                # 2026-12-23 实测持续400：新版 flash-latest 不接受 reasoning_effort=minimal
                # （thinking_level 无 minimal 档，直接400）。改 low，闲聊也够快。
                body["reasoning_effort"] = "low"
            return body
        def make_body_plain(p, upstream_model):
            # 第二轮兜底：去掉各家私有参数（reasoning_effort/thinking），
            # 防某家因参数不兼容整轮 400 导致短句也全挂
            body = make_body(p, upstream_model)
            body.pop("reasoning_effort", None); body.pop("thinking", None)
            return body
        def fallback_complete(exclude_name):
            # 流断/半句/空回复时，换其他节点非流式拿完整回复（去私有参数）
            for fp, fm in cands:
                if fp["name"] == exclude_name: continue
                ft0 = time.time()
                try:
                    fb = make_body_plain(fp, fm); fb["stream"] = False
                    fr = upstream(fp, "/chat/completions", fb, timeout=30)
                    fdata = fr.read()
                    fj = json.loads(fdata or b"{}")
                    fch = (fj.get("choices") or [{}])[0]
                    ftext = str(((fch.get("message") or {}).get("content")) or "").strip()
                    if ftext:
                        log_call(fp["name"], fm, True, 200,
                                 int((time.time()-ft0)*1000), "流不完整补发", ukey,
                                 fj.get("usage"))
                        return ftext
                    log_call(fp["name"], fm, False, 0,
                             int((time.time()-ft0)*1000), "补发仍空回复", ukey)
                except Exception as fe:
                    if isinstance(fe,urllib.error.HTTPError): note_upstream_error(fp["name"],fe.code)
                    log_call(fp["name"], fm, False, getattr(fe,"code",0) or 0,
                             int((time.time()-ft0)*1000), str(fe)[:160], ukey)
            return ""
        def send_stream(p, upstream_model, resp, prefix, t0):
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Accel-Buffering", "no")
            self.send_header("X-Gateway-Provider", urllib.parse.quote(p["name"]))
            if pts is not None:
                self.send_header("X-Points-Charged",str(pts.get("charged",0)))
                self.send_header("X-Points-Balance",str(pts.get("balance","")))
                self.send_header("X-Points-Message",urllib.parse.quote(pts.get("message","")))
            self.end_headers()
            _buf = b""; _usage = None; _text = ""; _finish = ""; _done = False
            def emit(chunk):
                nonlocal _buf, _usage, _text, _finish, _done
                self.wfile.write(chunk); self.wfile.flush()  # 首帧先发，逐块立刻推
                _buf += chunk
                while b"\n" in _buf:
                    _line, _buf = _buf.split(b"\n", 1)
                    _line = _line.strip()
                    if not _line.startswith(b"data:"): continue
                    _d = _line[5:].strip()
                    if _d == b"[DONE]": _done = True; continue
                    try:
                        _ev = json.loads(_d)
                        if _ev.get("usage"): _usage = _ev["usage"]
                        _ch = (_ev.get("choices") or [{}])[0]
                        if _ch.get("finish_reason"): _finish = str(_ch["finish_reason"])
                        _c = ((_ch.get("delta") or _ch.get("message") or {}).get("content"))
                        if isinstance(_c, str): _text += _c
                    except Exception: pass
            if prefix: emit(prefix)
            _stream_err = ""
            try:
                while True:
                    chunk = resp.read1(8192) if hasattr(resp,"read1") else resp.read(8192)
                    if not chunk: break
                    emit(chunk)
            except Exception as _se:
                _stream_err = str(_se)[:120]
            # 完整性判定：没收到 [DONE]/finish=stop，或 finish=length 半句截断，
            # 或正文为空，都不算成功——换节点补完整回复，用 zls_replace 替换半句。
            _complete = bool(_text.strip()) and _finish != "length" and (_done or _finish in ("stop","tool_calls"))
            if not _complete:
                _why = _stream_err or (f"finish={_finish or '无'} done={_done} 正文{len(_text.strip())}字")
                log_call(p["name"], upstream_model, False, 0,
                         int((time.time() - t0) * 1000), "流不完整: "+_why, ukey, _usage)
                _full = fallback_complete(p["name"])
                if _full:
                    _frame = "data: " + json.dumps({"zls_replace": _full},
                        ensure_ascii=False) + "\n\ndata: [DONE]\n\n"
                    try:
                        self.wfile.write(_frame.encode()); self.wfile.flush()
                    except Exception: pass
                    return
                # 补发也失败：已有半句就保留半句（比报错强），全空则让 App 重试
                if _text.strip():
                    return
                raise IOError("流为空且补发失败")
            log_call(p["name"], upstream_model, True, 200, int((time.time() - t0) * 1000), "", ukey, _usage)
        # 并行竞速：stream+auto+至少2家快节点，谁先出首字谁赢
        if stream and model in ("auto","") and len(cands) >= 2:
            racers = cands[:3]
            winner, race_errors = _race_stream(
                racers, make_body,
                hedge_delays=[0, 0.3, 0.8] if casual else [0, 0.5, 1.2],
                deadline_s=15 if casual else 25)
            errors.extend(race_errors)
            if winner:
                p, upstream_model, resp, prefix, t0 = winner
                try:
                    send_stream(p, upstream_model, resp, prefix, t0)
                except Exception:
                    pass
                return
            # 竞速全挂：剩余节点 + 竞速三家去私有参数再串行兜底一轮（短句也不能直接失败）
            cands = cands[3:] + racers
            make_body = make_body_plain
        for p, upstream_model in cands:
            body = make_body(p, upstream_model)
            t0 = time.time()
            try:
                resp = upstream(p, "/chat/completions", body, timeout=15 if casual else 45)
                if stream:
                    # 先读到有正文的帧才发 200；上游 200 空流/错误 JSON 继续换下一家
                    _pre=b""; _deadline=time.time()+(15 if casual else 25)
                    while not _sse_has_content(_pre) and time.time()<_deadline and len(_pre)<=65536:
                        _ck=resp.read1(8192) if hasattr(resp,"read1") else resp.read(8192)
                        if not _ck: break
                        _pre+=_ck
                    if not _sse_has_content(_pre):
                        errors.append(f"{p['name']}: 上游流无正文")
                        log_call(p["name"], upstream_model, False, 0,
                                 int((time.time() - t0) * 1000), "上游流无正文", ukey)
                        try: resp.close()
                        except Exception: pass
                        continue
                    send_stream(p, upstream_model, resp, _pre, t0)
                    return
                data = resp.read()
                try:
                    _j = json.loads(data or b"{}"); _usage = _j.get("usage")
                    _ch0 = (_j.get("choices") or [{}])[0]
                    _txt = str(((_ch0.get("message") or {}).get("content")) or "").strip()
                    _fin = str(_ch0.get("finish_reason") or "")
                except Exception:
                    _usage = None; _txt = ""; _fin = ""
                if not _txt or (_fin == "length" and len(_txt) < 20):
                    # 2026-12-23：上游 200 但正文空/半句（思考 token 吃光额度）
                    # 以前直接回给 Worker 被退款且不换节点，是间歇失败主因之一。
                    errors.append(f"{p['name']}: 空回复/半句 finish={_fin or '无'}")
                    log_call(p["name"], upstream_model, False, resp.status,
                             int((time.time() - t0) * 1000),
                             f"空回复/半句 finish={_fin or '无'} 正文{len(_txt)}字", ukey, _usage)
                    continue
                log_call(p["name"], upstream_model, True, resp.status, int((time.time() - t0) * 1000), "", ukey, _usage)
                self.send_response(resp.status)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("X-Gateway-Provider", urllib.parse.quote(p["name"]))
                if pts is not None:
                    self.send_header("X-Points-Charged",str(pts.get("charged",0)))
                    self.send_header("X-Points-Balance",str(pts.get("balance","")))
                    self.send_header("X-Points-Message",urllib.parse.quote(pts.get("message","")))
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data)
                return
            except urllib.error.HTTPError as e:
                detail = e.read()[:300].decode("utf-8", "ignore")
                errors.append(f"{p['name']}: HTTP {e.code}")
                note_upstream_error(p["name"], e.code)
                log_call(p["name"], upstream_model, False, e.code,
                         int((time.time() - t0) * 1000), detail, ukey)
                if e.code in (400, 404, 422):
                    continue
                continue
            except Exception as e:
                errors.append(f"{p['name']}: {str(e)[:80]}")
                log_call(p["name"], upstream_model, False, 0,
                         int((time.time() - t0) * 1000), str(e), ukey)
                continue
        if pts is not None: points_call("/api/points/refund-ai",uid,{"charged":pts.get("charged",0)})
        self.send_json({"error": {"message": "所有节点都失败（已退回不扣积分）：" + "；".join(errors),
                                  "type": "all_providers_failed"}}, 502)


CHAT_HTML = r"""<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>__BRAND__</title>
<link rel="icon" href="data:image/webp;base64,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">
<style>
*{box-sizing:border-box}html,body{height:100%}body{margin:0;font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif;background:#fafaf9;color:#1c1c1c;font-size:18px;display:flex;flex-direction:column}
header{position:relative;height:158px;text-align:center;flex:none}
#menubtn{position:absolute;left:18px;top:12px;width:52px;height:52px;border-radius:50%;background:#fff;border:1px solid #e9e9e7;box-shadow:0 1px 4px rgba(0,0,0,.04);display:flex;align-items:center;justify-content:center;cursor:pointer;padding:0;z-index:56}
#capsule{position:absolute;right:18px;top:12px;z-index:55;background:#fff;border:1px solid #e9e9e7;box-shadow:0 1px 4px rgba(0,0,0,.04);border-radius:999px;display:flex;flex-direction:row;align-items:center;padding:6px 10px;gap:4px}
#capsule button{background:none;border:0;padding:7px 9px;cursor:pointer;display:flex}
.capdiv{display:none}
#voice.rec svg{stroke:#d90429}
#phonebtn svg{fill:none;stroke:#666;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round;transition:transform .2s,stroke .2s}
#phonebtn.incall svg{stroke:#d90429;fill:#d90429;transform:rotate(135deg)}
#headavatar{position:absolute;left:50%;top:4px;transform:translateX(-50%);width:92px;height:92px;border-radius:50%;background:#e7e1da;color:#4a423a;display:flex;align-items:center;justify-content:center;font-size:30px;font-weight:600;border:3px solid #fff;box-shadow:0 1px 6px rgba(0,0,0,.06);cursor:pointer;z-index:1}
.avatarbox{position:relative}
.avatarbox .avatarimg{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:50%;display:none}
.avatarbox.hasimg .avatarimg{display:block}
.avatarbox.hasimg .avatartext{display:none}
.avatarbox::before,.avatarbox::after{content:"";position:absolute;inset:-3px;border-radius:50%;border:2px solid rgba(90,90,90,.45);opacity:0;pointer-events:none}
.avatarbox.speaking{animation:avatarbreathe 1.1s ease-in-out infinite}
.avatarbox.speaking::before{animation:avatarwave 1.4s ease-out infinite}
.avatarbox.speaking::after{animation:avatarwave 1.4s ease-out .45s infinite}
.avatarbox.listening{animation:avatarlisten 2.2s ease-in-out infinite}
.avatarbox.listening::before{border-style:dashed;animation:avatarwave 2.2s ease-out infinite}
#headavatar.speaking{animation:headbreathe 1.1s ease-in-out infinite}
#headavatar.listening{animation:headlisten 2.2s ease-in-out infinite}
@keyframes avatarbreathe{0%,100%{transform:scale(1)}50%{transform:scale(1.06)}}
@keyframes headbreathe{0%,100%{transform:translateX(-50%) scale(1)}50%{transform:translateX(-50%) scale(1.06)}}
@keyframes avatarlisten{0%,100%{transform:scale(1)}50%{transform:scale(1.025)}}
@keyframes headlisten{0%,100%{transform:translateX(-50%) scale(1)}50%{transform:translateX(-50%) scale(1.025)}}
@keyframes avatarwave{0%{transform:scale(1);opacity:.55}100%{transform:scale(1.45);opacity:0}}
.avatarbtn{background:#fff;color:#333;border:1px solid #e2e2e2;border-radius:999px;padding:10px 24px;font-size:16px;cursor:pointer;margin:4px 4px 10px 0}
#wavatar{cursor:pointer}
.wavatarbtn{margin-top:14px}
.brandlogo{position:absolute;left:22px;top:76px;width:44px;height:44px;border-radius:12px;box-shadow:0 1px 5px rgba(0,0,0,.10);z-index:3}
.wbrand{display:flex;align-items:center;justify-content:center;gap:14px;margin:28px auto 12px}
.wbrand img{width:52px;height:52px;border-radius:14px;flex:none;box-shadow:0 1px 5px rgba(0,0,0,.10)}
#welcome .wbrand h1{margin:0;text-align:left}
#namepill{position:absolute;left:50%;top:88px;transform:translateX(-50%);background:#fff;border-radius:22px;padding:5px 22px 7px;box-shadow:0 1px 6px rgba(0,0,0,.05);white-space:nowrap;z-index:2}
#ainame{font-size:20px;font-weight:700;line-height:1.25}
#aistatus{font-size:14px;color:#8a8a8a;line-height:1.3}
#menupanel{display:none;position:absolute;left:18px;right:18px;top:158px;z-index:57;max-width:640px;margin:0 auto;background:#fff;border-radius:18px;padding:14px;text-align:left;box-shadow:0 4px 18px rgba(0,0,0,.07)}
#menupanel.show{display:block}
#menupanel select,#menupanel input{font-size:16px;padding:9px;border:1px solid #ddd;border-radius:10px;background:#fff;width:100%;margin-bottom:10px}
#menupanel a{color:#1677ff;text-decoration:none;font-size:16px}
#status{font-size:14px;color:#666;margin-bottom:10px}
#status .ok{color:#07996b}#status .bad{color:#e64340}
#gwrow{display:none}
#msgs{flex:1;overflow-y:auto;padding:6px 18px 10px;max-width:820px;width:100%;margin:0 auto}
.msg{margin:0 0 12px;display:flex}.msg.me{justify-content:flex-end}
.bubble{max-width:88%;padding:13px 18px;border-radius:22px;line-height:1.45;font-size:19px;white-space:pre-wrap;word-break:break-word;background:#ececec;color:#1c1c1c}
.msg.me .bubble{background:#d9cdc2;color:#1c1c1c}
.meta{font-size:13px;color:#999;margin:4px 6px 0}
.speak{display:block;margin:6px 4px 0;background:#fff;color:#555;border:1px solid #e2e2e2;border-radius:999px;padding:5px 16px;font-size:14px;cursor:pointer}
footer{flex:none;padding:6px 18px calc(4px + env(safe-area-inset-bottom))}
.opts,.quick{display:none;max-width:820px;margin:0 auto 10px;gap:8px;flex-wrap:wrap}
.opts.show,.quick.show{display:flex}
.opt,.qbtn{background:#fff;color:#333;border:1px solid #e2e2e2;border-radius:999px;padding:11px 18px;font-size:17px;font-weight:600;cursor:pointer}
.opt.on{background:#333;color:#fff}
.foot{max-width:820px;margin:0 auto;display:flex;align-items:center;gap:4px;background:#ececec;border-radius:999px;padding:5px 6px 5px 14px;min-height:54px}
#plusbtn{background:none;border:0;font-size:30px;font-weight:300;line-height:1;color:#1c1c1c;cursor:pointer;padding:2px 8px 5px}
#input{flex:1;min-width:0;resize:none;font-size:18px;padding:9px 4px;border:0;background:transparent;font-family:inherit;outline:none;max-height:110px;color:#1c1c1c}
#input::placeholder{color:#a3a3a3}
#voice{background:none;border:0;padding:8px;cursor:pointer;display:flex;flex:none}
#send{background:#d9cdc2;color:#111;border:0;border-radius:50%;width:44px;height:44px;cursor:pointer;flex:none;display:flex;align-items:center;justify-content:center;padding:0}
#send svg{display:block}
#send:disabled{opacity:.45}
#bottomnav{max-width:820px;margin:2px auto 0;display:flex;justify-content:space-around;align-items:center;padding:8px 6px 6px}
#bottomnav button{background:none;border:0;padding:4px 10px;cursor:pointer;display:flex;color:#9a9a9a}
#bottomnav button.on{color:#111}
#callui{display:none;position:fixed;inset:0;background:#fafaf9;color:#222;z-index:50;flex-direction:column;align-items:center;justify-content:center;padding:24px;text-align:center}
#callui.show{display:flex}
#avatar{width:150px;height:150px;border-radius:50%;background:#e7e1da;color:#4a423a;display:flex;align-items:center;justify-content:center;font-size:52px;font-weight:700;box-shadow:0 0 0 0 rgba(0,0,0,.12)}
#callui.listening #avatar{animation:pulse 1.6s infinite}
#callui.speaking #avatar{animation:pulse 1s infinite}
#callui.thinking #avatar{filter:saturate(.5)}
@keyframes pulse{0%{box-shadow:0 0 0 0 rgba(0,0,0,.12)}70%{box-shadow:0 0 0 34px rgba(0,0,0,0)}100%{box-shadow:0 0 0 0 rgba(0,0,0,0)}}
#callstate{font-size:26px;font-weight:700;margin:26px 0 10px}
.loccard{display:flex;align-items:center;gap:10px;width:100%;box-sizing:border-box;margin:10px 0;padding:14px 16px;background:#fff;color:#1c1c1c;border:1px solid #ddd;border-radius:16px;font-size:17px;font-weight:600;text-decoration:none;text-align:left}.loccard .pin{font-size:22px;line-height:1}.loccard small{display:block;font-size:13px;font-weight:400;color:#8a8a8a;margin-top:2px}
.bubble img,.subtitle img{display:block;max-width:100%;width:100%;max-height:46vh;object-fit:cover;border-radius:16px;margin:10px 0}
.subtitle{font-size:23px;line-height:1.55;max-width:680px;white-space:pre-wrap;word-break:break-word;margin:6px 0}
#calluser{color:#8a6d4b;min-height:36px}
#callai{color:#222;font-weight:600;min-height:72px}
#callnotice{color:#b25e09;font-size:20px;line-height:1.5;max-width:680px;min-height:30px;margin-top:8px}
#hangup{display:none;background:#e64340;color:#fff;border:0;border-radius:999px;padding:16px 52px;font-size:21px;font-weight:700;margin-top:30px;cursor:pointer}
#startbtn{background:#222;color:#fff;border:0;border-radius:999px;padding:18px 60px;font-size:23px;font-weight:700;margin-top:30px;cursor:pointer}
#voicebtn{margin-top:16px;background:#fff;color:#333;border:1px solid #e2e2e2;border-radius:999px;padding:10px 26px;font-size:17px;cursor:pointer}
#voicepanel{display:none;flex-wrap:wrap;gap:10px;justify-content:center;max-width:560px;margin-top:14px}
#voicepanel.show{display:flex}
.vopt{background:#fff;color:#333;border:1px solid #e2e2e2;border-radius:999px;padding:12px 20px;font-size:17px;cursor:pointer}
.vopt.on{background:#222;color:#fff;border-color:#222;font-weight:700}
#totype{margin-top:auto;background:#fff;color:#555;border:1px solid #e2e2e2;border-radius:999px;padding:10px 26px;font-size:16px;cursor:pointer}

#welcome{display:none;position:fixed;inset:0;background:#fff;z-index:60;overflow-y:auto;padding:56px 28px calc(40px + env(safe-area-inset-bottom));text-align:left;font-family:-apple-system,BlinkMacSystemFont,"SF Pro Display","PingFang SC","Helvetica Neue",Arial,sans-serif;color:#1d1d1f;-webkit-font-smoothing:antialiased}
#welcome.show{display:block}
#welcome>*{max-width:520px;margin-left:auto;margin-right:auto}
#wavatar{width:104px;height:104px;margin:0 auto;border-radius:50%;background:#f5f5f7;color:#1d1d1f;display:flex;align-items:center;justify-content:center;font-size:36px;font-weight:600;letter-spacing:.02em}
.wavatarbtn{display:block;margin:14px auto 0;background:none;border:0;color:#0066cc;font-size:16px;padding:6px 10px;cursor:pointer;font-family:inherit}
#welcome h1{font-size:38px;line-height:1.15;font-weight:700;letter-spacing:-.02em;text-align:center;margin:28px auto 12px}
#welcome .wgreet{font-size:19px;line-height:1.55;color:#6e6e73;text-align:center;margin:0 auto}
.wfeats{background:#f5f5f7;border-radius:18px;margin:36px auto 0;overflow:hidden}
.wfeat{display:flex;align-items:center;justify-content:space-between;padding:16px 20px;font-size:17px;font-weight:500;color:#1d1d1f;border-bottom:1px solid rgba(0,0,0,.06)}
.wfeat:last-child{border-bottom:0}
.wfeat::after{content:"›";color:#c7c7cc;font-size:22px;line-height:1}
.wlabel{font-size:15px;font-weight:600;color:#6e6e73;letter-spacing:.01em;margin:36px auto 10px;padding-left:4px}
#wname{display:block;width:100%;box-sizing:border-box;font-size:18px;padding:16px 18px;border:0;border-radius:14px;background:#f5f5f7;color:#1d1d1f;outline:none;font-family:inherit}
#wname:focus{box-shadow:0 0 0 3px rgba(0,102,204,.25)}
.wvoices{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin:0 auto}
.wvopt{background:#f5f5f7;color:#1d1d1f;border:0;border-radius:14px;padding:15px 12px;font-size:16px;cursor:pointer;font-family:inherit}
.wvopt.on{background:#0071e3;color:#fff;font-weight:600}
#wstart{display:block;width:100%;margin:40px auto 0;background:#0071e3;color:#fff;border:0;border-radius:980px;padding:17px 24px;font-size:19px;font-weight:600;cursor:pointer;font-family:inherit}
#wstart:active{background:#0066cc}
#guide{display:none;position:fixed;inset:0;background:rgba(20,20,20,.45);z-index:70}
#guide.show{display:block}
#guidearrow{position:absolute;top:86px;right:34px;font-size:64px;color:#fff;animation:guidebounce 1s infinite;text-shadow:0 2px 10px rgba(0,0,0,.4)}
@keyframes guidebounce{0%,100%{transform:translateY(0) rotate(-18deg)}50%{transform:translateY(-20px) rotate(-18deg)}}
#guidetext{position:absolute;top:170px;right:22px;left:22px;text-align:center;color:#fff;font-size:24px;font-weight:700;line-height:1.5;text-shadow:0 2px 10px rgba(0,0,0,.5)}
#guidebtn{position:absolute;left:50%;transform:translateX(-50%);bottom:calc(110px + env(safe-area-inset-bottom));background:#222;color:#fff;border:0;border-radius:999px;padding:20px 44px;font-size:24px;font-weight:700;cursor:pointer;box-shadow:0 6px 20px rgba(0,0,0,.35);white-space:nowrap;animation:guidepulse 1.4s infinite}
@keyframes guidepulse{0%,100%{transform:translateX(-50%) scale(1)}50%{transform:translateX(-50%) scale(1.06)}}
#guideskip{position:absolute;left:50%;transform:translateX(-50%);bottom:calc(48px + env(safe-area-inset-bottom));background:transparent;color:#fff;border:1px solid rgba(255,255,255,.7);border-radius:999px;padding:10px 28px;font-size:17px;cursor:pointer}
</style></head><body>
<header>
<button id="menubtn" onclick="toggleMenu()" title="菜单"><svg width="26" height="26" viewBox="0 0 24 24" fill="none" stroke="#222" stroke-width="2" stroke-linecap="round"><path d="M4 7h16M4 12h16"/></svg></button>
<img class="brandlogo" src="data:image/webp;base64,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" alt="在溧水logo">
<div id="headavatar" class="avatarbox" onclick="pickAvatar()" title="点这里换头像"><span class="avatartext">AI</span><img class="avatarimg" alt="AI头像"></div>
<div id="namepill"><div id="ainame">在溧水生活小助理</div><div id="aistatus">在线 · 可以语音聊天</div></div>
<div id="capsule">
<button id="phonebtn" onclick="toggleCall()" title="语音通话"><svg width="32" height="32" viewBox="0 0 24 24"><path d="M22 16.92v3a2 2 0 0 1-2.18 2 19.79 19.79 0 0 1-8.63-3.07 19.5 19.5 0 0 1-6-6A19.79 19.79 0 0 1 2.12 4.18 2 2 0 0 1 4.11 2h3a2 2 0 0 1 2 1.72c.13.96.36 1.9.7 2.81a2 2 0 0 1-.45 2.11L8.09 9.91a16 16 0 0 0 6 6l1.27-1.27a2 2 0 0 1 2.11-.45c.91.34 1.85.57 2.81.7A2 2 0 0 1 22 16.92z"/></svg></button>
<button id="giftbtn" onclick="openVoices()" title="音色"><svg width="30" height="30" viewBox="0 0 24 24" fill="none" stroke="#1c1c1c" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="8" width="18" height="4"/><path d="M5 12v9h14v-9M12 8v13M12 8s-4.5.2-4.5-2.2C7.5 3.6 10.6 3.4 12 8zM12 8s4.5.2 4.5-2.2C16.5 3.6 13.4 3.4 12 8z"/></svg></button>
</div>
<div id="menupanel">
<select id="model"><option value="auto">auto（自动选节点）</option></select>
<div id="status">正在检测节点…</div>
<div id="gwrow"><input id="gwkey" type="password" placeholder="网关访问 Key（只存本机浏览器）"></div>
<button class="avatarbtn" onclick="pickAvatar()">换头像（上传图片）</button><button class="avatarbtn" id="avatarremove" onclick="removeAvatar()" style="display:none">恢复默认头像</button>
<input id="avatarfile" type="file" accept="image/*" style="display:none" onchange="handleAvatarFile(this)">
<button id="voicebtn" onclick="toggleVoices()">音色</button><div id="voicepanel"><button class="vopt" data-voice="zh-CN-XiaoxiaoNeural" onclick="pickVoice('zh-CN-XiaoxiaoNeural')">晓晓 · 女声</button><button class="vopt" data-voice="zh-CN-XiaoyiNeural" onclick="pickVoice('zh-CN-XiaoyiNeural')">晓伊 · 女声</button><button class="vopt" data-voice="zh-CN-YunxiNeural" onclick="pickVoice('zh-CN-YunxiNeural')">云希 · 男声</button><button class="vopt" data-voice="zh-CN-YunyangNeural" onclick="pickVoice('zh-CN-YunyangNeural')">云扬 · 男声</button><button class="vopt" data-voice="zh-CN-liaoning-XiaobeiNeural" onclick="pickVoice('zh-CN-liaoning-XiaobeiNeural')">辽宁晓北</button><button class="vopt" data-voice="zh-CN-shaanxi-XiaoniNeural" onclick="pickVoice('zh-CN-shaanxi-XiaoniNeural')">陕西晓妮</button><button class="vopt" data-voice="zh-CN-XiaochenNeural" onclick="pickVoice('zh-CN-XiaochenNeural')">晓辰 · 女声</button><button class="vopt" data-voice="zh-CN-XiaohanNeural" onclick="pickVoice('zh-CN-XiaohanNeural')">晓涵 · 女声</button><button class="vopt" data-voice="zh-CN-XiaomoNeural" onclick="pickVoice('zh-CN-XiaomoNeural')">晓墨 · 女声</button><button class="vopt" data-voice="zh-CN-XiaoruiNeural" onclick="pickVoice('zh-CN-XiaoruiNeural')">晓睿 · 女声</button><button class="vopt" data-voice="zh-CN-YunfengNeural" onclick="pickVoice('zh-CN-YunfengNeural')">云枫 · 男声</button><button class="vopt" data-voice="zh-CN-YunhaoNeural" onclick="pickVoice('zh-CN-YunhaoNeural')">云皓 · 男声</button></div><br><a href="/admin">管理后台</a> &nbsp; <a href="#" onclick="showWelcome();return false;">重看引导</a>
</div>
</header>
<div id="msgs"><div class="msg"><div><div class="bubble">你好，我是你的生活小助理。找工作、吃喝玩乐、算工资、写文案、翻译、聊天陪伴，都可以交给我。点右上角电话就能语音聊天，也可以直接打字。</div><button class="speak" onclick="speakBubble(this)">朗读</button></div></div></div>
<div id="callui"><div id="avatar" class="avatarbox"><span class="avatartext">AI</span><img class="avatarimg" alt="AI头像"></div><div id="callstate">在溧水生活小助理</div>
<div class="subtitle" id="calluser"></div>
<div class="subtitle" id="callai">点下面的绿色按钮，开始跟我说话</div>
<div id="callnotice"></div>
<button id="startbtn" onclick="startCall()">开始说话</button>
<button id="hangup" onclick="hangup()">挂断</button>
<button id="totype" onclick="showTyping()">打字聊天</button></div>
<footer>
<div class="opts" id="opts">
<button class="opt" id="opt-jobs" onclick="enterJobs()">溧水找工作</button>
<button class="opt" onclick="ask('我想在溧水租房，有什么房源或租房建议？')">租房</button>
<button class="opt" onclick="ask('溧水有什么团购拼单？怎么参加？')">团购拼单</button>
<button class="opt" onclick="ask('在溧水常用工具都有什么？怎么用？')">常用工具</button>
</div>
<div class="quick" id="quick">
<button class="qbtn" onclick="ask('溧水普工岗位有哪些？')">普工</button>
<button class="qbtn" onclick="ask('溧水电子厂岗位有哪些？')">电子厂</button>
<button class="qbtn" onclick="ask('溧水仓储物流岗位有哪些？')">仓储物流</button>
<button class="qbtn" onclick="ask('溧水薪资最高的岗位有哪些？')">薪资最高的</button>
<button class="qbtn" onclick="ask('溧水包吃住的岗位有哪些？')">包吃住的</button>
</div>
<div class="foot"><button id="plusbtn" onclick="toggleOpts()" title="常用功能">+</button>
<textarea id="input" rows="1" placeholder="消息"></textarea>
<button id="voice" onclick="voiceInput()" title="语音输入"><svg width="26" height="26" viewBox="0 0 24 24" fill="none" stroke="#1c1c1c" stroke-width="1.9" stroke-linecap="round"><rect x="9" y="3" width="6" height="11" rx="3"/><path d="M5 11a7 7 0 0 0 14 0M12 18v3"/></svg></button>
<button id="send" onclick="send()" title="发送"><svg width="18" height="18" viewBox="0 0 24 24"><rect x="4" y="4" width="16" height="16" rx="3.5" fill="#111"/></svg></button></div>
<nav id="bottomnav">
<button class="on" onclick="navChat()" title="聊天"><svg width="30" height="30" viewBox="0 0 24 24"><path d="M12 3C6.5 3 2 6.9 2 11.7c0 2.7 1.5 5.1 3.8 6.6-.2 1.2-.8 2.6-1.8 3.7 2.2-.2 4.2-1.1 5.6-2.1.8.2 1.6.3 2.4.3 5.5 0 10-3.9 10-8.5S17.5 3 12 3z" fill="#111"/></svg></button>
<button onclick="ask('在溧水常用工具都有什么？怎么用？')" title="常用工具"><svg width="29" height="29" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="M6 3h9l4 4v14H6z"/><path d="M15 3v4h4M9 12h6M9 16h6"/></svg></button>
<button onclick="ask('溧水有什么好吃的好玩的？推荐一下')" title="吃喝玩乐"><svg width="29" height="29" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="M9 18h6M10 21h4M12 3a6 6 0 0 1 3.5 10.9c-.7.5-1 1.2-1.1 2.1h-4.8c-.1-.9-.4-1.6-1.1-2.1A6 6 0 0 1 12 3z"/></svg></button>
<button onclick="enterJobs()" title="找工作"><svg width="29" height="29" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><rect x="4" y="4" width="16" height="16" rx="4"/><path d="m8.5 12.5 2.5 2.5 4.5-5"/></svg></button>
<button onclick="toggleOpts()" title="全部功能"><svg width="29" height="29" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linejoin="round"><path d="M12 3l3 3-3 3-3-3zM5.5 13l3 3-3 3-3-3zM18.5 13l3 3-3 3-3-3z"/></svg></button>
</nav></footer>
<div id="welcome">
<div id="wavatar" class="avatarbox" onclick="pickAvatar()" title="点这里换头像"><span class="avatartext">AI</span><img class="avatarimg" alt="AI头像"></div>
<button class="avatarbtn wavatarbtn" onclick="pickAvatar()">上传图片作头像</button>
<div class="wbrand"><img src="data:image/webp;base64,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" alt="在溧水logo"><h1>欢迎来到在溧水</h1></div>
<div class="wgreet">很高兴认识你，我是你的生活小助理。下面这些都可以交给我，今天想让我帮你做点什么呢？</div>
<div class="wfeats">
<div class="wfeat">找工作</div><div class="wfeat">吃喝玩乐</div><div class="wfeat">算工资</div>
<div class="wfeat">写文案</div><div class="wfeat">翻译</div><div class="wfeat">聊天陪伴</div>
</div>
<div class="wlabel">你愿意叫我什么名字？</div>
<input id="wname" type="text" maxlength="12" placeholder="比如：桃子酱、小溧、阿水">
<div class="wlabel">选一个你喜欢的声音（点一下试听）</div>
<div class="wvoices">
<button class="wvopt" data-voice="zh-CN-XiaoxiaoNeural" onclick="pickVoice('zh-CN-XiaoxiaoNeural')">晓晓 · 女声</button>
<button class="wvopt" data-voice="zh-CN-XiaoyiNeural" onclick="pickVoice('zh-CN-XiaoyiNeural')">晓伊 · 女声</button>
<button class="wvopt" data-voice="zh-CN-YunxiNeural" onclick="pickVoice('zh-CN-YunxiNeural')">云希 · 男声</button>
<button class="wvopt" data-voice="zh-CN-YunyangNeural" onclick="pickVoice('zh-CN-YunyangNeural')">云扬 · 男声</button>
<button class="wvopt" data-voice="zh-CN-liaoning-XiaobeiNeural" onclick="pickVoice('zh-CN-liaoning-XiaobeiNeural')">辽宁晓北</button>
<button class="wvopt" data-voice="zh-CN-shaanxi-XiaoniNeural" onclick="pickVoice('zh-CN-shaanxi-XiaoniNeural')">陕西晓妮</button>
<button class="wvopt" data-voice="zh-CN-XiaochenNeural" onclick="pickVoice('zh-CN-XiaochenNeural')">晓辰 · 女声</button>
<button class="wvopt" data-voice="zh-CN-XiaohanNeural" onclick="pickVoice('zh-CN-XiaohanNeural')">晓涵 · 女声</button>
<button class="wvopt" data-voice="zh-CN-XiaomoNeural" onclick="pickVoice('zh-CN-XiaomoNeural')">晓墨 · 女声</button>
<button class="wvopt" data-voice="zh-CN-XiaoruiNeural" onclick="pickVoice('zh-CN-XiaoruiNeural')">晓睿 · 女声</button>
<button class="wvopt" data-voice="zh-CN-YunfengNeural" onclick="pickVoice('zh-CN-YunfengNeural')">云枫 · 男声</button>
<button class="wvopt" data-voice="zh-CN-YunhaoNeural" onclick="pickVoice('zh-CN-YunhaoNeural')">云皓 · 男声</button>
</div>
<button id="wstart" onclick="closeWelcome()">开始聊天</button>
</div>
<div id="guide">
<div id="guidearrow">➚</div>
<div id="guidetext">点右上角的电话按钮<br>就能像打电话一样跟我说话</div>
<button id="guidebtn" onclick="guideCall()">点这里语音聊天</button>
<button id="guideskip" onclick="hideGuide()">先打字聊天</button>
</div>

<script>
let history=[];
let aiName=localStorage.getItem('aiName')||'';
let awaitingName=false;
function applyAiName(){if(aiName){$('callstate').textContent=aiName+' · 在溧水生活小助理';
document.querySelectorAll('.avatartext').forEach(el=>el.textContent=aiName.slice(0,2));
$('ainame').textContent=aiName;document.title=aiName+' · 在溧水';}}
function applyAvatar(){const d=localStorage.getItem('aiAvatar')||'';
document.querySelectorAll('.avatarbox').forEach(el=>{el.classList.toggle('hasimg',!!d);
const img=el.querySelector('.avatarimg');if(img){if(d)img.src=d;else img.removeAttribute('src');}});
const rb=$('avatarremove');if(rb)rb.style.display=d?'':'none';}
function pickAvatar(){$('avatarfile').click();}
function removeAvatar(){localStorage.removeItem('aiAvatar');applyAvatar();}
function handleAvatarFile(input){const f=input.files&&input.files[0];input.value='';
if(!f)return;
if(f.type&&f.type.indexOf('image/')!==0){alert('请选择图片文件');return;}
const url=URL.createObjectURL(f);const img=new Image();
img.onload=()=>{try{const side=Math.min(img.naturalWidth,img.naturalHeight);
if(!side)throw new Error('bad image');
const c=document.createElement('canvas');c.width=256;c.height=256;
const ctx=c.getContext('2d');ctx.fillStyle='#fff';ctx.fillRect(0,0,256,256);
ctx.drawImage(img,(img.naturalWidth-side)/2,(img.naturalHeight-side)/2,side,side,0,0,256,256);
localStorage.setItem('aiAvatar',c.toDataURL('image/jpeg',0.85));applyAvatar();}
catch(e){alert('头像保存失败，换一张小一点的图片试试');}
URL.revokeObjectURL(url);};
img.onerror=()=>{URL.revokeObjectURL(url);alert('这张图片读不出来，换一张试试');};
img.src=url;}
function setAvatarState(state){document.querySelectorAll('.avatarbox').forEach(el=>{
el.classList.toggle('speaking',state==='speaking');
el.classList.toggle('listening',state==='listening');});}
function toggleMenu(){$('menupanel').classList.toggle('show');}
function openVoices(){$('menupanel').classList.add('show');$('voicepanel').classList.add('show');}
function navChat(){const m=$('msgs');m.scrollTop=m.scrollHeight;$('input').focus();}
function toggleOpts(){$('opts').classList.toggle('show');}
function showWelcome(){$('wname').value=aiName||'';
if(aiName)document.querySelectorAll('.avatartext').forEach(el=>el.textContent=aiName.slice(0,2));applyAvatar();
$('menupanel').classList.remove('show');$('welcome').classList.add('show');}
function saveWelcomeName(){const n=$('wname').value.trim();
if(n){aiName=n;localStorage.setItem('aiName',n);applyAiName();}}
function closeWelcome(){saveWelcomeName();localStorage.setItem('welcomed','1');
$('welcome').classList.remove('show');$('guide').classList.add('show');}
function hideGuide(){$('guide').classList.remove('show');$('input').focus();}
function guideCall(){hideGuide();startCall();}
function maybeWelcome(){if(localStorage.getItem('welcomed')!=='1')showWelcome();}
function extractName(t){t=t.trim().replace(/[。！？!?，,、\s]+$/,'');
let m=t.match(/(?:叫你|你叫|名字叫|就叫|起名叫|取名叫)\s*([^，。！？!?\s]{1,12})/);
if(m)return m[1];
m=t.match(/^([^，。！？!?\s]{1,12}?)(?:吧|呀|啊|啦)?$/);
return m?m[1]:'';}
const $=id=>document.getElementById(id);
function stripImages(t){return (t||'').replace(/!\[[^\]]*\]\([^)]*\)/g,'').replace(/\[定位:[^\]]+\]/g,'').replace(/\n{3,}/g,'\n\n').trim();}
function imgSrc(u){return /^http:\/\//i.test(u)?'/api/img?u='+encodeURIComponent(u):u;}
function renderRich(el,text){el.dataset.raw=text;el.textContent='';
const re=/!\[([^\]]*)\]\((https?:\/\/[^)\s]+|\/[^)\s]+)\)|\[定位:([^\]]+)\]/g;let last=0,m;
while((m=re.exec(text))){if(m.index>last)el.appendChild(document.createTextNode(text.slice(last,m.index)));
if(m[3]){const place=m[3].trim();const a=document.createElement('a');a.className='loccard';
a.href='https://uri.amap.com/search?keyword='+encodeURIComponent(place)+'&city='+encodeURIComponent('南京');
a.target='_blank';a.rel='noopener';
const pin=document.createElement('span');pin.className='pin';pin.textContent='📍';a.appendChild(pin);
const tx=document.createElement('span');tx.textContent=place;
const sm=document.createElement('small');sm.textContent='点开在高德地图查看位置';tx.appendChild(sm);
a.appendChild(tx);el.appendChild(a);}
else{const img=document.createElement('img');img.alt=m[1]||'照片';img.loading='lazy';
img.referrerPolicy='no-referrer';img.src=imgSrc(m[2]);img.onerror=()=>img.remove();
el.appendChild(img);}last=m.index+m[0].length;}
if(last<text.length)el.appendChild(document.createTextNode(text.slice(last)));}
$('gwkey').value=localStorage.getItem('gwkey')||'';
$('gwkey').onchange=()=>localStorage.setItem('gwkey',$('gwkey').value.trim());
applyAiName();applyAvatar();
if('speechSynthesis' in window){speechSynthesis.getVoices();
if(speechSynthesis.onvoiceschanged!==undefined)speechSynthesis.onvoiceschanged=()=>speechSynthesis.getVoices();}
async function loadStatus(){try{const r=await fetch('/api/public/status');const d=await r.json();
const ready=d.providers.filter(p=>p.ready);
$('status').innerHTML=ready.length?
 '<span class="ok">● '+ready.length+' 个节点可用</span>：'+ready.map(p=>p.name).join('、'):
 '<span class="bad">● 暂无可用节点</span>：去<a href="/admin">管理后台</a>一键检测，或给节点填 Key';
const sel=$('model');const cur=sel.value;
sel.innerHTML=d.models.map(m=>'<option value="'+m+'">'+(m==='auto'?'auto（自动选节点）':m)+'</option>').join('');
if(d.models.includes(cur))sel.value=cur;
if(d.gateway_key_required){$('gwrow').style.display='block';$('menupanel').classList.add('show');}
}catch(e){$('status').textContent='节点状态检测失败';}}
function addMsg(role,text,meta){const wrap=document.createElement('div');
wrap.className='msg'+(role==='user'?' me':'');
wrap.innerHTML='<div><div class="bubble"></div>'+(meta?'<div class="meta"></div>':'')+'</div>';
renderRich(wrap.querySelector('.bubble'),text);
if(meta)wrap.querySelector('.meta').textContent=meta;
if(role==='assistant'){const b=document.createElement('button');
b.className='speak';b.textContent='朗读';b.onclick=()=>speakBubble(b);
wrap.firstChild.appendChild(b);}
$('msgs').appendChild(wrap);$('msgs').scrollTop=$('msgs').scrollHeight;
return wrap.querySelector('.bubble');}
function ask(text){if($('send').disabled)return;$('input').value=text;send();}
function enterJobs(){$('quick').classList.add('show');
$('opt-jobs').classList.add('on');
ask('我想在溧水找工作，有什么岗位？');}
function speakBubble(btn){const bubble=btn.parentNode.querySelector('.bubble');
const text=bubble?stripImages(bubble.dataset.raw||bubble.textContent):'';
if(!text||text==='正在思考…')return;
if(speakingNow){stopSpeaking();return;}
unlockAudio();speakAll(text,()=>{});}let recog=null,recording=false;
let mediaRec=null,recStream=null,recChunks=[],recCtx=null,recVadTimer=null,recOnDone=null,recDiscard=false,recStartedAt=0,recSpeechAt=0,recLastLoudAt=0;
async function transcribe(blob){const headers={'Content-Type':blob.type||'audio/webm'};
const k=$('gwkey').value.trim();if(k)headers['Authorization']='Bearer '+k;
const r=await fetch('/api/asr',{method:'POST',headers,body:blob});
const d=await r.json().catch(()=>({}));
if(!r.ok)throw new Error(d.error||('语音识别失败 HTTP '+r.status));
return (d.text||'').trim();}
function pickRecMime(){if(!window.MediaRecorder)return '';
const list=['audio/webm;codecs=opus','audio/webm','audio/mp4','audio/ogg;codecs=opus','audio/ogg'];
for(const m of list){try{if(MediaRecorder.isTypeSupported(m))return m;}catch(e){}}
return '';}
async function startRecording(onDone){if(mediaRec)return true;
if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia||!window.MediaRecorder)return false;
try{if(!recStream||!recStream.active)
recStream=await navigator.mediaDevices.getUserMedia({audio:{echoCancellation:true,noiseSuppression:true}});}
catch(e){return false;}
const mime=pickRecMime();recChunks=[];recDiscard=false;recOnDone=onDone;
try{mediaRec=mime?new MediaRecorder(recStream,{mimeType:mime}):new MediaRecorder(recStream);}
catch(e){mediaRec=null;return false;}
mediaRec.ondataavailable=e=>{if(e.data&&e.data.size)recChunks.push(e.data);};
mediaRec.onstop=()=>{const done=recOnDone;recOnDone=null;
const type=(mediaRec&&mediaRec.mimeType)||mime||'audio/webm';mediaRec=null;
if(recVadTimer){clearInterval(recVadTimer);recVadTimer=null;}
if(recCtx){try{recCtx.close();}catch(e){}recCtx=null;}
$('voice').classList.remove('rec');
if(recDiscard||!done)return;
const blob=new Blob(recChunks,{type});
done(blob.size>1200&&recSpeechAt?blob:null);};
recStartedAt=Date.now();recSpeechAt=0;recLastLoudAt=0;
try{mediaRec.start(250);}catch(e){mediaRec=null;return false;}
$('voice').classList.add('rec');
try{const AC=window.AudioContext||window.webkitAudioContext;
if(AC){recCtx=new AC();const src=recCtx.createMediaStreamSource(recStream);
const an=recCtx.createAnalyser();an.fftSize=2048;src.connect(an);
const buf=new Uint8Array(an.fftSize);
recVadTimer=setInterval(()=>{if(!mediaRec)return;
an.getByteTimeDomainData(buf);let sum=0;
for(let i=0;i<buf.length;i++){const v=(buf[i]-128)/128;sum+=v*v;}
const rms=Math.sqrt(sum/buf.length);const now=Date.now();
if(rms>0.018){if(!recSpeechAt)recSpeechAt=now;recLastLoudAt=now;}
if(recSpeechAt&&now-recLastLoudAt>1400&&now-recStartedAt>900)stopRecording();
else if(!recSpeechAt&&now-recStartedAt>9000)stopRecording();
else if(now-recStartedAt>30000)stopRecording();},100);}}
catch(e){/* 无 VAD 时靠点麦克风停 */}
return true;}
function stopRecording(discard){if(!mediaRec)return;
recDiscard=!!discard;try{mediaRec.stop();}catch(e){mediaRec=null;}}
function stopRecStream(){stopRecording(true);
if(recStream){recStream.getTracks().forEach(t=>{try{t.stop();}catch(e){}});recStream=null;}}
async function recordInput(){const ok=await startRecording(async blob=>{
recording=false;$('aistatus').textContent='在线 · 可以语音聊天';
if(!blob){alert('没听清，请再说一次，或打字发送');return;}
$('aistatus').textContent='正在识别你说的话…';
try{const t=await transcribe(blob);
$('aistatus').textContent='在线 · 可以语音聊天';
if(t){$('input').value=t;send();}else alert('没听清，请再说一次，或打字发送');}
catch(e){$('aistatus').textContent='在线 · 可以语音聊天';alert(e.message);}});
if(!ok){alert('没有麦克风权限，请允许后再试，或打字发送');return;}
recording=true;$('aistatus').textContent='在录音…说完停一下自动发送，也可再点麦克风发送';}
function voiceInput(){if(callOn&&mediaRec){stopRecording();return;}
if(recording){if(mediaRec)stopRecording();else if(recog)recog.stop();return;}
const SR=window.SpeechRecognition||window.webkitSpeechRecognition;
if(!SR){recordInput();return;}
recog=new SR();recog.lang='zh-CN';recog.interimResults=true;recog.continuous=false;
let finalText='';
recog.onstart=()=>{recording=true;$('voice').classList.add('rec');
$('aistatus').textContent='在听你说…再点麦克风停';};
recog.onresult=e=>{let interim='';
for(let i=e.resultIndex;i<e.results.length;i++){
if(e.results[i].isFinal)finalText+=e.results[i][0].transcript;
else interim+=e.results[i][0].transcript;}
$('input').value=finalText+interim;};
recog.onerror=e=>{if(e.error==='not-allowed')
alert('没有麦克风权限，请允许后再试，或打字发送');
else if(e.error==='service-not-allowed'||e.error==='network'||e.error==='audio-capture'){
recording=false;$('voice').classList.remove('rec');recordInput();}
else if(e.error!=='aborted')alert('没听清，请再说一次，或打字发送');};
recog.onend=()=>{if(recording&&mediaRec)return;
recording=false;$('voice').classList.remove('rec');
$('aistatus').textContent='在线 · 可以语音聊天';
const t=finalText.trim()||$('input').value.trim();
if(t){$('input').value=t;send();}};
try{recog.start();}catch(e){recordInput();}}
let callOn=false,callBusy=false,callRecog=null,callTimer=null,callErrs=0,useRecordMode=false;
function syncPhoneBtn(){const b=$('phonebtn');if(!b)return;b.classList.toggle('incall',callOn);b.title=callOn?'挂断':'语音通话';}
function toggleCall(){if(callOn)hangup();else startCall();}
function setCallState(state,text){$('aistatus').textContent=text;setAvatarState(state);}
function switchToRecordMode(msg){if(useRecordMode)return;useRecordMode=true;
addMsg('assistant',msg||'这个浏览器不能直接听你说话，我切到录音模式：你说完停一下，我会自动识别，也可以点麦克风发送。');}
async function recordListen(){if(!callOn||callBusy)return;
setCallState('listening','在听你说…说完停一下自动发送，也可点麦克风发送');
const ok=await startRecording(async blob=>{
if(!callOn||callBusy)return;
if(!blob){setCallState('listening','没听清，继续听你说…');scheduleCallRestart();return;}
callBusy=true;setCallState('thinking','正在识别你说的话…');
try{const t=await transcribe(blob);
if(!callOn){callBusy=false;return;}
if(!t){callBusy=false;setCallState('listening','没听清，继续听你说…');scheduleCallRestart();return;}
callAsk(t);}
catch(e){callBusy=false;if(!callOn)return;
addMsg('assistant',e.message+'。你再说一次试试。');
setCallState('listening','在听你说…');scheduleCallRestart();}});
if(!ok&&callOn){callOn=false;callBusy=false;syncPhoneBtn();
setCallState('','没有麦克风权限');
addMsg('assistant','没有麦克风权限，请在浏览器设置里允许麦克风后再点电话按钮，或直接打字聊天。');}}
function callListen(){if(!callOn||callBusy)return;
const SR=window.SpeechRecognition||window.webkitSpeechRecognition;
if(!SR||useRecordMode){recordListen();return;}
setCallState('listening','在听你说');
callRecog=new SR();callRecog.lang='zh-CN';
callRecog.continuous=true;callRecog.interimResults=true;
callRecog.onresult=e=>{callErrs=0;let interim='',finalText='';
for(let i=e.resultIndex;i<e.results.length;i++){
if(e.results[i].isFinal)finalText+=e.results[i][0].transcript;
else interim+=e.results[i][0].transcript;}
if(interim&&!callBusy)$('aistatus').textContent='你：'+interim;
const t=finalText.trim();
if(t&&!callBusy){callBusy=true;try{callRecog.stop();}catch(err){}
callAsk(t);}};
callRecog.onerror=e=>{if(!callOn||callBusy)return;
if(e.error==='not-allowed'){callOn=false;callBusy=false;syncPhoneBtn();
setCallState('','没有麦克风权限');
addMsg('assistant','没有麦克风权限，请在浏览器设置里允许麦克风后再点电话按钮，或直接打字聊天。');
return;}
if(e.error==='service-not-allowed'||e.error==='network'||e.error==='audio-capture'){
switchToRecordMode();scheduleCallRestart();return;}
callErrs++;
if(callErrs>=2){callErrs=0;switchToRecordMode();scheduleCallRestart();return;}
setCallState('listening','没听清，正在重新听…');
scheduleCallRestart();};
callRecog.onend=()=>{if(callOn&&!callBusy)scheduleCallRestart();};
try{callRecog.start();}catch(e){switchToRecordMode();scheduleCallRestart();}}
function scheduleCallRestart(){if(!callOn||callBusy||callTimer)return;
callTimer=setTimeout(()=>{callTimer=null;callListen();},
1000+Math.random()*2000);}
async function callAsk(text){
if(awaitingName){const n=extractName(text);
if(n){aiName=n;localStorage.setItem('aiName',n);awaitingName=false;applyAiName();
addMsg('user',text);history.push({role:'user',content:text});
const ans='好呀，以后我就叫'+n+'啦。欢迎来到在溧水。在这里，找工作、吃喝玩乐、算工资、写文案、翻译、聊天陪伴，都可以交给我。今天想让我帮你做点什么呢？';
addMsg('assistant',ans);history.push({role:'assistant',content:ans});
setCallState('speaking','正在说…');
speakAll(ans,()=>{callBusy=false;if(callOn)callListen();});return;}}
setCallState('thinking','思考中…');
const answer=await sendText(text,false);
if(!callOn){callBusy=false;return;}
setCallState('speaking','正在说…');
speakAll(answer,()=>{callBusy=false;if(callOn)callListen();});}
function callNotice(t){const n=$('callnotice');if(n)n.textContent=t||'';}
let lastSpeakFailToken=0;
function speakFailBubble(reason,retryText,token){
if(token&&token===lastSpeakFailToken)return;lastSpeakFailToken=token||0;
const bubble=addMsg('assistant','语音没播出来：'+reason+'。先看上面的字幕，也可以点下面按钮再播一次。');
const b=document.createElement('button');b.className='speak';b.textContent='点这里播放语音';
b.onclick=()=>{stopSpeaking();unlockAudio();speakAll(retryText,()=>{});};
bubble.parentNode.appendChild(b);}
let ttsAudio=null,speakToken=0,speakingNow=false;
const TTS_VOICES=[['zh-CN-XiaoxiaoNeural','晓晓 · 女声'],['zh-CN-XiaoyiNeural','晓伊 · 女声'],
['zh-CN-YunxiNeural','云希 · 男声'],['zh-CN-YunyangNeural','云扬 · 男声'],
['zh-CN-liaoning-XiaobeiNeural','辽宁晓北'],['zh-CN-shaanxi-XiaoniNeural','陕西晓妮'],['zh-CN-XiaochenNeural','晓辰 · 女声'],['zh-CN-XiaohanNeural','晓涵 · 女声'],['zh-CN-XiaomoNeural','晓墨 · 女声'],['zh-CN-XiaoruiNeural','晓睿 · 女声'],['zh-CN-YunfengNeural','云枫 · 男声'],['zh-CN-YunhaoNeural','云皓 · 男声']];
let ttsVoice=localStorage.getItem('ttsVoice')||'zh-CN-XiaoxiaoNeural';
if(!TTS_VOICES.some(v=>v[0]===ttsVoice))ttsVoice='zh-CN-XiaoxiaoNeural';
function voiceName(){const v=TTS_VOICES.find(v=>v[0]===ttsVoice);return v?v[1]:'晓晓 · 女声';}
function applyVoiceUI(){const b=$('voicebtn');if(b)b.textContent='音色：'+voiceName()+' ▾';
document.querySelectorAll('.vopt,.wvopt').forEach(el=>el.classList.toggle('on',el.dataset.voice===ttsVoice));}
function toggleVoices(){const p=$('voicepanel');if(p)p.classList.toggle('show');}
function pickVoice(v){ttsVoice=v;localStorage.setItem('ttsVoice',v);applyVoiceUI();
stopSpeaking();unlockAudio();
speakAll('你好，我是你的生活小助理，这个声音你喜欢吗？',()=>{});}
applyVoiceUI();
let audioUnlocked=false,audioCtx=null;
const SILENT_WAV='data:audio/wav;base64,UklGRmQGAABXQVZFZm10IBAAAAABAAEAQB8AAIA+AAACABAAZGF0YUAGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA';
function unlockAudio(){try{
if(!audioCtx){const AC=window.AudioContext||window.webkitAudioContext;
if(AC)audioCtx=new AC();}
if(audioCtx&&audioCtx.state==='suspended')audioCtx.resume().catch(()=>{});
if('speechSynthesis' in window){try{speechSynthesis.getVoices();}catch(e){}}
if(!ttsAudio){ttsAudio=new Audio();ttsAudio.preload='auto';
ttsAudio.setAttribute('playsinline','');}
if(audioUnlocked||speakingNow)return;
ttsAudio.muted=false;ttsAudio.volume=1;ttsAudio.src=SILENT_WAV;
const p=ttsAudio.play();
if(p&&p.then)p.then(()=>{audioUnlocked=true;}).catch(()=>{audioUnlocked=false;});
}catch(e){}}
function stopSpeaking(){speakToken++;speakingNow=false;setAvatarState(callOn?'listening':'idle');
if(ttsAudio){try{ttsAudio.pause();ttsAudio.currentTime=0;}catch(e){}}
if('speechSynthesis' in window){try{speechSynthesis.cancel();}catch(e){}}}
function cleanSpeak(t){return stripImages(t).replace(/[#>*`_~]/g,'')
.replace(/\[([^\]]*)\]\([^)]*\)/g,'$1').replace(/\s+/g,' ').trim();}
function splitSpeak(text){const raw=text.match(/[^。！？!?；;\n]+[。！？!?；;]?/g)||[text];
const parts=[];raw.forEach(x=>{x=x.trim();while(x.length>120){
let cut=x.lastIndexOf('，',120);if(cut<40)cut=120;
parts.push(x.slice(0,cut+1));x=x.slice(cut+1).trim();}if(x)parts.push(x);});
return parts;}
async function fetchTts(part){const ctl=('AbortController' in window)?new AbortController():null;
const timer=ctl?setTimeout(()=>ctl.abort(),20000):null;
let r;try{r=await fetch('/api/tts?voice='+encodeURIComponent(ttsVoice)+'&text='+encodeURIComponent(part),
ctl?{signal:ctl.signal}:undefined);}
catch(e){throw new Error(e&&e.name==='AbortError'?'服务器语音生成超时（20秒）':'连不上服务器语音接口');}
finally{if(timer)clearTimeout(timer);}
if(!r.ok){let msg='';try{const d=await r.json();msg=d.error||'';}catch(e){}
throw new Error('服务器语音失败 HTTP '+r.status+(msg?'：'+msg:''));}
const blob=await r.blob();if(!blob.size)throw new Error('服务器语音返回了空音频');
return URL.createObjectURL(blob);}
function playUrl(url,token){return new Promise((resolve,reject)=>{
if(!ttsAudio)ttsAudio=new Audio();
ttsAudio.muted=false;ttsAudio.volume=1;ttsAudio.src=url;
let settled=false;const ok=()=>{if(!settled){settled=true;clearInterval(iv);resolve();}};
const bad=e=>{if(!settled){settled=true;clearInterval(iv);
if(e&&e.name==='NotAllowedError')audioUnlocked=false;
reject(e||new Error('play failed'));}};
ttsAudio.onended=ok;ttsAudio.onerror=()=>bad(new Error('音频播放出错'));
const iv=setInterval(()=>{if(token!==speakToken)ok();},300);
const p=ttsAudio.play();if(p&&p.then)p.then(()=>{audioUnlocked=true;}).catch(bad);});}
function speakBrowser(parts,done,token,reason){let finished=false;
const finish=msg=>{if(finished)return;finished=true;speakingNow=false;
if(token===speakToken)setAvatarState(callOn?'listening':'idle');
if(msg&&token===speakToken){callNotice(msg);
speakFailBubble((reason?reason+'；':'')+msg,parts.join(''),token);}done();};
if(!('speechSynthesis' in window)){
finish('语音暂时出不了声，先看字幕，你可以直接说话或点打字聊天');return;}
const allVoices=speechSynthesis.getVoices();
const vs=allVoices.filter(v=>v.lang&&v.lang.indexOf('zh')===0);
if(allVoices.length&&!vs.length){
finish('这个浏览器没有中文语音，先看字幕，你可以直接说话或点打字聊天');return;}
try{speechSynthesis.cancel();}catch(e){}
let i=0;const next=()=>{if(finished)return;
if(token!==speakToken){finish();return;}
if(i>=parts.length){finish();return;}
const part=parts[i++].trim();if(!part){next();return;}
const u=new SpeechSynthesisUtterance(part);
u.lang='zh-CN';u.rate=1;if(vs.length)u.voice=vs[0];
let started=false,advanced=false;
const adv=()=>{if(advanced)return;advanced=true;
clearTimeout(startTimer);clearTimeout(endTimer);next();};
const startTimer=setTimeout(()=>{if(!started){
try{speechSynthesis.cancel();}catch(e){}
finish('语音暂时出不了声，先看字幕，你可以直接说话或点打字聊天');}},3000);
const endTimer=setTimeout(adv,Math.max(8000,part.length*450));
u.onstart=()=>{started=true;clearTimeout(startTimer);};
u.onend=adv;u.onerror=()=>{if(!started){
clearTimeout(startTimer);clearTimeout(endTimer);
finish('语音暂时出不了声，先看字幕，你可以直接说话或点打字聊天');}
else adv();};
try{speechSynthesis.speak(u);}catch(e){
clearTimeout(startTimer);clearTimeout(endTimer);
finish('语音暂时出不了声，先看字幕，你可以直接说话或点打字聊天');}};
next();}
async function speakAll(text,done){text=cleanSpeak(text);
const token=++speakToken;speakingNow=true;
if(!text){speakingNow=false;setAvatarState(callOn?'listening':'idle');done();return;}
setAvatarState('speaking');
if(callOn)setCallState('speaking','正在准备语音…');
const parts=splitSpeak(text);
let ttsErr='';
const grab=part=>fetchTts(part).catch(e=>{ttsErr=e.message||'服务器语音失败';return null;});
let nextFetch=grab(parts[0]);
for(let i=0;i<parts.length;i++){
if(token!==speakToken){speakingNow=false;return;}
const url=await nextFetch;
nextFetch=(i+1<parts.length)?grab(parts[i+1]):null;
if(token!==speakToken){if(url)URL.revokeObjectURL(url);speakingNow=false;return;}
if(!url){speakBrowser(parts.slice(i),done,token,ttsErr);return;}
if(callOn)setCallState('speaking','正在说…');
try{await playUrl(url,token);}
catch(e){URL.revokeObjectURL(url);
if(token!==speakToken){speakingNow=false;return;}
const why=(e&&e.name==='NotAllowedError')?'浏览器拦截了自动播放':((e&&e.message)||'音频播放失败');
speakBrowser(parts.slice(i),done,token,why);return;}
URL.revokeObjectURL(url);}
if(token===speakToken){speakingNow=false;setAvatarState(callOn?'listening':'idle');done();}}function startCall(){unlockAudio();
const SR=window.SpeechRecognition||window.webkitSpeechRecognition;
if(recording&&recog)recog.stop();
if(recording&&mediaRec)stopRecording(true);
recording=false;
awaitingName=!aiName;
const greet=aiName?('你好，我是'+aiName+'，你的生活小助理，欢迎来到在溧水。找工作、吃喝玩乐、算工资、写文案、翻译、聊天陪伴，都可以交给我。今天想让我帮你做点什么呢？')
:'很高兴认识你，我是你的生活小助理，欢迎使用在溧水。你愿意叫我什么名字呀？';
if(!SR&&!(navigator.mediaDevices&&window.MediaRecorder)){
addMsg('assistant','这个浏览器既不能语音识别也不能录音，请用 Chrome 打开，或直接打字聊天。');
return;}
callOn=true;callBusy=true;syncPhoneBtn();
setCallState('speaking','正在说…');
addMsg('assistant',greet);history.push({role:'assistant',content:greet});
if(!SR)switchToRecordMode();
speakAll(greet,()=>{callBusy=false;if(callOn)callListen();});}
function hangup(){callOn=false;callBusy=false;syncPhoneBtn();
if(callTimer){clearTimeout(callTimer);callTimer=null;}
if(callRecog){try{callRecog.stop();}catch(e){}callRecog=null;}
stopRecStream();stopSpeaking();setAvatarState('idle');
$('aistatus').textContent='在线 · 可以语音聊天';}
function showTyping(){if(callOn)hangup();}
function showCall(){if(!callOn)startCall();}
async function send(){const text=$('input').value.trim();if(!text)return null;
$('input').value='';stopSpeaking();unlockAudio();return await sendText(text,true);}
async function sendText(text,autoSpeak){$('send').disabled=true;
addMsg('user',text);history.push({role:'user',content:text});
const bubble=addMsg('assistant','正在思考…');
let answer='',provider='';
try{const headers={'Content-Type':'application/json'};
const k=$('gwkey').value.trim();if(k)headers['Authorization']='Bearer '+k;
const r=await fetch('/v1/chat/completions',{method:'POST',headers,
body:JSON.stringify({model:$('model').value,messages:history,stream:true})});
provider=decodeURIComponent(r.headers.get('X-Gateway-Provider')||'');
if(!r.ok){const d=await r.json().catch(()=>({}));
throw new Error((d.error&&d.error.message)||('请求失败 HTTP '+r.status));}
const reader=r.body.getReader();const dec=new TextDecoder();let buf='';
while(true){const {done,value}=await reader.read();if(done)break;
buf+=dec.decode(value,{stream:true});
let i;while((i=buf.indexOf('\n'))>=0){const line=buf.slice(0,i).trim();buf=buf.slice(i+1);
if(!line.startsWith('data:'))continue;const data=line.slice(5).trim();
if(data==='[DONE]')continue;
try{const j=JSON.parse(data);
const delta=(j.choices&&j.choices[0]&&(j.choices[0].delta||j.choices[0].message))||{};
if(delta.content){answer+=delta.content;renderRich(bubble,answer);
$('msgs').scrollTop=$('msgs').scrollHeight;}}catch(e){}}}
if(!answer)renderRich(bubble,'（节点没有返回内容，换个问题再试）');
else{history.push({role:'assistant',content:answer});
if(provider){const m=document.createElement('div');m.className='meta';
m.textContent='当前节点：'+provider;bubble.parentNode.appendChild(m);}}
}catch(e){renderRich(bubble,'发送失败：'+e.message);answer='发送失败：'+e.message;}
if(autoSpeak&&answer&&!callOn)speakAll(answer,()=>{});
$('send').disabled=false;if(!callOn)$('input').focus();loadStatus();
return answer||'节点没有返回内容，换个问题再试';}
$('input').addEventListener('keydown',e=>{
if(e.key==='Enter'&&!e.shiftKey&&!e.isComposing){e.preventDefault();send();}});
loadStatus();maybeWelcome();
</script></body></html>"""

ADMIN_HTML = r"""<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>星枢 AI 中枢 · 管理后台</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20viewBox%3D%220%200%2064%2064%22%20role%3D%22img%22%20aria-label%3D%22Token%E7%BD%91%E5%85%B3logo%22%3E%3Cdefs%3E%3ClinearGradient%20id%3D%22gwg%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%221%22%20y2%3D%221%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%230071e3%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%2300c7be%22%2F%3E%3C%2FlinearGradient%3E%3C%2Fdefs%3E%3Crect%20width%3D%2264%22%20height%3D%2264%22%20rx%3D%2215%22%20fill%3D%22url%28%23gwg%29%22%2F%3E%3Ccircle%20cx%3D%2231%22%20cy%3D%2233%22%20r%3D%2213%22%20fill%3D%22none%22%20stroke%3D%22%23fff%22%20stroke-width%3D%225.5%22%2F%3E%3Ccircle%20cx%3D%2231%22%20cy%3D%2233%22%20r%3D%224.5%22%20fill%3D%22%23fff%22%2F%3E%3Ccircle%20cx%3D%2247%22%20cy%3D%2216%22%20r%3D%224%22%20fill%3D%22%23fff%22%2F%3E%3C%2Fsvg%3E">
<link rel="apple-touch-icon" href="data:image/svg+xml,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20viewBox%3D%220%200%2064%2064%22%20role%3D%22img%22%20aria-label%3D%22Token%E7%BD%91%E5%85%B3logo%22%3E%3Cdefs%3E%3ClinearGradient%20id%3D%22gwg%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%221%22%20y2%3D%221%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%230071e3%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%2300c7be%22%2F%3E%3C%2FlinearGradient%3E%3C%2Fdefs%3E%3Crect%20width%3D%2264%22%20height%3D%2264%22%20rx%3D%2215%22%20fill%3D%22url%28%23gwg%29%22%2F%3E%3Ccircle%20cx%3D%2231%22%20cy%3D%2233%22%20r%3D%2213%22%20fill%3D%22none%22%20stroke%3D%22%23fff%22%20stroke-width%3D%225.5%22%2F%3E%3Ccircle%20cx%3D%2231%22%20cy%3D%2233%22%20r%3D%224.5%22%20fill%3D%22%23fff%22%2F%3E%3Ccircle%20cx%3D%2247%22%20cy%3D%2216%22%20r%3D%224%22%20fill%3D%22%23fff%22%2F%3E%3C%2Fsvg%3E">
<style>
*{box-sizing:border-box}
body{margin:0;font-family:-apple-system,BlinkMacSystemFont,"SF Pro Display","SF Pro Text","PingFang SC","Helvetica Neue",sans-serif;background:radial-gradient(900px 520px at 12% -8%,rgba(0,113,227,.20),transparent 60%),radial-gradient(820px 500px at 92% 0%,rgba(0,199,190,.16),transparent 60%),radial-gradient(760px 620px at 55% 108%,rgba(120,90,255,.14),transparent 62%),linear-gradient(180deg,#eaf2fb 0%,#f5f5f7 42%,#eef1f6 100%);background-attachment:fixed;color:#1d1d1f;font-size:20px;line-height:1.55;-webkit-font-smoothing:antialiased;letter-spacing:.01em;position:relative;min-height:100vh}
body::before{content:"";position:fixed;inset:0;z-index:0;pointer-events:none;background-image:linear-gradient(rgba(0,80,180,.055) 1px,transparent 1px),linear-gradient(90deg,rgba(0,80,180,.055) 1px,transparent 1px);background-size:44px 44px;-webkit-mask-image:linear-gradient(180deg,rgba(0,0,0,.9),rgba(0,0,0,.25) 55%,transparent 92%);mask-image:linear-gradient(180deg,rgba(0,0,0,.9),rgba(0,0,0,.25) 55%,transparent 92%)}
body::after{content:"";position:fixed;left:50%;top:-260px;width:920px;height:420px;transform:translateX(-50%);z-index:0;pointer-events:none;border-radius:50%;background:conic-gradient(from 180deg,rgba(0,113,227,.28),rgba(0,199,190,.22),rgba(120,90,255,.24),rgba(0,113,227,.28));filter:blur(90px);opacity:.75;animation:xingshuGlow 14s ease-in-out infinite alternate}
@keyframes xingshuGlow{from{opacity:.55;transform:translateX(-54%) scale(1)}to{opacity:.85;transform:translateX(-46%) scale(1.08)}}
@media(prefers-reduced-motion:reduce){body::after{animation:none}}
main{position:relative;z-index:1}
a{color:#0066cc;text-decoration:none}a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:50;background:rgba(251,251,253,.82);backdrop-filter:saturate(180%) blur(20px);-webkit-backdrop-filter:saturate(180%) blur(20px);border-bottom:1px solid rgba(0,0,0,.08);padding:14px 24px;display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap}
h1{font-size:28px;margin:0;font-weight:700;letter-spacing:-.02em}
h2{letter-spacing:-.015em}main{max-width:1100px;margin:28px auto 48px;padding:0 16px}
.card{background:rgba(255,255,255,.92);border:1px solid rgba(255,255,255,.75);border-radius:18px;box-shadow:0 10px 36px rgba(20,50,110,.10);padding:26px;margin-bottom:22px;backdrop-filter:saturate(160%) blur(14px);-webkit-backdrop-filter:saturate(160%) blur(14px)}
button{background:#0071e3;color:#fff;border:0;border-radius:980px;padding:13px 24px;font-size:20px;font-weight:500;cursor:pointer;transition:background .15s,transform .1s}
button:hover{background:#0077ed}button:active{transform:scale(.98)}
button.ghost{background:#f5f5f7;color:#0066cc;border:0}
button.ghost:hover{background:#e8e8ed}
button.danger{background:#f5f5f7;color:#d70015;border:0}
input,textarea,select{width:100%;padding:14px 16px;border:1px solid #d2d2d7;border-radius:12px;font-size:20px;margin:6px 0 14px;background:#fbfbfd;color:#1d1d1f;font-family:inherit}
input:focus,textarea:focus,select:focus{outline:none;border-color:#0071e3;box-shadow:0 0 0 4px rgba(0,113,227,.18)}
label{font-weight:600}table{width:100%;border-collapse:collapse}
th{color:#6e6e73;font-size:17px;font-weight:600}
th,td{text-align:left;padding:12px 8px;border-bottom:1px solid #e8e8ed;vertical-align:top}
tr:last-child td{border-bottom:0}
.tag{display:inline-block;padding:3px 12px;border-radius:980px;font-size:14px;background:#e8f2fd;color:#0066cc}
.tag.ok{background:#e6f9ec;color:#248a3d}.tag.bad{background:#ffecec;color:#d70015}.tag.gray{background:#f5f5f7;color:#6e6e73}
small{color:#6e6e73}.row{display:flex;gap:12px;flex-wrap:wrap}.row>div{flex:1;min-width:200px}
#login{max-width:440px;margin:76px auto;background:rgba(255,255,255,.84);border:1px solid rgba(255,255,255,.85);box-shadow:0 24px 70px rgba(0,60,140,.20),0 2px 10px rgba(0,60,140,.08);backdrop-filter:saturate(180%) blur(24px);-webkit-backdrop-filter:saturate(180%) blur(24px)}.hidden{display:none}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:14px}
.mini{border:0;border-radius:14px;padding:16px;background:#f5f5f7}
.mini.srvDown{opacity:.55;filter:grayscale(1)}
.mini.srvDown .srvIcon{background:linear-gradient(135deg,#8e8e93,#c7c7cc)}
.mini.srvDown .consoleBtn,.mini.srvDown .btns a{background:#8e8e93}
.mini h3{margin:0 0 6px;font-size:17px}.mini p{margin:4px 0}
.srvIcon{width:52px;height:52px;border-radius:14px;background:linear-gradient(135deg,#0071e3,#00c7be);display:flex;align-items:center;justify-content:center;flex:none;cursor:pointer}.srvIcon svg{width:28px;height:28px;stroke:#fff;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}.srvHead{display:flex;gap:12px;align-items:center}.srvHead h3{margin:0}.consoleBtn{display:inline-block;background:#0071e3;color:#fff!important;padding:10px 18px;border-radius:999px;font-size:18px;font-weight:600;text-decoration:none}.btns{display:flex;gap:8px;flex-wrap:wrap;margin-top:10px}
.btns button,.btns a{font-size:14px;padding:7px 14px}
.btns a{background:#0071e3;color:#fff;border-radius:980px;text-decoration:none}
.sum{display:flex;gap:12px;flex-wrap:wrap;margin-bottom:14px}
.sum div{background:#f5f5f7;border-radius:14px;padding:14px 20px}
.sum b{font-size:26px;color:#1d1d1f;letter-spacing:-.02em}
.seg{display:flex;background:#e8e8ed;border-radius:980px;padding:4px;gap:4px;max-width:560px;margin:16px 0}
.seg button{flex:1;background:transparent;color:#1d1d1f;border-radius:980px;padding:10px 6px;font-size:19px;font-weight:600;line-height:1.25}
.seg button span{display:block;font-size:13px;font-weight:400;color:#6e6e73}
.seg button.on{background:#fff;box-shadow:0 2px 10px rgba(0,0,0,.14)}
.seg button.on span{color:#0066cc}
.chart{display:flex;align-items:flex-end;gap:8px;min-width:860px;height:320px;border-bottom:1px solid #d2d2d7;padding:0 8px}
.barcol{flex:1;min-width:44px;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;text-align:center}
.bartotal{font-size:14px;font-weight:700;word-break:break-all;color:#1d1d1f}
.barstack{width:34px;display:flex;flex-direction:column-reverse;border-radius:7px 7px 0 0;overflow:hidden;margin-top:6px;background:#e8e8ed}
.barlabel{font-size:15px;font-weight:600;margin-top:8px;white-space:nowrap}
.barcalls{font-size:13px;color:#6e6e73;white-space:nowrap}
.legend{display:flex;flex-wrap:wrap;gap:8px 18px;margin-top:16px;font-size:17px}
.legend i{display:inline-block;width:16px;height:16px;border-radius:5px;vertical-align:-2px;margin-right:6px}
.brand{display:flex;align-items:center;gap:14px;min-width:0}.gwlogo{width:48px;height:48px;flex:none;border-radius:12px;box-shadow:0 4px 14px rgba(0,113,227,.28)}.loginlogo{width:76px;height:76px;display:block;margin:4px auto 18px;border-radius:19px;box-shadow:0 8px 24px rgba(0,113,227,.30)}
html,body{overflow-x:hidden;overflow-y:auto;-webkit-overflow-scrolling:touch;touch-action:pan-y}
main{padding-bottom:120px}
div[style*="overflow-x:auto"]{touch-action:pan-x pan-y;-webkit-overflow-scrolling:touch}
.quicknav{display:flex;gap:8px;flex-wrap:wrap;margin:0 0 18px}.quicknav a{background:#0071e3;color:#fff;padding:12px 18px;border-radius:999px;font-size:18px;font-weight:600}
@media(max-width:640px){.card{padding:20px 16px;border-radius:16px}h1{font-size:24px}header{position:static;padding:12px 16px}body{background-attachment:scroll}.card{backdrop-filter:none;-webkit-backdrop-filter:none}}
</style></head><body>
<header><div class="brand"><svg class="gwlogo" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64" role="img" aria-label="星枢 AI 中枢 logo"><defs><linearGradient id="gwg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#0071e3"/><stop offset="1" stop-color="#00c7be"/></linearGradient></defs><rect width="64" height="64" rx="15" fill="url(#gwg)"/><circle cx="31" cy="33" r="13" fill="none" stroke="#fff" stroke-width="5.5"/><circle cx="31" cy="33" r="4.5" fill="#fff"/><circle cx="47" cy="16" r="4" fill="#fff"/></svg><div><h1>星枢 AI 中枢</h1><small style="display:block;margin-top:2px;font-size:14px;color:#6e6e73;letter-spacing:.14em">XINGSHU AI HUB · TOKEN 网关管理后台</small></div></div><span id="hint"><a href="/">网页聊天</a> · <small>统一入口 /v1/chat/completions · 模型 auto 自动选节点</small></span></header>
<main>
<div id="login" class="card hidden"><svg class="loginlogo" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64" role="img" aria-label="星枢 AI 中枢 logo"><defs><linearGradient id="gwg2" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#0071e3"/><stop offset="1" stop-color="#00c7be"/></linearGradient></defs><rect width="64" height="64" rx="15" fill="url(#gwg2)"/><circle cx="31" cy="33" r="13" fill="none" stroke="#fff" stroke-width="5.5"/><circle cx="31" cy="33" r="4.5" fill="#fff"/><circle cx="47" cy="16" r="4" fill="#fff"/></svg><div style="text-align:center;font-size:30px;font-weight:700;letter-spacing:.02em">星枢 AI 中枢</div><div style="text-align:center;font-size:14px;color:#6e6e73;letter-spacing:.22em;margin:4px 0 14px">XINGSHU AI HUB</div><h2 id="loginTitle" style="text-align:center;margin:0 0 18px;font-size:21px;font-weight:600">账号密码登录</h2>
<div id="setupWarn" class="hidden" style="background:#fff4e5;border:2px solid #e8590c;border-radius:14px;padding:16px;margin:0 0 18px;font-size:20px;line-height:1.6;color:#7a2e0e;font-weight:600"></div>
<label>账号</label><input id="user" autocomplete="username" placeholder="请输入管理员账号">
<label>密码</label><input id="pw" type="password" autocomplete="current-password" placeholder="请输入密码" onkeydown="if(event.key==='Enter')login()">
<button onclick="login()">登录进入后台</button><p id="loginErr" style="color:#e64340"></p></div>
<div id="panel" class="hidden"><div id="envWarn" class="card hidden" style="background:#fff4e5;border:2px solid #e8590c;color:#7a2e0e"><h2 style="margin:0 0 8px;font-size:26px">⚠️ 管理员密码还没持久化，下次重新部署会丢</h2><p style="margin:0;font-size:20px;line-height:1.7">现在密码只存在临时库里，Render 重新部署或重启后就会消失、后台被重置。请把<b>同一个密码</b>填进 Render 环境变量 <b>ADMIN_PASSWORD</b>（账号填 <b>ADMIN_USERNAME</b>），保存后重新部署；填好后这条警告会自动消失。</p></div><nav class="quicknav"><a href="#srvCard">服务器总控</a><a href="#tokenCard">Token入口</a><a href="#usageCard">用量图表</a></nav>
<div class="card" id="tokenCard"><h2 style="margin-top:0;font-size:28px">Token 入口 · 直接配节点</h2>
<p style="font-size:20px">第一步点平台，第二步粘贴 Key，第三步点保存。保存后自动启用并检测，Key 加密存服务器、不显示明文。</p>
<div class="btns" id="quickBtns"></div>
<label style="font-size:20px">当前平台</label><input id="q_name" readonly>
<label style="font-size:20px">粘贴 API Key</label><input id="q_key" type="password" placeholder="把 Key 粘贴到这里" autocomplete="off">
<button style="font-size:22px;padding:16px 28px" onclick="quickSave()">保存并检测</button>
<p id="q_msg" style="font-size:20px"></p>
<hr><h3 style="font-size:26px">接入说明（照着填就行）</h3>
<div style="font-size:20px;line-height:1.8">
<p><b>一、WorkBuddy 接入（推荐：走这个网关，一个入口用全部免费额度）</b></p>
<ol style="margin:0;padding-left:28px">
<li>打开 WorkBuddy，点「设置 → 模型 → 添加自定义模型」（或对话输入框旁模型列表最下面「配置自定义模型 → 添加模型」）。</li>
<li>供应商选：<b>自定义 / Custom</b>。</li>
<li>名称随便填，比如：<b>在溧水AI</b>。</li>
<li>接口地址 Base URL 填：<b id="connUrl"></b></li>
<li>模型名称填：<b>auto</b>（自动选最快可用的免费节点，电信 / 智谱 / Gemini / DeepSeek 谁可用用谁）。</li>
<li>API Key 填：本页下方「网关访问 Key」里你自己设的那个（没设过就先在下方设一个，再填到 WorkBuddy）。</li>
<li>保存后，在 WorkBuddy 对话的模型下拉里选「在溧水AI」，发一句「你好」试试，能回话就是接好了。</li>
</ol>
<p><button class="ghost" style="font-size:20px" onclick="copyTxt(document.getElementById('connUrl').textContent)">复制接口地址</button>
<button class="ghost" style="font-size:20px" onclick="copyTxt('auto')">复制模型名 auto</button></p>
<p><b>二、DeepSeek 接入（把 DeepSeek 加进这个网关）</b></p>
<ol style="margin:0;padding-left:28px">
<li>方式 A（官方）：到 DeepSeek 官网开放平台注册，创建 API Key（额度 / 充值以官网为准，别乱付款）。</li>
<li>回到本页最上面「Token 入口」，点「DeepSeek 官方」按钮。</li>
<li>把 Key 粘贴到「粘贴 API Key」框，点「保存并检测」，显示可用就是接好了。接口地址已自动填好：https://api.deepseek.com/v1，模型 deepseek-chat，不用手填。</li>
<li>方式 B（免费）：点「NVIDIA DeepSeek 免费」按钮，粘贴在 build.nvidia.com 申请的 nvapi- 开头 Key（免费试用、不绑卡，可能要手机验证），保存并检测。模型已自动填好，以 NVIDIA 目录为准。</li>
<li>接好以后，WorkBuddy 和在溧水 App 都不用改设置，模型填 auto 就会自动用到 DeepSeek。</li>
</ol>
<p><b>三、WorkBuddy 直连（不走网关，备用）</b></p>
<ol style="margin:0;padding-left:28px">
<li>添加自定义模型，供应商选「自定义 / Custom」。</li>
<li>直连 NVIDIA DeepSeek：接口地址 https://integrate.api.nvidia.com/v1，API Key 填你自己的 nvapi- Key，模型名填 deepseek-ai/deepseek-v4.1-flash（必须一字不差，报 404 就去 build.nvidia.com 目录确认当前模型名）。</li>
<li>直连智谱免费：接口地址 https://open.bigmodel.cn/api/paas/v4，API Key 填智谱 Key，模型名填 glm-4.7-flash。</li>
</ol>
<p><b>四、报错先查这三件</b>：接口地址有没有抄错、Key 前后有没有多空格、模型名有没有抄错。Key 只填在自己设备和本后台，不要发到聊天里、不要截图外传。</p>
</div></div>

<div class="card"><h2 style="margin-top:0;font-size:28px">各平台 Token 剩余量</h2>
<p style="font-size:20px">真实数据，不估算编造：电信是控制台核查值（标日期）；多数免费平台按每分钟/每天限速、没有总余额，写明口径；「网关已用」是本网关真实记录的 token 数（从启用记录起算）。去各平台控制台核查后，可在下方「免费节点→编辑」里手动填最新剩余量。</p>
<p><button style="font-size:20px" onclick="refreshBalances()">刷新真实余额（DeepSeek / OpenRouter）</button> <span id="balMsg" style="font-size:20px"></span></p>
<div style="overflow-x:auto"><table id="quotaTable" style="font-size:18px;min-width:900px">
<thead><tr><th>平台</th><th>状态</th><th>免费额度口径</th><th>剩余量</th><th>到期 / 重置</th><th>网关已用（真实记录）</th><th>数据来源</th><th>控制台</th></tr></thead>
<tbody id="quotaRows"></tbody></table></div>
<p id="quotaTotal" style="font-size:20px;font-weight:600"></p></div>

<div class="card" id="srvCard"><h2 style="margin-top:0;font-size:28px">服务器总控</h2>
<small style="font-size:18px">全部免费服务器都在这一页调取：点「检测/唤醒」看真活没活、点「打开控制台」直达各平台控制权（Google 登录托管）、复制 SSH 连接。重启/重新部署在各平台控制台里操作，本页不假装能远程重启。Key 不显示明文，SSH 只显示主机端口。不可用（已废弃/未注册/未确认注册/待配置/检测失败）的服务器自动变灰并排到最底部；检测/唤醒成功后自动恢复彩色、回到原位。正式可用只算「运行中」的台数。</small>
<div class="sum" id="summary" style="margin-top:14px"></div>
<p><button style="font-size:20px" onclick="checkAllServers()">全部检测 / 唤醒</button>
<button class="ghost" style="font-size:20px" onclick="editServer(-1)">新增服务器</button>
<span id="srvMsg" style="font-size:18px"></span></p>
<div class="grid" id="servers"></div>
<div style="margin-top:16px"><h3>命令台</h3>
<small style="font-size:16px">本机（星枢网关）预置安全命令，点一下就执行看结果；不开放任意命令，防止密钥被带走。远程服务器在下面选好、写命令，生成 SSH 命令复制到终端执行，或点卡片进控制台。</small>
<p><button class="ghost" onclick="runCmd('health')">网关状态</button>
<button class="ghost" onclick="runCmd('disk')">磁盘</button>
<button class="ghost" onclick="runCmd('memory')">内存</button>
<button class="ghost" onclick="runCmd('load')">负载/时间</button>
<button class="ghost" onclick="runCmd('processes')">进程</button>
<button class="ghost" onclick="runCmd('net')">全服务器连通</button></p>
<pre id="cmdOut" style="background:#111;color:#d6ffd6;padding:14px;border-radius:12px;white-space:pre-wrap;word-break:break-all;font-size:15px;min-height:60px">点上面按钮执行命令，结果显示在这里</pre>
<p><select id="cmdServer" style="font-size:18px;max-width:100%"></select>
<input id="cmdText" placeholder="远程命令，如 systemctl status render-keepalive" style="font-size:18px">
<button onclick="genSshCmd()">生成SSH命令</button></p>
<pre id="sshOut" style="background:#f5f5f7;padding:12px;border-radius:12px;white-space:pre-wrap;word-break:break-all;font-size:15px"></pre></div>
<div id="srvEditor" style="display:none;margin-top:16px"><h3 id="srvEdTitle">编辑服务器</h3>
<label>名称<input id="sv_name"></label><label>类型<input id="sv_kind"></label>
<label>配置<input id="sv_spec"></label><label>额度/规则口径<input id="sv_quota"></label>
<label>状态<input id="sv_status"></label><label>流量<input id="sv_traffic"></label><label>到期/重置<input id="sv_expires"></label><label>控制台链接<input id="sv_console"></label>
<label>健康检测地址（检测/唤醒用）<input id="sv_health"></label>
<label>SSH连接（不写密码/密钥）<input id="sv_ssh"></label>
<label>用量<input id="sv_usage"></label><label>推荐用途<input id="sv_use"></label><label>规则<input id="sv_rules"></label>
<label>备注<textarea id="sv_note" rows="2"></textarea></label>
<p><button onclick="saveServer()">保存</button> <button class="ghost" onclick="document.getElementById('srvEditor').style.display='none'">取消</button></p></div>
<h3 style="margin-top:22px">Token 节点</h3><div class="grid" id="tokens"></div>
<details style="margin-top:18px"><summary>编辑服务器清单（JSON）</summary>
<textarea id="serversJson" rows="8"></textarea>
<button onclick="saveServers()">保存服务器清单</button></details></div>
<div class="card"><h2 style="margin-top:0;font-size:28px">优先级表格（调用顺序）</h2>
<small style="font-size:18px">数字越小越先调用；失败自动切下一行。停用或没填 Key 的排在后面，不参与调用。短闲聊会优先走快模型，长问题/找工作按本表顺序。</small>
<div style="overflow-x:auto;margin-top:12px"><table style="min-width:760px;font-size:20px"><thead><tr><th>顺序</th><th>平台 / 节点</th><th>优先级</th><th>状态</th><th>Key</th><th>模型</th></tr></thead>
<tbody id="priorityRows"></tbody></table></div></div>
<div class="card"><h2 style="margin-top:0;font-size:28px">用量图表 · 各平台</h2>
<p style="font-size:20px">每根柱子按平台分颜色叠起来，柱子越高用得越多。按北京时间、网关真实记录统计，没有用量的时段柱子为 0，不估算。</p>
<div class="seg" role="tablist">
<button id="segHourly" onclick="setUsageRange('hourly')">每小时<span>近24小时</span></button>
<button id="segDaily" onclick="setUsageRange('daily')">每天<span>近14天</span></button>
<button id="segMonthly" onclick="setUsageRange('monthly')">每月<span>近12个月</span></button></div>
<p id="dailySummary" style="font-size:22px;font-weight:700"></p>
<div style="overflow-x:auto;padding:8px 2px"><div id="dailyChart" class="chart"></div></div>
<div id="usageLegend" class="legend"></div>
<p style="font-size:18px;color:#6e6e73">柱顶数字＝该时段 Token 合计，柱下数字＝调用次数；点住/悬停柱子看每个平台明细。</p></div>
<div class="card"><div class="row" style="align-items:center"><div><h2 style="margin:0">免费节点</h2>
<small>填入你自己的 Key 后启用，网关按优先级自动路由、失败自动切换。Key 加密存储，不显示明文。</small></div>
<div style="flex:0"><button style="font-size:20px;padding:12px 22px" onclick="selfTest()">真实对话自测（发「你好」）</button>
<button onclick="checkAll()">一键检测全部（可用自动启用）</button>
<button class="ghost" onclick="editProvider()">新增节点</button></div></div>
<table><thead><tr><th>节点</th><th>状态</th><th>优先级</th><th>Key</th><th>模型</th><th>操作</th></tr></thead>
<tbody id="rows"></tbody></table><div id="selfTestOut" style="white-space:pre-wrap;font-size:16px;line-height:1.7"></div></div>
<div class="card" id="editor" style="display:none"><h2 id="edTitle">编辑节点</h2>
<input type="hidden" id="f_id">
<div class="row"><div><label>名称</label><input id="f_name"></div>
<div><label>优先级（小优先）</label><input id="f_priority" type="number"></div></div>
<label>接口地址 Base URL</label><input id="f_base">
<label>API Key（留空不改）</label><input id="f_key" type="password" placeholder="填你自己的 Key">
<label><input type="checkbox" id="f_enabled" style="width:auto"> 启用</label>
<label><input type="checkbox" id="f_clear" style="width:auto"> 清除已存 Key</label>
<label>模型列表（逗号分隔，检测成功自动填充）</label><textarea id="f_models" rows="3"></textarea>
<label>模型映射 JSON（别名→上游模型，如 {"auto":"llama-3.3-70b-versatile"}）</label>
<textarea id="f_map" rows="2"></textarea>
<label>剩余量（去平台控制台核查后手动填，留空显示默认口径）</label><input id="f_quota" placeholder="如：约9.8亿 / 剩 12345 次">
<label>备注</label><input id="f_note">
<button onclick="saveProvider()">保存</button>
<button class="ghost" onclick="document.getElementById('editor').style.display='none'">取消</button></div>
<div class="card"><h2>后台登录账号</h2><small>当前账号：<b id="curUser"></b>。改账号或密码后，其他设备要重新登录；密码留空只改账号。</small>
<label>新账号</label><input id="newUser" autocomplete="username">
<label>新密码（留空不改）</label><input id="newPw" type="password" autocomplete="new-password">
<button onclick="saveAccount()">保存账号密码</button><p id="acctMsg"></p></div>
<div class="card"><h2>网关访问 Key</h2><small>给调用方用的统一 Key，留空则不校验（公网部署务必设置）。</small>
<input id="gwkey" type="password" placeholder="设置后调用需带 Authorization: Bearer 此Key">
<button onclick="saveGw()">保存网关 Key</button></div>
<div class="card"><h2>在溧水 App 接入</h2>
<small>App 常用工具入口调用网关时带 App 访问 Key 和 X-User-Id 头；每用户每日限流，超限返回中文提示。品牌名用环境变量 BRAND_NAME 配置（当前见统计区）。</small>
<label>App 访问 Key（留空不改，填 clear 清除）</label><input id="appkey" type="password" placeholder="给在溧水 App 用的访问 Key">
<label>每用户每日免费次数（0=不限）</label><input id="dlimit" type="number">
<label>敏感词（逗号分隔，命中拦截）</label><textarea id="swords" rows="2"></textarea>
<button onclick="saveApp()">保存 App 接入设置</button>
<h2>今日用户用量</h2><div id="ustats"></div></div>
<div class="card"><h2>近 24 小时统计</h2><div id="stats"></div>
<h2>最近调用</h2><div id="recent"></div></div>
</div></main>
<script>
let providers=[];
async function api(path,body){const r=await fetch(path,{method:body?'POST':'GET',
headers:{'Content-Type':'application/json'},body:body?JSON.stringify(body):undefined});
return {status:r.status,data:await r.json().catch(()=>({}))};}
async function load(){const {status,data}=await api('/api/admin/state');
if(status===401){document.getElementById('login').classList.remove('hidden');
document.getElementById('loginTitle').textContent=data.need_setup?'首次设置账号密码':'账号密码登录';
window.needSetup=data.need_setup;
const sw=document.getElementById('setupWarn');
if(data.need_setup&&data.setup_locked_to_env_user){sw.textContent='⚠️ 管理员密码已丢失（只存在临时库，重新部署后没了）。请用你保存的管理员账号和原密码重新设置；账号必须和已配置的管理员账号一致，填错会被拒绝，别人填不对就接管不了。';sw.classList.remove('hidden');}
else if(data.need_setup){sw.textContent='⚠️ 警告：还没有配置管理员账号密码，现在任何人打开这个页面都能首次设置、接管后台！请立刻设置账号密码，并把同样的账号密码填进 Render 环境变量 ADMIN_USERNAME 和 ADMIN_PASSWORD，不然重新部署后还会丢、还会被人抢先设置。';sw.classList.remove('hidden');}
else sw.classList.add('hidden');
return;}
document.getElementById('login').classList.add('hidden');
document.getElementById('panel').classList.remove('hidden');
document.getElementById('envWarn').classList.toggle('hidden',data.admin_env_persisted!==false);
providers=data.providers;document.getElementById('curUser').textContent=data.admin_user||'';document.getElementById('newUser').value=data.admin_user||'';render(data);}
async function login(){const username=document.getElementById('user').value.trim();
const pw=document.getElementById('pw').value;
if(!username||!pw){document.getElementById('loginErr').textContent='请把账号和密码都填上';return;}
const {data}=await api(window.needSetup?'/api/admin/setup':'/api/admin/login',{username:username,password:pw});
if(data.ok)load();else document.getElementById('loginErr').textContent=data.error||'登录失败';}
async function saveAccount(){const username=document.getElementById('newUser').value.trim();
const password=document.getElementById('newPw').value;
const {data}=await api('/api/admin/account',{username:username,password:password});
document.getElementById('acctMsg').textContent=data.ok?'已保存，下次用新账号密码登录':'保存失败：'+(data.error||'');
if(data.ok){document.getElementById('newPw').value='';load();}}
function tag(h){if(!h)return '<span class="tag gray">未检测</span>';
if(h.startsWith('可用'))return '<span class="tag ok">'+h+'</span>';
if(h.startsWith('未配置'))return '<span class="tag gray">'+h+'</span>';
return '<span class="tag bad">'+h+'</span>';}
function esc(x){return String(x??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));}
function copyTxt(t){navigator.clipboard&&navigator.clipboard.writeText(t);alert('已复制连接信息');}
let serverList=[],serverProbe={};
function probeTag(i){const r=serverProbe[i];if(!r)return '<span class="tag gray">未检测</span>';
if(r.checking)return '<span class="tag">检测中…</span>';
if(r.ok)return '<span class="tag ok">● 正常 '+r.code+' · '+r.ms+'ms</span>';
return '<span class="tag bad">● 异常 '+(r.code||r.error||'')+(r.ms?' · '+r.ms+'ms':'')+'</span>';}
let srvExpanded={};
function srvIconSvg(kind){const k=String(kind||'');
const paths=k.includes('数据库')?'<ellipse cx="12" cy="5" rx="7" ry="3"/><path d="M5 5v14c0 1.7 3.1 3 7 3s7-1.3 7-3V5"/><path d="M5 12c0 1.7 3.1 3 7 3s7-1.3 7-3"/>'
:k.includes('存储')||k.includes('边缘')?'<path d="M7 18a4.5 4.5 0 1 1 .6-8.96A6 6 0 0 1 19 11a4 4 0 0 1-1 7.87"/>'
:k.includes('代码')||k.includes('构建')?'<path d="m8 8-4 4 4 4M16 8l4 4-4 4"/>'
:k.includes('候选')?'<circle cx="11" cy="11" r="7"/><path d="m21 21-4.3-4.3"/>'
:'<rect x="3" y="4" width="18" height="7" rx="2"/><rect x="3" y="13" width="18" height="7" rx="2"/><path d="M7 7.5h.01M7 16.5h.01"/>';
return '<svg viewBox="0 0 24 24">'+paths+'</svg>';}
function toggleSrv(i){srvExpanded[i]=!srvExpanded[i];renderServers();}
// 不可用=灰色置底：已废弃/未注册/未确认注册/注册中/待配置/停用等硬状态恒置底（没真拿到/没配好不冒充可用）；
// 有健康地址且检测失败的临时不可用也灰色置底，之后检测/唤醒成功（probe ok）自动恢复彩色并回到原位
// （排序只影响显示，原始下标不变，编辑/检测仍对准本台）。正式可用只算状态含「运行中」且不灰的。
function srvDown(x,i){const st=String(x.status||'');
if(/废弃|未注册|未确认|注册中|注册部署|候选|待配置|未配置|停用|已停|失效/.test(st))return true;
const r=serverProbe[i];
if(x.health&&r&&!r.checking&&r.ok===false)return true;
return false;}
function renderServers(){const order=serverList.map((x,i)=>i).sort((a,b)=>(srvDown(serverList[a],a)-srvDown(serverList[b],b))||(a-b));
document.getElementById('servers').innerHTML=order.map(i=>{const x=serverList[i];const open=!!srvExpanded[i];const down=srvDown(x,i);
return '<div class="mini'+(down?' srvDown':'')+'"><div class="srvHead"><div class="srvIcon" title="点开看规则" onclick="toggleSrv('+i+')">'+srvIconSvg(x.kind)+'</div><div><h3>'+esc(x.name)+'</h3><span class="tag">'+esc(x.kind||'服务器')+'</span> <span class="tag '+(down?'gray':'ok')+'">'+esc(x.status||'')+'</span> '+probeTag(i)+'</div></div>'
+'<div class="btns">'+(x.console?'<a class="consoleBtn" href="'+esc(x.console)+'" target="_blank" rel="noopener">打开服务端控制台</a>':'')
+(x.health?'<button onclick="checkServer('+i+')">检测/唤醒</button>':'')
+'<button class="ghost" onclick="toggleSrv('+i+')">'+(open?'收起规则':'展开规则')+'</button>'
+(x.ssh?'<button class="ghost" onclick="copyTxt(this.dataset.t)" data-t="'+esc(x.ssh)+'">复制SSH</button>':'')
+'<button class="ghost" onclick="editServer('+i+')">编辑</button><button class="ghost" onclick="delServer('+i+')">删除</button></div>'
+(open?'<div style="margin-top:10px">'+(x.spec?'<p><small>配置：'+esc(x.spec)+'</small></p>':'')+'<p><small>额度：'+esc(x.quota||'')+'</small></p>'+(x.traffic?'<p><small>流量：'+esc(x.traffic)+'</small></p>':'')+(x.expires?'<p><small>到期：'+esc(x.expires)+'</small></p>':'')
+(x.ssh?'<p><small>连接：'+esc(x.ssh)+'</small></p>':'')
+'<p><small>用量：'+esc(x.usage||'以控制台为准')+'</small></p>'+(x.use?'<p><small style="color:#1a7f37">推荐用途：'+esc(x.use)+'</small></p>':'')
+(x.rules?'<p><small style="color:#b7791f">规则：'+esc(x.rules)+'</small></p>':'')
+'<p><small>'+esc(x.note||'')+'</small></p></div>':'')
+'</div>';}).join('');
document.getElementById('serversJson').value=JSON.stringify(serverList,null,2);const cs=document.getElementById('cmdServer');if(cs)cs.innerHTML=serverList.map((x,i)=>'<option value="'+i+'">'+esc(x.name)+'</option>').join('');}
async function runCmd(c){const o=document.getElementById('cmdOut');o.textContent='执行中…';
const {data}=await api('/api/admin/servers/command',{cmd:c});o.textContent=(data&&data.output)||'执行失败';}
function genSshCmd(){const i=+document.getElementById('cmdServer').value;const x=serverList[i]||{};
const cmd=document.getElementById('cmdText').value.trim();const o=document.getElementById('sshOut');
if(!cmd){o.textContent='先写要执行的命令';return;}
if(!x.ssh||x.ssh.indexOf('ssh ')!==0){o.textContent='这台没有直连SSH（'+(x.name||'')+'），点卡片「打开控制台」在平台控制台里执行：'+cmd;return;}
const base=x.ssh.split('（')[0].trim();
o.textContent=base+" '"+cmd.replace(/'/g,"'\\''")+"'";
navigator.clipboard&&navigator.clipboard.writeText(o.textContent);o.textContent+='\n（已复制，粘贴到终端执行）';}
async function checkServer(i){serverProbe[i]={checking:true};renderServers();
const {data}=await api('/api/admin/servers/check',{index:i});
serverProbe[i]=(data&&data.result)||{ok:false,error:'检测失败'};renderServers();}
async function checkAllServers(){const m=document.getElementById('srvMsg');m.textContent='正在逐台检测/唤醒…';
serverList.forEach((x,i)=>{if(x.health)serverProbe[i]={checking:true};});renderServers();
const {data}=await api('/api/admin/servers/check',{});
(data.results||[]).forEach((r,i)=>serverProbe[i]=r);renderServers();
const ok=(data.results||[]).filter(r=>r.ok).length;m.textContent='检测完：'+ok+' 台正常（无健康地址的未检测）';}
let srvEditIdx=-1;
function editServer(i){srvEditIdx=i;const x=i>=0?serverList[i]:{};
document.getElementById('srvEdTitle').textContent=i>=0?'编辑服务器':'新增服务器';
['name','kind','spec','quota','status','traffic','expires','usage','console','health','ssh','use','rules','note'].forEach(k=>document.getElementById('sv_'+k).value=x[k]||'');
document.getElementById('srvEditor').style.display='block';
document.getElementById('srvEditor').scrollIntoView({behavior:'smooth'});}
async function persistServers(){const {data}=await api('/api/admin/servers',{servers:serverList});
if(!data.ok)alert('保存失败');renderServers();}
async function saveServer(){const x={};['name','kind','spec','quota','status','traffic','expires','usage','console','health','ssh','use','rules','note'].forEach(k=>x[k]=document.getElementById('sv_'+k).value.trim());
if(!x.name){alert('先填名称');return;}
if(srvEditIdx>=0)serverList[srvEditIdx]=x;else serverList.push(x);
document.getElementById('srvEditor').style.display='none';await persistServers();alert('已保存');}
async function delServer(i){if(!confirm('删除「'+serverList[i].name+'」？'))return;serverList.splice(i,1);serverProbe={};await persistServers();}
function renderOverview(data){serverList=data.servers||[];const sv=serverList;
const ready=providers.filter(p=>p.enabled&&(p.has_key||String(p.base_url).startsWith('http://127.0.0.1'))).length;
const srvReady=sv.filter((x,i)=>String(x.status||'').includes('运行中')&&!srvDown(x,i)).length;
document.getElementById('summary').innerHTML='<div>服务器共<br><b>'+sv.length+'</b> 台</div><div>正式可用（运行中）<br><b>'+srvReady+'</b> 台</div><div>不可用/未确认（灰色置底）<br><b>'+(sv.length-srvReady)+'</b> 台</div><div>Token节点<br><b>'+providers.length+'</b> 个</div><div>可用节点<br><b>'+ready+'</b> 个</div><div>已填Key<br><b>'+providers.filter(p=>p.has_key).length+'</b> 个</div>';
renderServers();
document.getElementById('tokens').innerHTML=providers.map(p=>'<div class="mini"><h3>'+esc(p.name)+'</h3>'+tag(p.health)+' '+(p.has_key?'<span class="tag ok">Key已填</span>':'<span class="tag gray">Key未填</span>')+' <span class="tag '+(p.enabled?'ok':'gray')+'">'+(p.enabled?'已启用':'已停用')+'</span>'+(p.cooldown_left?' <span class="tag bad">冷却中 '+Math.ceil(p.cooldown_left/60)+'分钟</span>':'')+'<p><small>额度：'+esc(p.note||'以控制台为准')+'</small></p><p><small>接口：'+esc(p.base_url)+'</small></p><p><small>模型：'+esc((p.models||'').split(',').filter(Boolean).slice(0,3).join('、')||'检测后填充')+'</small></p><div class="btns">'+(p.console?'<a href="'+esc(p.console)+'" target="_blank" rel="noopener">打开控制台</a>':'')+'<button class="ghost" onclick="editProvider('+p.id+')">配置连接/填Key</button><button class="ghost" onclick="checkOne('+p.id+')">检测</button><button class="ghost" onclick="copyTxt(this.dataset.t)" data-t="'+esc(p.base_url)+'">复制接口</button></div></div>').join('');
}
async function saveServers(){let v;try{v=JSON.parse(document.getElementById('serversJson').value);}catch(e){alert('JSON 不对');return;}
const {data}=await api('/api/admin/servers',{servers:v});alert(data.ok?'已保存':'保存失败');load();}
function renderPriority(){const sorted=[...providers].sort((a,b)=>((b.enabled&&b.has_key)-(a.enabled&&a.has_key))||a.priority-b.priority);
let rank=0;document.getElementById('priorityRows').innerHTML=sorted.map(p=>{const active=p.enabled&&p.has_key;if(active)rank++;
return '<tr'+(active?'':' style="opacity:.55"')+'><td><b>'+(active?('第 '+rank+' 个'):'不参与')+'</b></td><td><b>'+esc(p.name)+'</b>'+(p.note?'<br><small>'+esc(p.note)+'</small>':'')+'</td><td><b style="font-size:24px">'+p.priority+'</b></td><td>'+tag(p.health)+'<br><small>'+(p.enabled?'已启用':'已停用')+'</small></td><td>'+(p.has_key?'<span class="tag ok">已填</span>':'<span class="tag gray">未填</span>')+'</td><td><small>'+esc((p.models||'').split(',').filter(Boolean).slice(0,3).join('、')||'检测后填充')+'</small></td></tr>';}).join('')||'<tr><td colspan="6">暂无节点</td></tr>';}
let liveBalances={};
function fmtNum(n){return Number(n||0).toLocaleString('zh-CN');}
function renderQuota(data){const usage={};(data.token_usage||[]).forEach(u=>usage[u.provider]=u);
document.getElementById('quotaRows').innerHTML=providers.map(p=>{const q=p.quota||{};
const u=usage[p.name];
const manual=(p.quota_remaining||'').trim();
const remain=liveBalances[p.id]||manual||q.remaining||'以平台控制台为准';
const src=liveBalances[p.id]?'接口刚实查':(manual?('手动核查 '+(p.quota_checked_at?new Date(p.quota_checked_at*1000).toLocaleDateString():'') ):(q.source||'平台控制台'));
return '<tr><td><b>'+esc(p.name)+'</b></td><td>'+tag(p.health)+'<br><small>'+(p.has_key?'Key已填':'Key未填')+' · '+(p.enabled?'已启用':'已停用')+'</small></td>'+
'<td>'+esc(q.quota||p.note||'以控制台为准')+'</td><td><b>'+esc(remain)+'</b></td><td>'+esc(q.expires||'—')+'</td>'+
'<td>'+(u?fmtNum(u.tokens)+' token<br><small>'+fmtNum(u.calls)+' 次成功调用</small>':'暂无记录')+'</td>'+
'<td><small>'+esc(src)+'</small></td>'+
'<td>'+(p.console?'<a href="'+esc(p.console)+'" target="_blank" rel="noopener">打开</a>':'—')+'</td></tr>';}).join('');
document.getElementById('quotaTotal').textContent='已知可计剩余合计：约10.48亿 token（仅电信，2026-12-21核查）；其余平台按速率免费、无总余额，不计入合计。';}
async function refreshBalances(){const m=document.getElementById('balMsg');m.textContent='正在查询…';
const {data}=await api('/api/admin/balances',{});
if(data.ok){liveBalances=data.balances||{};
m.textContent=Object.keys(liveBalances).length?('已更新 '+new Date(data.checked_at*1000).toLocaleTimeString()):'没有可查余额的已填Key节点（DeepSeek/OpenRouter）';
load();}else m.textContent='查询失败';}
let usageRange='daily',usageData=null;
const PALETTE=['#0071e3','#34c759','#ff9500','#af52de','#ff3b30','#5ac8fa','#ffcc00','#ff6482','#64d2ff','#30d158','#bf5af2','#ffd60a'];
function setUsageRange(r){usageRange=r;if(usageData)drawUsage();}
function drawUsage(){const s=(usageData.usage_series||{})[usageRange]||{labels:[],rows:[]};
['hourly','daily','monthly'].forEach(r=>{const b=document.getElementById('seg'+r[0].toUpperCase()+r.slice(1));if(b)b.className=(r===usageRange?'on':'');});
const provs=[];s.rows.forEach(r=>{if(!provs.includes(r.provider))provs.push(r.provider);});
const color={};provs.forEach((p,i)=>color[p]=PALETTE[i%PALETTE.length]);
const byBucket={};let grand=0,grandCalls=0;const provTotal={};
s.rows.forEach(r=>{(byBucket[r.bucket]=byBucket[r.bucket]||[]).push(r);grand+=Number(r.tokens||0);grandCalls+=Number(r.calls||0);provTotal[r.provider]=(provTotal[r.provider]||0)+Number(r.tokens||0);});
const totals=s.labels.map(l=>(byBucket[l]||[]).reduce((a,r)=>a+Number(r.tokens||0),0));
const max=Math.max(1,...totals);
const rangeName={hourly:'近24小时',daily:'近14天',monthly:'近12个月'}[usageRange];
document.getElementById('dailySummary').textContent=rangeName+'共用 '+fmtNum(grand)+' Token · '+fmtNum(grandCalls)+' 次调用'+(provs.length?' · '+provs.length+' 个平台':'');
document.getElementById('dailyChart').innerHTML=s.labels.map((l,i)=>{const rows=(byBucket[l]||[]).slice().sort((a,b)=>Number(b.tokens)-Number(a.tokens));
const total=totals[i];const calls=rows.reduce((a,r)=>a+Number(r.calls||0),0);
const h=total?Math.max(10,Math.round(total/max*200)):3;
const label=usageRange==='hourly'?l.slice(11,16):(usageRange==='daily'?l.slice(5).replace('-','月')+'日':l.slice(0,4)+'年'+Number(l.slice(5))+'月');
const tip=l+'：'+fmtNum(total)+' Token，'+fmtNum(calls)+' 次'+rows.map(r=>'\n'+r.provider+'：'+fmtNum(r.tokens)+' Token，'+fmtNum(r.calls)+' 次').join('');
const segs=rows.filter(r=>Number(r.tokens)>0).map(r=>'<div style="height:'+Math.max(3,Math.round(Number(r.tokens)/total*h))+'px;background:'+color[r.provider]+'"></div>').join('');
return '<div class="barcol" title="'+esc(tip)+'"><div class="bartotal">'+fmtNum(total)+'</div>'
+'<div class="barstack" style="height:'+h+'px">'+segs+'</div>'
+'<div class="barlabel">'+label+'</div><div class="barcalls">'+fmtNum(calls)+' 次</div></div>';}).join('')||'<p style="font-size:20px">暂无用量记录</p>';
document.getElementById('usageLegend').innerHTML=provs.length?provs.slice().sort((a,b)=>provTotal[b]-provTotal[a]).map(p=>'<span><i style="background:'+color[p]+'"></i>'+esc(p)+' <b>'+fmtNum(provTotal[p])+'</b> Token</span>').join(''):'<span style="color:#6e6e73">这个时段还没有平台用量</span>';}
function renderDailyUsage(data){usageData=data;drawUsage();}
function render(data){renderOverview(data);renderQuota(data);renderPriority();renderDailyUsage(data);document.getElementById('rows').innerHTML=providers.map(p=>
'<tr><td><b>'+p.name+'</b><br><small>'+p.base_url+'</small><br><small>'+(p.note||'')+'</small></td>'+
'<td>'+tag(p.health)+(p.latency_ms!=null?'<br><small>'+p.latency_ms+' ms</small>':'')+
'<br><small>'+(p.enabled?'已启用':'已停用')+'</small></td><td>'+p.priority+'</td>'+
'<td>'+(p.has_key?'<span class="tag ok">已填</span>':'<span class="tag gray">未填</span>')+'</td>'+
'<td><small>'+((p.models||'').split(',').filter(Boolean).slice(0,4).join('<br>')||'检测后自动填充')+'</small></td>'+
'<td><button class="ghost" onclick="checkOne('+p.id+')">检测</button> '+
'<button class="ghost" onclick="editProvider('+p.id+')">编辑</button> '+
'<button class="danger" onclick="delProvider('+p.id+')">删除</button></td></tr>').join('');
document.getElementById('dlimit').value=data.daily_limit;
document.getElementById('swords').value=data.sensitive_words||'';
document.getElementById('ustats').innerHTML=(data.user_stats&&data.user_stats.length)?
data.user_stats.map(u=>'<p>'+u.user_key+'：今日 '+u.cnt+' 次</p>').join(''):'<small>今日暂无用量（品牌：'+data.brand+'）</small>';
document.getElementById('stats').innerHTML=data.stats.length?data.stats.map(s=>
'<p>'+s.provider+'：'+s.total+' 次，成功 '+(s.ok||0)+'，平均 '+(s.avg_ms||'-')+' ms</p>').join(''):'<small>暂无调用</small>';
document.getElementById('recent').innerHTML=data.recent.length?data.recent.map(r=>
'<p><small>'+new Date(r.ts*1000).toLocaleString()+'</small> '+r.provider+' / '+r.model+' '+
(r.ok?'<span class="tag ok">成功</span>':'<span class="tag bad">失败 '+r.status+'</span>')+
' <small>'+r.latency_ms+' ms '+(r.error||'')+'</small></p>').join(''):'<small>暂无</small>';}
function editProvider(id){const p=providers.find(x=>x.id===id)||{enabled:1,priority:100,model_map:'{}'};
document.getElementById('editor').style.display='block';
document.getElementById('edTitle').textContent=id?'编辑节点':'新增节点';
f_id.value=p.id||'';f_name.value=p.name||'';f_base.value=p.base_url||'';
f_priority.value=p.priority;f_key.value='';f_enabled.checked=!!p.enabled;f_clear.checked=false;
f_models.value=p.models||'';f_map.value=p.model_map||'{}';f_note.value=p.note||'';f_quota.value=p.quota_remaining||'';
document.getElementById('editor').scrollIntoView({behavior:'smooth'});}
async function saveProvider(){let map={};try{map=JSON.parse(f_map.value||'{}');}
catch(e){alert('模型映射不是合法 JSON');return;}
const {data}=await api('/api/admin/provider/save',{id:f_id.value?+f_id.value:null,
name:f_name.value,base_url:f_base.value,priority:+f_priority.value,api_key:f_key.value,
clear_key:f_clear.checked,enabled:f_enabled.checked,models:f_models.value,model_map:map,note:f_note.value,quota_remaining:f_quota.value});
if(data.ok){document.getElementById('editor').style.display='none';load();}else alert(data.error||'保存失败');}
async function delProvider(id){if(!confirm('确定删除这个节点？'))return;
await api('/api/admin/provider/delete',{id});load();}
async function checkOne(id){await api('/api/admin/provider/check',{id});load();}
async function checkAll(){await api('/api/admin/check-all',{});load();}
async function selfTest(){const o=document.getElementById('selfTestOut');
o.textContent='正在逐家发「你好」真实对话自测…';
const {data}=await api('/api/admin/selftest',{});
if(!data.ok){o.textContent='自测失败：'+(data.error||'');return;}
let t=data.results.map(r=>(r.ok?'✅ ':'❌ ')+r.provider+'（'+r.model+'）'+r.ms+'ms '+
(r.ok?'回复：'+r.reply:'失败：'+r.error)).join('\n');
if(data.recent_failures&&data.recent_failures.length){
t+='\n\n最近失败记录：\n'+data.recent_failures.map(f=>
new Date(f.ts*1000).toLocaleString()+' '+f.provider+' '+f.latency_ms+'ms '+(f.error||'')).join('\n');}
o.textContent=t;}
async function saveApp(){const body={daily_limit:+document.getElementById('dlimit').value,
sensitive_words:document.getElementById('swords').value};
const ak=document.getElementById('appkey').value;
if(ak)body.app_key=(ak==='clear'?'':ak);
await api('/api/admin/app-settings',body);alert('已保存');load();}
async function saveGw(){await api('/api/admin/gateway-key',{key:document.getElementById('gwkey').value});
alert('已保存');}
const QUICK=[
{name:'电信天翼 Xing',base:'https://api-maas.teleai.com.cn/v1',models:'Xing4.1-Preview',priority:10,note:'10亿额度2027-01-13到期优先烧'},
{name:'智谱 GLM 免费',base:'https://open.bigmodel.cn/api/paas/v4',models:'glm-4.7-flash',priority:30,note:'Flash免费'},
{name:'Google Gemini 免费',base:'https://generativelanguage.googleapis.com/v1beta/openai',models:'',priority:20,note:'AI Studio免费档'},
{name:'Groq 免费',base:'https://api.groq.com/openai/v1',models:'',priority:40,note:'免费档以控制台为准'},
{name:'DeepSeek 官方',base:'https://api.deepseek.com/v1',models:'deepseek-chat',priority:50,note:'官方接口，额度/充值以官网为准'},
{name:'NVIDIA DeepSeek 免费',base:'https://integrate.api.nvidia.com/v1',models:'deepseek-ai/deepseek-v4.1-flash',priority:60,note:'免费试用不绑卡'},
{name:'OpenRouter 免费',base:'https://openrouter.ai/api/v1',models:'openrouter/free',priority:70,note:':free模型免费'}];
let quickIdx=0;
function renderQuick(){document.getElementById('quickBtns').innerHTML=QUICK.map((q,i)=>'<button class="'+(i===quickIdx?'':'ghost')+'" style="font-size:20px;padding:14px 20px" onclick="quickPick('+i+')">'+q.name+'</button>').join('');
document.getElementById('q_name').value=QUICK[quickIdx].name+'（'+QUICK[quickIdx].base+'）';
document.getElementById('connUrl').textContent=location.origin+'/v1';}
function quickPick(i){quickIdx=i;renderQuick();document.getElementById('q_key').focus();}
async function quickSave(){const q=QUICK[quickIdx],key=document.getElementById('q_key').value.trim();
const msg=document.getElementById('q_msg');
if(!key){msg.textContent='先粘贴 Key 再保存';return;}
msg.textContent='正在保存…';
const old=providers.find(p=>p.base_url===q.base);
const {data}=await api('/api/admin/provider/save',{id:old?old.id:null,name:old?old.name:q.name,base_url:q.base,priority:old?old.priority:q.priority,api_key:key,clear_key:false,enabled:true,models:(old&&old.models)||q.models,model_map:{},note:(old&&old.note)||q.note});
if(!data.ok){msg.textContent='保存失败：'+(data.error||'');return;}
document.getElementById('q_key').value='';
await load();
const now=providers.find(p=>p.base_url===q.base);
if(now){msg.textContent='已保存，正在检测…';await api('/api/admin/provider/check',{id:now.id});await load();
const after=providers.find(p=>p.base_url===q.base);
msg.textContent='保存成功。检测结果：'+(after?after.health:'已保存');}
else msg.textContent='保存成功';}

renderQuick();
load();
</script></body></html>"""

if __name__ == "__main__":
    init_db()
    print(f"free-api-gateway listening on 0.0.0.0:{PORT}  admin: /admin")
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
