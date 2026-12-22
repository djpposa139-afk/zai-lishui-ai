#!/bin/sh
# 在溧水 AI 网关启动脚本（前台运行，systemd / 容器 Start Command 直接用它）
# 用法：PORT=8080 ./start.sh
# 可选环境变量（只在服务器上设，绝不写进聊天/代码仓库）：
#   PORT             监听端口，默认 8080
#   ADMIN_PASSWORD   设了会在每次启动时覆盖后台管理员密码；搬库路线一般不要设
#   GATEWAY_SECRET   节点 Key 加密密钥；与 .secret 二选一，见 README-部署.md
#   GATEWAY_API_KEY  网关访问 Key；设了优先于后台 DB 里的 gateway_key
#   BRAND_NAME       网页端名称，默认「在溧水 AI 助手」
set -eu
cd "$(dirname "$0")"

# 服务器本地密钥文件（可选）：同目录 .gateway-secrets，权限必须 600，格式 KEY=VALUE 每行一个
if [ -f .gateway-secrets ]; then
  set -a
  # shellcheck disable=SC1091
  . ./.gateway-secrets
  set +a
fi

export PORT="${PORT:-8080}"
exec python3 app.py
