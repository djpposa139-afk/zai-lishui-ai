#!/bin/sh
set -e
python3 -m zipfile -e render-rebuild-2026-12-22.zip . || python -m zipfile -e render-rebuild-2026-12-22.zip .
cd render-rebuild-2026-12-22
exec sh ./start.sh
