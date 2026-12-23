#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_pitch.py
python3 check_blocks.py
python3 check_private_period.py
echo "ALL PASS"
