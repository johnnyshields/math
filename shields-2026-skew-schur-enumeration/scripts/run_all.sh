#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
python3 -B verify_enumeration_area.py
python3 -B verify_enumeration_growth.py
echo "ALL PASS"
