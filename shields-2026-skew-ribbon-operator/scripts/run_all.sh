#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B check_polarization.py
python3 -B check_inner_weights.py
echo 'ALL PASS'
