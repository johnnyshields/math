#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_generic_orders.py
echo "ALL PASS"
