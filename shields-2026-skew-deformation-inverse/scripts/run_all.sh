#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
python3 -B verify_inverse_short_queries.py
echo "ALL PASS"
