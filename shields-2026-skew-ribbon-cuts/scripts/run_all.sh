#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_birth_parity.py
python3 check_lift_converse.py
python3 check_fitted_discrepancy.py
echo "ALL PASS"
