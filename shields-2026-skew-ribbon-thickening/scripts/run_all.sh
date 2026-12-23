#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 check_endpoint_transition.py
python3 check_boundary_determinant.py
echo 'ALL PASS'
