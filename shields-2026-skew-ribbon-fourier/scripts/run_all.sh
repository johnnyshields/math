#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_asymmetric_factors.py
python3 check_three_part_spectra.py
python3 check_orientation.py
echo 'ALL PASS'
