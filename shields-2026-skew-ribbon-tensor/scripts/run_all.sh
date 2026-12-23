#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B check_pinned_test.py
python3 -B check_pinned_matrix.py
python3 -B check_pinned_compression.py
python3 -B check_unpaired_response.py
python3 -B check_local_windows.py
python3 -B check_first_column.py
python3 -B check_first_column_cubic.py
python3 -B check_first_column_transfer.py
python3 -B check_first_column_lift.py
python3 -B check_first_column_descent.py
echo 'ALL PASS'
