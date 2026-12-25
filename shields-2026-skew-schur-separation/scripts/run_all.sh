#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
python3 -B verify_separation_frontier.py
python3 -B verify_separation_paths.py
python3 -B verify_separation_witnesses.py
echo "ALL PASS"
