#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
python3 -B verify_contact_turns.py
python3 -B verify_contact_corners.py
python3 -B verify_contact_jack.py
echo "ALL PASS"
