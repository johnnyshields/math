#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
python3 -B verify_recording_examples.py
python3 -B verify_tableau_contact_weights.py
python3 -B verify_packet_examples.py
python3 -B verify_tableau_ordered_requests.py
python3 -B verify_jump_examples.py
python3 -B verify_local_obstructions.py
python3 -B verify_tableau_margins.py
echo "ALL PASS"
