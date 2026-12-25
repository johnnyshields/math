# Computational supplement — Constructive tableau bijections for skew Schur equivalence

Cross-check scripts for *Constructive tableau bijections for skew Schur equivalence*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-schur-bijections.tex`.

The finite margin bounds and trajectory examples use exact arithmetic and enumeration. The checks distinguish finite witnesses from the general proofs of the maps.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_recording_examples.py` | `sec:coherence`, `sec:recording-maps` | Noncommuting routes, quartic recording moves, and signed routing and rotation examples. |
| `verify_tableau_contact_weights.py` | `sec:middle`, `prop:contact-weight` | Common polynomial, different descent-restricted coefficients, and the fixed-recording obstruction. |
| `verify_packet_examples.py` | `sec:packet-routes`, `sec:local-move-limits` | Recurrent keys in the 85-switch path, exact same-end jump, and 40,002-state prefix with inverse checks. The two switch counts at pitch 80. |
| `verify_tableau_ordered_requests.py` | `sec:padded-straightening` | Every free-arm choice in the ordered requests: five and 21 states, six forks, and two forced exit addresses. |
| `verify_jump_examples.py` | `sec:punctures` | Joint residue–descent witness, 176/384 changes, and the recording counts in both gauges. |
| `verify_local_obstructions.py` | `sec:local-move-limits` | Two pulses, one-arm failures, mixed-arm counts, and the finite constrained-queue and carrier counts. |
| `verify_tableau_margins.py` | `sec:one-jump` | All distinct- and shared-port margin values for a single jump. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`. The checks use exact integer arithmetic. The local `tableau_support` package supplies boundary words, insertion and switching, and the jump and packet operations shared by the entry points.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
