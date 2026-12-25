# Computational supplement — Separating skew Schur functions by coefficients and finite alphabets

Cross-check scripts for *Separating skew Schur functions by coefficients and finite alphabets*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-schur-separation.tex`.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_separation_frontier.py` | `sec:inserted` | Proper-pitch scans, the greedy contents, and both exact deficit-one distinguishing counts. |
| `verify_separation_paths.py` | `eq:seven`, `app:threshold-hardness` | Seven-column matching collision and first distinguishing term; unique realizations and forbidden slots in the orientation and flag inventories. |
| `verify_separation_witnesses.py` | `sec:alphabets`, `app:weak-interval-turn` | The all-ones polynomial and the first complete and elementary determinant layers. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
