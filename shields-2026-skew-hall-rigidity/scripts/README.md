# Computational supplement — Rigidity of skew Hall–Littlewood and Macdonald functions

Cross-check scripts for *Rigidity of skew Hall–Littlewood and Macdonald functions*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-hall-rigidity.tex`.

The active-contact exclusion uses exact resultants and modular calculations. The script reruns that certificate and checks symbolic identities from the silent-contact proof.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_hall_contacts.py` | `subsec:elimination`, `subsec:elimination-lag` | Three active resultant rows, modular nonvanishing and admissibility; matching polynomials and the silent exchange. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
