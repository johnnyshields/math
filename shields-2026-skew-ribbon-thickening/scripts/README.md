# Computational supplement — Which ribbon Schur equivalences survive uniform thickening?

Cross-check scripts for *Which ribbon Schur equivalences survive uniform thickening?* (`shields-2026-skew-ribbon-thickening.tex`).  The scripts use exact integer polynomials and rational arithmetic.  They construct skew diagrams from the row lengths and overlaps and use the physical Jacobi–Trudi entries, including zero indices and repeated positive indices.

The paper classifies every skew Schur mate of a uniformly thickened ribbon.  All ribbon mates survive below the shorter original end-row length; at that width and above, only the rotation orbit survives.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Reference environment: Python 3.12, SymPy 1.14.0, mpmath 1.3.0.

```bash
python -m pip install -r requirements.txt
./run_all.sh
```

A failed assertion exits nonzero; a successful run ends with `ALL PASS`.

## Scripts by section

| Where | Script | Paper section | Content |
| --- | --- | --- | --- |
| §1–2 | `check_endpoint_transition.py` | `sec:introduction`, `sec:lifts` | Checks the four-to-two transition in the opening example and a reflected-end example. Compares exact Jacobi–Trudi polynomials with independently enumerated ribbon coarsenings, sweeps widths across the predicted threshold, and verifies marked cell unions, empty hatted marks, and strict factor areas. |
| §3 | `check_boundary_determinant.py` | `sec:boundary` | Checks `prop:complement` against the full geometric board by direct elimination, including equal ends with both boundary units, omitted initial and terminal contributions, and the permutation sign. |

## Coverage by section

**Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row marked **⚠️ Partial** below reflects the scope of the computational supplement, not of the paper.

| Where | Status | Scope |
| --- | --- | --- |
| `sec:introduction` | ⚠️ Partial | Exact width sweep for all positive erased words of sizes 2 through 8 with at least two parts, and two four-element ribbon classes. |
| `sec:lifts` | ⚠️ Partial | Cell unions and factor areas for sampled legal end marks and both orientations of the outers; not a test of the general Hall-adjoint argument. |
| `sec:boundary` | ⚠️ Partial | Exact finite-board identities at one rational evaluation of the physical letters, across five inner geometries and four outer words each. |
| `sec:distinct`, `sec:caps`, `sec:reflection` | ❌ Missing | The boundary check compares the finite determinants in these geometries. It does not test the separate leading-index, cap reconstruction, or delayed Jacobian identities. |

## Dependencies

Refer to `requirements.txt`.

## License

Code is made available under the MIT license (see `LICENSE.txt`).
This directory is also subject to the patent and trademark terms in the
`LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
