# Computational supplement — Marked compositions of Schur-equivalent skew diagrams at a given pitch

Cross-check scripts for *Marked compositions of Schur-equivalent skew diagrams at a given pitch* (`shields-2026-skew-restoration-clock.tex`).  The paper recovers a composition at every supplied pitch and determines the whole connected class at a source minimum.  The checks compute ribbon classes by coarsening, compare signed projection entries with support masks, reconstruct flags from ranks and compare border derivatives with independent truncated solves.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Use Python 3.10 or newer.  From this directory run:

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Where | Script | Paper section | Content |
|---|---|---|---|
| §1 Thms 1.1–1.3, §10 Cor 10.2, §12 Lem 12.2, §A | `check_pitch.py` | `sec:intro`, `sec:fiber`, `sec:domino`, `sec:shifts` | Ribbon pitch sets and prescribed fibers, the two-slot criterion, empty colors and cyclic generation. |
| §3 Lem 3.1, …, §9 Lem 9.1, §A Lem A.2 | `check_blocks.py` | `sec:clock`, `sec:windows`, `sec:cell`, `sec:grid`, `sec:compensation`, `sec:shifts` | Northeast ranks, short crossings, matched borders and odd-column exclusion. |
| §12 Lem 12.1, §D Prop D.1, §E | `check_private_period.py` | `sec:domino`, `sec:private-period`, `sec:proper-subgroup` | Compare finite-depth periods with mask unions, including both types of restored seat. |

A failed assertion stops the run.  A successful run ends with `ALL PASS`.

## Coverage by section

| Section | Scope |
|---|---|
| `sec:intro` | Compare pitch sets for ribbon Schur classes of spans four through ten.  At an empty-overlap minimum and at each empty-overlap prime pitch, reconstruct the entire ribbon class independently from the outer class and the two orientations of the inner.  Also check a nonminimal prime chart on a row and a single minimum-pitch-twelve pair, not its full class. |
| `sec:clock` | Recover both lists of weak squares on four seats after triangular changes of basis.  Test the longest short crossing with one or two extreme contributions, excluding entries covered by a longer block. |
| `sec:windows`, `sec:cell`, `sec:grid`, `sec:compensation` | Test the sign and pole cancellation of `eq:borders` symbolically for one occurrence and the border product for two occurrences, including a larger unselected block.  Compare the border gradients and the two end solves through the incident terminal, covering the horizons used in `lem:windows`, `lem:cell-blocks`, `lem:calibration` and `lem:free-action`. |
| `sec:fiber` | Check the word condition of `cor:two-slot-criterion` for every ribbon of span four through ten with a ribbon mate outside its rotation orbit.  This does not test unrestricted existence. |
| `sec:domino` | For ribbon domino charts of pitches two through six with empty overlap, compare upper triangles at the exponential specialization with the actual inner words up to turn. |
| `sec:shifts` | For semiprime pitches through 64 and pitch eight, check the empty-overlap hook witnesses and every possible nonzero step in each admissible lift group.  The subgroup control at twelve concerns divisibility only.  For `lem:order-two` test the selected-column and replacement-minor cases at the exponential specialization, including a unit and a first odd column greater than one. |
| `sec:private-period`, `sec:proper-subgroup` | On individual strips of pitches four, six and eighteen, compare the test through depth \(D-2\) with template existence and the least template period for each admissible divisor \(D\).  At pitch six restore each label separately at a phase where both are absent.  Check the new grid through depth \(p-1\).  A ribbon with upper period six fails on the first lower diagonal.  These tests do not realize a Schur-equal two-color pair or prove the general transfer. |

## Dependencies

Refer to `requirements.txt`.  All matrix operations use exact SymPy arithmetic.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

This directory is also subject to the patent and trademark terms in the
LICENSE.txt at the root of the repository.

## References

Refer to the paper for references.
