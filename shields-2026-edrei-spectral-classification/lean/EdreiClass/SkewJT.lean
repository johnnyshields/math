import Shields.Combinatorics.Young.LGVOddBranching
import EdreiClass.LGVTableau
import EdreiClass.LGVOdd

/-!
# Assembling the supersymmetric branching identity

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«The skew-hook criterion» (`lem:app-skew-hook`, `eq:app-super-branching`,
`eq:app-skew-Schur`).

`LGVOdd` proves \eqref{eq:app-super-branching} at two rows from two hypotheses: the even
tableau bijection `NonCrossingIsSkewSchur`, and its odd counterpart
`NonMeetingIsSkewSchurTranspose`.  `LGVTableau` proves the first outright, and this module
discharges it.

The odd one is proved too, in `LGVOddTableau`, which was written after this module and
therefore discharges the remaining hypothesis there rather than here:
`LGVOddTableau.sum_nonMeeting_mixed_eq_superSkewSchur_uncond` is the unconditional form of
\eqref{eq:app-super-branching} at two rows.  What follows is the intermediate step, kept
because it is what `LGVOdd` consumes directly.

Nothing here is new mathematics; it is the wiring, isolated so that the hypotheses being
discharged are visible in one place rather than inferred by comparing modules.

Sorry-free.
The mathematics here is paper-independent and lives in
`Shields.Combinatorics.Young.LGVOddBranching`; this module re-exports it under the paper's
namespace.
-/

namespace EdreiClass

export Shields (sum_nonMeeting_mixed_eq_superSkewSchur_of_odd skewJacobiTrudi_two_even)

/-! ## Axiom footprint -/

/-- info: 'Shields.sum_nonMeeting_mixed_eq_superSkewSchur_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonMeeting_mixed_eq_superSkewSchur_of_odd

/-- info: 'Shields.skewJacobiTrudi_two_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewJacobiTrudi_two_even

end EdreiClass
