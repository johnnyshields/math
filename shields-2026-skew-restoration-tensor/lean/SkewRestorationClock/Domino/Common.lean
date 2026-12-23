/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Common.lean (neutral strip)
import SkewRestorationClock.Ribbon.BoardsEqual
import SkewRestorationClock.Domino.Equivariant

/-!
# The common paired product of two Schur-equal profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, the hypothesis that `H u u'` is common).

For two profiles with equal Schur functions the paired product `H · U · U'` of the two proper
boards is common through the span (`hW_of_schur_eq`), which is the hypothesis `hW` of
`period_sum_defect` and `period_sum_of_equivariant`; and the paired sums of the projections agree as
matrices (`period_sum_neutral`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {K : Type*} [Field K]

/-- Equal coefficients through degree `n` of two series give equal coefficients of their products
with a common series. -/
theorem coeff_mul_congr {a b : K⟦X⟧} (H : K⟦X⟧) {n : ℕ}
    (h : ∀ i, i ≤ n → coeff i a = coeff i b) : coeff n (H * a) = coeff n (H * b) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

/-- **`hW` for Schur-equal profiles.** -/
theorem hW_of_schur_eq {r : ℕ} (PF PH : SkewGluing.Profile (r + 1)) (hS : PF.schur = PH.schur) :
    ∃ hm : Prof.span PH = Prof.span PF, ∀ n, n ≤ Prof.span PF →
      coeff n (jtSeries * (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
          unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)) =
        coeff n (jtSeries * (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
          unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)) := by
  obtain ⟨hm, hG, -, -⟩ := common_values_of_schur_eq PF PH hS
  refine ⟨hm, fun n hn => coeff_mul_congr _ fun i hi => ?_⟩
  have := hG i (by omega)
  simp only [gOf] at this
  rw [mul_comm, this, mul_comm]

/-- **`eq:period-sum` for the neutral projections of two Schur-equal profiles**, as an identity of
matrices (no scalar defect). -/
theorem period_sum_neutral {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) :
    ∃ hm : Prof.span PH = Prof.span PF,
      projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries +
          projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries =
        projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries +
          projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries := by
  obtain ⟨hm, -, h, -⟩ := common_values_of_schur_eq PF PH hS
  exact ⟨hm, h⟩

end SkewRestorationClock.Domino
