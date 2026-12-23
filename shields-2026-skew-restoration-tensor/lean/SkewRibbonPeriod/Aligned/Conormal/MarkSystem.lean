-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/MarkSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/MarkSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/MarkSystem.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.Compensator
import SkewRibbonPeriod.Faithful.FreshCoefficient

/-!
# The pivot system of a legal mark

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

For a legal mark `η` of period `q` and width `u`, the fine row images
`y_j = Φ_η(h_j) = c_j h_{jq+u} + d_j` form a pivot system (`PivotSystem.ofMark`), by
`fresh_pivot_coefficient`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

theorem fresh_pivot_pv {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    ∃ c d : Lambda, compositionMap η (X j) = c * X (pv (periodPNat η hη) η.width j) + d ∧
      c ≠ 0 ∧ IsBelow η.period.toNat c ∧ IsBelow (pv (periodPNat η hη) η.width j : ℕ) d := by
  obtain ⟨c, d, x, hx, he, hc, hcb, hdb⟩ := fresh_pivot_coefficient hη j
  have : x = pv (periodPNat η hη) η.width j := by
    apply PNat.eq
    rw [hx]; simp [pv_coe, periodPNat_coe]
  subst this
  exact ⟨c, d, he, hc, hcb, hdb⟩

theorem pv_coe_mk {η : MarkedInner} (hη : η.IsLegal) (j : ℕ) (h : 1 ≤ j) :
    ((pv (periodPNat η hη) η.width ⟨j, h⟩ : ℕ+) : ℕ) = j * η.period.toNat + η.width := rfl

/-- The pivot system of a legal mark. -/
noncomputable def pivotSystemOfMark {η : MarkedInner} (hη : η.IsLegal) : PivotSystem where
  q := η.period.toNat
  x := fun j => if h : 1 ≤ j then pv (periodPNat η hη) η.width ⟨j, h⟩ else 1
  c := fun j => if h : 1 ≤ j then (fresh_pivot_pv hη ⟨j, h⟩).choose else 0
  d := fun j => if h : 1 ≤ j then (fresh_pivot_pv hη ⟨j, h⟩).choose_spec.choose else 0
  x_mono := by
    intro i j hi hij
    have hj : 1 ≤ j := by omega
    simp only [hi, hj, dite_true]
    rw [pv_coe_mk hη, pv_coe_mk hη]
    have := hη.period_pos
    have h2 : 0 < η.period.toNat := by omega
    nlinarith
  q_le := by
    intro j hj
    simp only [hj, dite_true]
    rw [pv_coe_mk hη]
    nlinarith
  c_ne := by
    intro j hj
    simp only [hj, dite_true]
    exact (fresh_pivot_pv hη ⟨j, hj⟩).choose_spec.choose_spec.2.1
  c_vars := by
    intro j hj k hk
    simp only [hj, dite_true] at hk
    have := mem_supported.mp (fresh_pivot_pv hη ⟨j, hj⟩).choose_spec.choose_spec.2.2.1
      (Finset.mem_coe.mpr hk)
    exact this
  d_vars := by
    intro j hj k hk
    simp only [hj, dite_true] at hk ⊢
    have := mem_supported.mp (fresh_pivot_pv hη ⟨j, hj⟩).choose_spec.choose_spec.2.2.2
      (Finset.mem_coe.mpr hk)
    exact this

/-- The pivot polynomials of the system are the fine row images. -/
theorem pivotSystemOfMark_y {η : MarkedInner} (hη : η.IsLegal) (j : ℕ) (hj : 1 ≤ j) :
    (pivotSystemOfMark hη).y j = compositionMap η (X ⟨j, hj⟩) := by
  unfold PivotSystem.y pivotSystemOfMark
  simp only [hj, dite_true]
  exact (fresh_pivot_pv hη ⟨j, hj⟩).choose_spec.choose_spec.1.symm

end SkewRibbonPeriod
