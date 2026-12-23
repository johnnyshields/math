/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionGammaLow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionChartAssembly

/-!
# Two paired heats with a gridded ratio agree through degree `w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:strip`:
"the trial and incident mate child `Γ_K` times a grid unit"): the heat `Γ_K` of the child and `Γ_E` of
a source end differ by a grid unit, so their coefficients below `p` agree.

`low_eq_of_gridded`: for series `Γ_E`, `Γ_K` of constant term `1` with `Γ_K Γ_E⁻¹` gridded below
`w + 1` (`w < p`), `coeff n Γ_K = coeff n Γ_E` for `n ≤ w`.  Consequently the Gram series `W` of the
mate's board, which agrees with `J Γ_K` through degree `w` (end windows of the mate, `LowEnds`), agrees
with `J Γ_E` there as well (`hWL_of_gridded`), whether or not the end windows of the source end's mark
are those of the mate.  The end windows of a Schur mate need not be those of the source: the
half-turn of the `N = 20` source has block-`0` lists `({2},{0,2})` against `({2},{0,1})` and block-`6`
lists `({1,2},{0})` against `({0,2},{0})` (`p = 3`, `w = 2`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip PowerSeries

theorem low_eq_of_gridded {p w : ℕ} (hw : w < p) {ΓE ΓK : LambdaField⟦X⟧}
    (hE : constantCoeff ΓE = 1) (hK : constantCoeff ΓK = 1)
    (hg : GriddedBelow p (w + 1) (ΓK * ΓE⁻¹)) :
    ∀ n ≤ w, coeff n ΓK = coeff n ΓE := by
  intro n hn
  have hE0 : constantCoeff ΓE ≠ 0 := by rw [hE]; exact one_ne_zero
  have h : ΓK = (ΓK * ΓE⁻¹) * ΓE := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hE0, mul_one]
  have hp0 : 0 < p := by omega
  have c0 : coeff 0 (ΓK * ΓE⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hK, PowerSeries.constantCoeff_inv, hE]
    simp
  conv_lhs => rw [h]
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0, n)]
  · rw [c0, one_mul]
  · rintro ⟨i, j⟩ hij hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hi0 : i ≠ 0 := by
      rintro rfl
      apply hne
      simp only [zero_add] at hs
      rw [hs]
    have : coeff i (ΓK * ΓE⁻¹) = 0 := by
      refine hg i (by simp at hs; omega) ?_
      intro hd
      obtain ⟨c, hc⟩ := hd
      have : c ≠ 0 := fun h0 => hi0 (by rw [hc, h0, mul_zero])
      have : p ≤ i := by rw [hc]; exact Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero this)
      simp at hs; omega
    simp [this]
  · intro h0
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h0

/-- **The Gram series of the board agrees with `J Γ_E` through degree `w`**, from its agreement with
`J Γ_K` and the gridded ratio `Γ_K Γ_E⁻¹`. -/
theorem hWL_of_gridded {p w : ℕ} (hw : w < p) {W ΓE ΓK : LambdaField⟦X⟧}
    (hE : constantCoeff ΓE = 1) (hK : constantCoeff ΓK = 1)
    (hg : GriddedBelow p (w + 1) (ΓK * ΓE⁻¹))
    (hWK : ∀ n ≤ w, coeff n W = coeff n (jtSeries * ΓK)) :
    ∀ n ≤ w, coeff n W = coeff n (jtSeries * ΓE) := by
  intro n hn
  rw [hWK n hn, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [low_eq_of_gridded hw hE hK hg x.2 (by omega)]

end SkewRestorationClock.Grid
