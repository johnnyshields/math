/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsHG

/-!
# The strip shapes of the mate from the calibration ratios

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): the mate has the strip shape of `K` through the calibration ratios against the
trial.

For a board `LH` (the proper board of the mate) and a trial diagram `BT`, let
`Rp = U_{LH} U_{BT}⁻¹` and `Rm = U_{LH^*} U_{BT^*}⁻¹` be the calibration ratios.  If `BT` has the
strip shape of `K` (`sT`, `sT'`, the strip formulas of the trial as a composite) and `Rp`, `Rm` are
gridded below `n`, then `U_{LH}` and `U_{LH^*}` have the strip shape of `K` below `n`
(`strip_shapes_of_calibration`), and `G_{LH} Γ_K⁻¹` is gridded below `n`
(`gridded_G_of_calibration`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

variable {p : ℕ}

/-- A ratio `U / V` gridded below `n`, with `V` of the strip shape `W l(z^p)` below `n` and
`V` invertible, makes `U` of the strip shape `W l'(z^p)` below `n`. -/
theorem strip_shape_of_ratio (hp : p ≠ 0) {n : ℕ} {U V W Rr : LambdaField⟦X⟧} {l : LambdaField⟦X⟧}
    (hV : constantCoeff V ≠ 0) (hR : Rr = U * V⁻¹) (hg : GriddedBelow p n Rr)
    (hs : ∀ k, k < n → coeff k V = coeff k (W * gridExpand p l)) :
    ∃ l' : LambdaField⟦X⟧, ∀ k, k < n → coeff k U = coeff k (W * gridExpand p l') := by
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp).1 hg
  refine ⟨ρ * l, fun k hk => ?_⟩
  have hU : U = Rr * V := by rw [hR, mul_assoc, PowerSeries.inv_mul_cancel _ hV, mul_one]
  have h1 : AgreeBelow n V (W * expand p hp l) := by
    rw [← gridExpand_eq_expand hp]; exact hs
  have h2 := hρ.mul h1
  have e : expand p hp ρ * (W * expand p hp l) = W * expand p hp (ρ * l) := by
    rw [map_mul]; ring
  rw [e] at h2
  rw [hU, gridExpand_eq_expand hp]
  exact h2 k hk

/-- **The two strip shapes of the board `LH` from the calibration ratios.** -/
theorem strip_shapes_of_calibration (hp : p ≠ 0) {m n : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {K BT : Diagram}
    {Rp Rm lT lT' : LambdaField⟦X⟧}
    (hRp : Rp = unitU m LH jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU m (antiT LH) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    (hgp : GriddedBelow p n Rp) (hgm : GriddedBelow p n Rm)
    (sT : ∀ k, k < n → coeff k (diagU BT) = coeff k (diagU K * gridExpand p lT))
    (sT' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * gridExpand p lT')) :
    ∃ l l' : LambdaField⟦X⟧,
      (∀ k, k < n → coeff k (unitU m LH jtSeries) = coeff k (diagU K * gridExpand p l)) ∧
      (∀ k, k < n → coeff k (unitU m (antiT LH) jtSeries) = coeff k
        (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * gridExpand p l')) := by
  have hV : constantCoeff (diagU BT) ≠ 0 := by
    unfold diagU; obtain ⟨hL, h0, -⟩ := bdL_facts BT
    rw [unitU_const hL h0]; exact one_ne_zero
  have hV' : constantCoeff
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) ≠ 0 := by
    obtain ⟨hL, h0, hl⟩ := bdL_facts BT
    obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hl
    rw [unitU_const hL' h0']; exact one_ne_zero
  obtain ⟨l, hl⟩ := strip_shape_of_ratio hp hV (Rr := Rp) (U := unitU m LH jtSeries) hRp hgp sT
  obtain ⟨l', hl'⟩ := strip_shape_of_ratio hp hV' (Rr := Rm) (U := unitU m (antiT LH) jtSeries)
    hRm hgm sT'
  exact ⟨l, l', hl, hl'⟩

/-- **`G_{LH} Γ_K⁻¹` is gridded below `n` from the calibration ratios and the strip shape of the
trial.** -/
theorem gridded_G_of_calibration (hp : p ≠ 0) {m n : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {K BT : Diagram}
    {Rp Rm lT lT' : LambdaField⟦X⟧}
    (hRp : Rp = unitU m LH jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU m (antiT LH) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    (hgp : GriddedBelow p n Rp) (hgm : GriddedBelow p n Rm)
    (sT : ∀ k, k < n → coeff k (diagU BT) = coeff k (diagU K * gridExpand p lT))
    (sT' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * gridExpand p lT')) :
    GriddedBelow p n (gOf m jtSeries LH * (gammaPair K)⁻¹) := by
  obtain ⟨l, l', hF, hT⟩ := strip_shapes_of_calibration hp hRp hRm hgp hgm sT sT'
  exact gridded_G_of_strip_shapes hp hF hT

/-- **`hG` from the output of `lem_calibration_of_charts`.**  `Rp`, `Rm` are the calibration ratios
of the proper board `LH = properPaddedInverse P₂` of the mate against the trial `BT` (the
spelling of `hRp`, `hRm` is that of `Grid.lem_calibration_of_charts`), `hcal` is its conclusion,
`sT` and `sT'` are the forward and turned strip shapes of the trial through `K` below `t p`, and
`n ≤ t p`. -/
theorem gridded_G_of_lem_calibration (hp : p ≠ 0) {n₂ : ℕ} {P₂ : Profile n₂} {K BT : Diagram}
    {Rp Rm lT lT' : LambdaField⟦X⟧} {t n : ℕ}
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    (hcal : GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm)
    (sT : ∀ k, k < t * p → coeff k (diagU BT) = coeff k (diagU K * gridExpand p lT))
    (sT' : ∀ k, k < t * p →
      coeff k (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) = coeff k
        (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * gridExpand p lT'))
    (hn : n ≤ t * p) :
    GriddedBelow p n (gOf (Prof.span P₂) jtSeries (Prof.properPaddedInverse P₂) *
      (gammaPair K)⁻¹) :=
  gridded_G_of_calibration hp hRp hRm (hcal.1.mono (by omega)) (hcal.2.mono (by omega))
    (fun k hk => sT k (by omega)) (fun k hk => sT' k (by omega))

end SkewRestorationClock.Strip
