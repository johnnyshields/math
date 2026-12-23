/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsHG.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsLowP
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Strip.Formula
import SkewRestorationClock.Grid.Gridded

/-!
# `G_{LH}` over the strip `Γ_K` is gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof: "give `Γ_E` times a grid unit ... by `lem:strip`") and «Compensated inputs
and the last column» (`lem:free-action`): the gridded ratio `G_{LH} Γ_K⁻¹`.

* `gridded_G_of_strip_shapes`: if the forward input of a board `LH` has the strip shape
  `U_K l(z^p)` and its turned input the shape `U_K^* l'(z^p)` below `n`, then `G_{LH} Γ_K⁻¹` is
  gridded below `n` (for a board `LH` of any span).
* `gridded_G_of_gauge`: below `p` it is gridded without any shape, from the low gauge
  (`gauge_low_eq_p`).
* `gridded_G_composite`: for the board of a composite `ω ∘ A`, the two shapes are `strip_formula`
  and `strip_formula_turned`, so the coarse data of `A` over the row strip of `K` give the ratio
  gridded below `m p`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

variable {p : ℕ}

/-- **`G_{LH} Γ_K⁻¹` is gridded below `n` when the two inputs of `LH` have the strip shape of
`K`.** -/
theorem gridded_G_of_strip_shapes (hp : p ≠ 0) {m n : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {K : Diagram} {l l' : LambdaField⟦X⟧}
    (hF : ∀ k, k < n → coeff k (unitU m LH jtSeries) = coeff k (diagU K * gridExpand p l))
    (hT : ∀ k, k < n → coeff k (unitU m (antiT LH) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * gridExpand p l')) :
    GriddedBelow p n (gOf m jtSeries LH * (gammaPair K)⁻¹) := by
  have hΓ : constantCoeff (gammaPair K) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have h1 : AgreeBelow n (unitU m (antiT LH) jtSeries)
      (unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * expand p hp l') := by
    rw [← gridExpand_eq_expand hp]; exact hT
  have h2 : AgreeBelow n (unitU m LH jtSeries) (diagU K * expand p hp l) := by
    rw [← gridExpand_eq_expand hp]; exact hF
  have h3 := (h1.mul h2).mul (AgreeBelow.refl n (gammaPair K)⁻¹)
  have e : unitU (Prof.span (cellProfile K).2) (antiT (bdL K)) jtSeries * expand p hp l' *
      (diagU K * expand p hp l) * (gammaPair K)⁻¹ = expand p hp (l' * l) := by
    have : gammaPair K * (gammaPair K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hΓ
    calc _ = (gammaPair K * (gammaPair K)⁻¹) * expand p hp (l' * l) := by
          unfold gammaPair; rw [map_mul]; ring
      _ = _ := by rw [this, one_mul]
  rw [e] at h3
  unfold gOf
  exact GriddedBelow.of_agree (griddedBelow_expand hp n _) h3

/-- **Below `p` the ratio is gridded from the low gauge.** -/
theorem gridded_G_of_gauge {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (lH : Fin.last m ∉ IH) {A : Diagram}
    (hA : IsConnectedSkew A) (hpm : p - 1 ≤ m) (hl : LowEndsP (p := p) CH IH ω A) :
    GriddedBelow p p (gOf m jtSeries LH * (gammaPair (ω.compose A))⁻¹) := by
  have hΓ : constantCoeff (gammaPair (ω.compose A)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hg := gOf_low_eq_p hLH h0H lH hω hp hf hA hpm hl
  have hg' : AgreeBelow p (gOf m jtSeries LH) (gammaPair (ω.compose A)) := fun k hk => hg k hk
  have h1 := hg'.mul (AgreeBelow.refl p (gammaPair (ω.compose A))⁻¹)
  intro k hk hd
  have hk0 : k ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  rw [h1 k hk, PowerSeries.mul_inv_cancel _ hΓ, PowerSeries.coeff_one]
  simp [hk0]

/-- **The board of a composite `ω ∘ A` over the row strip `ω ∘ R`.**  With the coarse data of
`strip_formula` and `strip_formula_turned` (the second sequences `σ`, `σ'` of the strip, the coarse
inputs `l`, `l'` supported on the flags of `A`), `G_{ω ∘ A} Γ_{ω ∘ R}⁻¹` is gridded below `M p`. -/
theorem gridded_G_composite {ω : MarkedInner} {s t s' t' : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l Hc l' Hc' : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1)
    (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (Hc * l) = 0)
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hl0' : coeff 0 l' = 1)
    (hlY' : ∀ j, 1 ≤ j → j < M → wordY (rotate A) j = 0 → coeff j l' = 0)
    (hlX' : ∀ j, j < M → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0) {n : ℕ}
    (hn : n ≤ M * p) :
    GriddedBelow p n (gOf (Prof.span (cellProfile (ω.compose A)).2) jtSeries (bdL (ω.compose A)) *
      (gammaPair (ω.compose R))⁻¹) := by
  have hp0 : p ≠ 0 := by omega
  refine gridded_G_of_strip_shapes hp0 (l := l) (l' := l') (fun k hk => ?_) (fun k hk => ?_)
  · exact strip_formula hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX k (by omega)
  · exact strip_formula_turned hω hp hf hph' hA hR hspA hspR hMN hRrow hσ' hHc' hl0' hlY' hlX' k
      (by omega)

end SkewRestorationClock.Strip
