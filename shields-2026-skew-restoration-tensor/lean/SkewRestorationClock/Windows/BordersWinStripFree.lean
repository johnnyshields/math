/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripFree.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinComposite
import SkewRestorationClock.Windows.BordersWinLetterFree
import SkewRestorationClock.Windows.BordersWinFreeForm
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Strip.Deriv
import SkewRestorationClock.Windows.BordersWinStripChi

/-!
# The paired input of a row strip is free of the pole letter below the cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the head entries and the driver are free of the pole letter (letters through
`w < S`).

For a row strip `ω ∘ R` of span `N ≥ l ≥ 1`: the coefficients of `U_{ω∘R}`, of its turned input and
hence of `Γ = γ^* γ` (`Strip.gammaPair`) below `l p` are quotients of polynomials in `h_k`,
`k < l p` (`unitU_free_cut` at the cuts `(l) p` and `span + 1 - l p`, `Strip.isCut_row_priv`,
`isCut_row_head`), so free of `h_S` for `S ≥ l p` (`letterFree_gammaPair_below`).  Then `Γ⁻¹` and
the coefficients of `𝓗 f°`, `f° = z^{ap} b_x / (𝓗 Γ)`, with `b_x = [W x]_{≤ w}`, `W ≡ 𝓗 Γ` through
degree `w`, are free of `h_S` below `S` (`letterFree_strip_driver`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

theorem letterFree_of_lt {S : ℕ+} {t : ℕ} (hS : t ≤ (S : ℕ)) {x : LambdaField} {a b : Lambda}
    (hb : b ≠ 0) (ha : ∀ v ∈ a.vars, (v : ℕ) < t) (hb' : ∀ v ∈ b.vars, (v : ℕ) < t)
    (h : x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a) : LetterFree S x :=
  ⟨a, b, fun hv => absurd (ha S hv) (not_lt.2 hS), fun hv => absurd (hb' S hv) (not_lt.2 hS),
    hb, h⟩

/-- **The inputs of a row strip below `l p` are free of `h_S`, `S ≥ l p`.** -/
theorem letterFree_strip_inputs {ω : MarkedInner} {R : Diagram} {p N l : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l) (hlN : l ≤ N) (S : ℕ+)
    (hS : l * p ≤ (S : ℕ)) {j : ℕ} (hj : j < l * p) :
    LetterFree S (coeff j (diagU (ω.compose R))) ∧
      LetterFree S (coeff j (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries)) := by
  have hC := hω.isConnectedSkew_compose hR
  have hsp := Domino.span_cellProfile hC
  have hsc := Strip.span_compose_nat hω hp hR
  rw [hspR] at hsc
  have hspQ : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by rw [hsp, hsc]
  have hlp : l * p ≤ N * p := Nat.mul_le_mul_right p hlN
  constructor
  · have cut := Strip.isCut_row_priv hω hp hf hR hspR hRrow (j := l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at cut
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_cut (cellProfile (ω.compose R)).2 (t := l * p) (by omega)
      (bal_of_isCut_profile (cellProfile (ω.compose R)).2 cut) hj
    exact letterFree_of_lt hS hb ha hb' h
  · have cut := Strip.isCut_row_head hω hp hf hR hspR hRrow (j := N - l) (by omega)
    have hpos : (N - l) * p + ω.width + 1 = Prof.span (cellProfile (ω.compose R)).2 + 1 - l * p := by
      rw [hspQ, Nat.sub_mul]; omega
    rw [hpos] at cut
    have hrot : Prof.span ((cellProfile (ω.compose R)).2).rotate = Prof.span (cellProfile (ω.compose R)).2 := Domino.span_rotate_eq (cellProfile (ω.compose R)).2
    have bal := bal_rotate_of_bal (cellProfile (ω.compose R)).2 (p := l * p) (by omega) (bal_of_isCut_profile (cellProfile (ω.compose R)).2 cut)
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_cut ((cellProfile (ω.compose R)).2).rotate (t := l * p) (by omega) bal hj
    have e : unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R))) jtSeries =
        unitU (Prof.span ((cellProfile (ω.compose R)).2).rotate) (Prof.properPaddedInverse ((cellProfile (ω.compose R)).2).rotate) jtSeries :=
      (Domino.unitU_rotate (cellProfile (ω.compose R)).2).symm
    rw [e]
    exact letterFree_of_lt hS hb ha hb' h

/-- **`Γ = γ^* γ` of a row strip below `l p` is free of `h_S`, `S ≥ l p`.** -/
theorem letterFree_gammaPair_below {ω : MarkedInner} {R : Diagram} {p N l : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l) (hlN : l ≤ N) (S : ℕ+)
    (hS : l * p ≤ (S : ℕ)) {j : ℕ} (hj : j < l * p) :
    LetterFree S (coeff j (gammaPair (ω.compose R))) := by
  apply letterFree_of_mem_lowFree
  unfold gammaPair
  rw [coeff_mul]
  refine Subfield.sum_mem _ fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact Subfield.mul_mem _
    (letterFree_mem_lowFree (letterFree_strip_inputs hω hp hf hR hspR hRrow hl hlN S hS
      (by omega)).2)
    (letterFree_mem_lowFree (letterFree_strip_inputs hω hp hf hR hspR hRrow hl hlN S hS
      (by omega)).1)

/-- **The coefficients of an inverse series with constant term one stay free of `h_S`.** -/
theorem letterFree_inv_coeff {S : ℕ+} {G : LambdaField⟦X⟧} (h0 : constantCoeff G = 1) {T : ℕ}
    (hG : ∀ j, j < T → LetterFree S (coeff j G)) : ∀ n, n < T → LetterFree S (coeff n G⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    apply letterFree_of_mem_lowFree
    rw [PowerSeries.coeff_inv]
    split_ifs with h
    · rw [h0]; simp only [inv_one]; exact Subfield.one_mem _
    · rw [h0, inv_one]
      refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.one_mem _))
        (Subfield.sum_mem _ fun x hx => ?_)
      have hx'' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_cases hlt : x.2 < n
      · rw [if_pos hlt]
        exact Subfield.mul_mem _ (letterFree_mem_lowFree (hG x.1 (by omega)))
          (letterFree_mem_lowFree (ih x.2 hlt (by omega)))
      · rw [if_neg hlt]; exact Subfield.zero_mem _

/-- **The coefficients of `b_x = [W x]_{≤ w}` are free of `h_S`**, for `W ≡ 𝓗 Γ` through degree
`w < S`, `Γ` free below `w + 1` and `x` free. -/
theorem letterFree_bSeries {S : ℕ+} {Γ W : LambdaField⟦X⟧} {w T : ℕ}
    (x : Fin (w + 1) → LambdaField) (hΓ : ∀ j, j < T → LetterFree S (coeff j Γ)) (hwT : w < T)
    (hwS : w < (S : ℕ)) (hW : ∀ n, n ≤ w → coeff n W = coeff n (jtSeries * Γ))
    (hx : ∀ j, LetterFree S (x j)) (i : ℕ) :
    LetterFree S (coeff i (Compensation.bSeries W w x)) := by
  apply letterFree_of_mem_lowFree
  unfold Compensation.bSeries
  rw [coeff_mk]
  split_ifs with hi
  · rw [coeff_mul]
    refine Subfield.sum_mem _ fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    refine Subfield.mul_mem _ ?_ ?_
    · rw [hW y.1 (by omega), coeff_mul]
      refine Subfield.sum_mem _ fun z hz => ?_
      have hz' := Finset.HasAntidiagonal.mem_antidiagonal.1 hz
      exact Subfield.mul_mem _
        (letterFree_mem_lowFree (letterFree_coeff_jt S (by omega)))
        (letterFree_mem_lowFree (hΓ z.2 (by omega)))
    · simp only [ofVec, coeff_mk]
      split_ifs with h'
      · exact letterFree_mem_lowFree (hx _)
      · exact Subfield.zero_mem _
  · exact Subfield.zero_mem _

/-- **The strip driver `𝓗 f°`, `f° = z^{ap} b_x / (𝓗 Γ)`, is free of `h_S` below `S`**, given the
freeness of `Γ` below `T` and `k < a p + T`. -/
theorem letterFree_strip_driver {S : ℕ+} {Γ W : LambdaField⟦X⟧} {w a p T : ℕ}
    (x : Fin (w + 1) → LambdaField) (h0 : constantCoeff Γ = 1)
    (hΓ : ∀ j, j < T → LetterFree S (coeff j Γ)) (hwT : w < T) (hwS : w < (S : ℕ))
    (hW : ∀ n, n ≤ w → coeff n W = coeff n (jtSeries * Γ)) (hx : ∀ j, LetterFree S (x j))
    {k : ℕ} (hkT : k < a * p + T) :
    LetterFree S (coeff k (jtSeries * Compensation.fcirc (jtSeries * Γ) W w a p x)) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have e : jtSeries * Compensation.fcirc (jtSeries * Γ) W w a p x =
      X ^ (a * p) * (Compensation.bSeries W w x * Γ⁻¹) := by
    unfold Compensation.fcirc
    rw [PowerSeries.mul_inv_rev]
    calc jtSeries * (X ^ (a * p) * Compensation.bSeries W w x * (Γ⁻¹ * jtSeries⁻¹))
        = X ^ (a * p) * (Compensation.bSeries W w x * Γ⁻¹) * (jtSeries * jtSeries⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ hH0, mul_one]
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · apply letterFree_of_mem_lowFree
    rw [coeff_mul]
    refine Subfield.sum_mem _ fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    exact Subfield.mul_mem _
      (letterFree_mem_lowFree (letterFree_bSeries x hΓ hwT hwS hW hx y.1))
      (letterFree_mem_lowFree (letterFree_inv_coeff h0 hΓ y.2 (by omega)))
  · exact LetterFree.zero

/-- **The strip driver of a row strip is free of `h_S` below `S`**, for `l p ≤ S ≤ l p + p`,
`1 ≤ a`, `w = ω.width < p`, the row strip of span `N ≥ l ≥ 1`, `W ≡ 𝓗 Γ` through degree `w`
and `x` with free entries. -/
theorem letterFree_strip_driver_of_strip {ω : MarkedInner} {R : Diagram} {p N l a : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) (S : ℕ+) (hS1 : l * p ≤ (S : ℕ)) (hS2 : (S : ℕ) ≤ l * p + p)
    (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → LambdaField) (hx : ∀ j, LetterFree S (x j)) {k : ℕ}
    (hk : k < (S : ℕ)) :
    LetterFree S (coeff k (jtSeries * Compensation.fcirc (jtSeries * gammaPair (ω.compose R)) W
      ω.width a p x)) := by
  have hlp : p ≤ l * p := Nat.le_mul_of_pos_left p hl
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  exact letterFree_strip_driver x (constantCoeff_gammaPair _)
    (fun j hj => letterFree_gammaPair_below hω hp hf hR hspR hRrow hl hlN S hS1 hj)
    (T := l * p) (by omega) (by omega) hW hx (by omega)

/-- **`hD` for the strip driver, with the freeness discharged.**  Let `f = c h_S + r` be prime with
`c ≠ 0`, `S ∉ c.vars`, `S ∈ f.vars`, all letters of `c` below `S`, `S` in `[l p, l p + p]` and the
row strip `ω ∘ R` of span `N ≥ l ≥ 1`; `W ≡ 𝓗 Γ_E` through degree `w`, `x` with free entries, `1 ≤ a`.
If every variation of the driver `f° = z^{ap} b_x / (𝓗 Γ_E)` fixes `f / c` (the board condition
`D χ = 0`), there is `D : DerOn LambdaField` with `IsVariation D m jtSeries f°` and `FSmall f (D f)`. -/
theorem hD_of_strip {ω : MarkedInner} {R : Diagram} {p N l a : ℕ} {f c r : Lambda}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) {S : ℕ+} (hS1 : l * p ≤ (S : ℕ))
    (hS2 : (S : ℕ) ≤ l * p + p) (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → LambdaField) (hx : ∀ j, LetterFree S (x j))
    (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ f.vars) (hcv : ∀ u ∈ c.vars, (u : ℕ) < (S : ℕ)) (m : ℕ)
    (hχ : ∀ D : DerOn LambdaField, IsVariation D m jtSeries
        (Compensation.fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p x) →
      D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c) = 0) :
    ∃ D : DerOn LambdaField, IsVariation D m jtSeries
        (Compensation.fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p x) ∧
      FSmall f (D (algebraMap Lambda LambdaField f)) := by
  refine hD_of_variation hf hfe hc hcS hr hSf m _ ?_ (fun u hu _ =>
    letterFree_strip_driver_of_strip hω hp hf2 hR hspR hRrow hl hlN hwp S hS1 hS2 ha hW x hx
      (hcv u hu)) hχ
  unfold Compensation.fcirc
  have hap : a * p ≠ 0 := by
    have : 0 < p := by omega
    exact Nat.pos_iff_ne_zero.1 (Nat.mul_pos ha this)
  rw [map_mul, map_mul, map_pow, constantCoeff_X, zero_pow hap]
  simp

/-- **`hD` for the strip driver with the board condition discharged, for the window `m = a p + w`.**
`LH` is a padded inverse of span `m = a p + w` with `χ_{LH} = f / c` (`hχdef`),
`W ≡ 𝓗 Γ_E` through degree `w` (`hW`), `𝓗 · gOf m LH ≡ 𝓗 Γ_E` through degree `w` (`hG`, the cut of `LH`),
and `ρ_W(x) = 0` (`x ∈ R_0`).  Then `D χ_{LH} = ρ_W(x) = 0` for every variation
(`deriv_chi_of_low`), so `hD_of_strip` applies. -/
theorem hD_of_strip_board {ω : MarkedInner} {R : Diagram} {p N l a : ℕ} {f c r : Lambda}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) {S : ℕ+} (hS1 : l * p ≤ (S : ℕ))
    (hS2 : (S : ℕ) ≤ l * p + p) (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → LambdaField) (hx : ∀ j, LetterFree S (x j))
    (hρ : Operators.rhoRow ω.width W ⬝ᵥ x = 0)
    (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ f.vars) (hcv : ∀ u ∈ c.vars, (u : ℕ) < (S : ℕ)) {m : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (hm : m = a * p + ω.width)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    (hG : ∀ n, n ≤ ω.width →
      coeff n (jtSeries * gOf m jtSeries LH) = coeff n (jtSeries * gammaPair (ω.compose R))) :
    ∃ D : DerOn LambdaField, IsVariation D (m + 1) jtSeries
        (Compensation.fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p x) ∧
      FSmall f (D (algebraMap Lambda LambdaField f)) := by
  refine hD_of_strip hω hp hf2 hR hspR hRrow hl hlN hwp hS1 hS2 ha hW x hx hf hfe hc hcS hr hSf
    hcv (m + 1) (fun D hv => ?_)
  rw [← hχdef, deriv_chi_of_low hLH (constantCoeff_gammaPair _) x D hv hm hG]
  exact hρ

end SkewRestorationClock.Windows
