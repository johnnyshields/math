/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinDirection.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2HeadDlog
import SkewRestorationClock.Windows.BordersWinStripChi
import SkewRestorationClock.Windows.BordersWinLocDer
import SkewRestorationClock.Windows.BordersWinStripFree

/-!
# Directions of the free-action lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the direction `(D, f)` of `Compensation.Direction` with head `x` at the window
`a0`: `D` a local derivation of `Frac Λ` varying `𝓗` along `f`, fixing the monic of the prime up to
`FSmall`, with `f = z^{a0} x + O(z^{a0+w+1})`.

* `direction_of_varDer`: for `D = varDer (m + 1) g`, the data of `Direction`, from the regularity
  at the prime of `[z^k](𝓗 g)`, `0 < k ≤ m`, and `D χ = 0` (`χ = f / ∂_S f`, the monic of the prime).
* `direction_of_window` (a board with `m = a0 + w`, e.g. a cell, `a0 = p`, or the mate board of a
  strip, `a0 = a p`): the driver `f = z^{a0} x`, `x ∈ Λ^{w+1}`; `D χ = ρ(x)`.
* `direction_of_strip` (a row strip, any `m ≥ a p + w`): the driver
  `f° = z^{ap} b_x / (𝓗 Γ_E)` with head `x` (`𝓗 Γ_E ≡ W` through degree `w`); the board
  condition `D χ = 0` is the hypothesis `hχ`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Compensation PowerSeries

/-- **A direction from a variation with regular coefficients.**  Let `f = c h_S + r` be prime and
`g` a series with `g(0) = 0`, vanishing below `a0` with head `x`.  If `[z^k](𝓗 g)` is integral at `f`
for `0 < k ≤ m`, and every variation of `g` through degree `m + 1` fixes `f / c`, then
`varDer (m + 1) g` is a `Direction` at `m`. -/
theorem direction_of_varDer {f c r : Lambda} (hf : Prime f) {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hS : S ∈ f.vars) {w : ℕ} (m a0 : ℕ) (x : Fin (w + 1) → LambdaField) (g : LambdaField⟦X⟧)
    (hg0 : constantCoeff g = 0) (hlow : ∀ l, l < a0 → coeff l g = 0)
    (hhead : ∀ i : Fin (w + 1), coeff (a0 + (i : ℕ)) g = x i)
    (hloc : ∀ k, 0 < k → k ≤ m → FLoc f (coeff k (jtSeries * g)))
    (hχ : ∀ D : DerOn LambdaField, IsVariation D (m + 1) jtSeries g →
      D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c) = 0) :
    ∃ D : DerOn LambdaField, Direction f m a0 x D g := by
  have hd : MvPolynomial.pderiv S f = c := by
    rw [hfe, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS, MvPolynomial.pderiv_eq_zero_of_notMem_vars hr]
    simp
  have hcn : c ∉ Ideal.span {f} := not_dvd_of_free hS hcS hc
  have hV := isVariation_varDer (m + 1) g hg0
  have hL : LocDer f (varDer (m + 1) g) :=
    locDer_varDer hf (m + 1) g (fun k hk hkm => hloc k hk (by omega))
  refine ⟨varDer (m + 1) g, hL, ?_, fun n hn => hV n (by omega), hlow, hhead⟩
  refine fsmall_deriv_of_chi_zero hf (S := S) (by rw [hd]; exact hcn) _ ?_ ?_
  · rw [hd]; exact hχ _ hV
  · rw [hd]; exact hL c

/-- The coefficients of `𝓗` are integral at every prime. -/
theorem floc_coeff_jt {f : Lambda} (hf : Prime f) (k : ℕ) : FLoc f (coeff k jtSeries) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]; exact FLoc.one hf
  · lift k to ℕ+ using h
    simpa [jtSeries, coeff_mk, hh_pnat] using FLoc.algebraMap' hf (MvPolynomial.X k)

/-- A product of series with integral coefficients has integral coefficients. -/
theorem floc_coeff_mul {f : Lambda} (hf : Prime f) {A B : LambdaField⟦X⟧}
    (hA : ∀ i, FLoc f (coeff i A)) (hB : ∀ i, FLoc f (coeff i B)) (k : ℕ) :
    FLoc f (coeff k (A * B)) := by
  rw [coeff_mul]
  exact Subring.sum_mem (Sloc hf) fun y _ => FLoc.mul hf (hA _) (hB _)

/-- **The window direction.**  For a board `LH` of span `m = a0 + w` with terminal value
`χ = f / c` and `ρ(x) = 0`, where `ρ = rhoRow w W` for a series `W` agreeing with
`𝓗 · gOf m LH` through degree `w`, the driver `z^{a0} x` (`x ∈ Λ^{w+1}`) is a `Direction` at `m`
with head `x`.  For a cell `a0 = p`; for the mate board of a strip `a0 = a p`. -/
theorem direction_of_window {f c r : Lambda} (hf : Prime f) {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hS : S ∈ f.vars) {m a0 w : ℕ} (hm : m = a0 + w) (ha0 : 1 ≤ a0)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    {W : LambdaField⟦X⟧}
    (hWb : ∀ n, n ≤ w → coeff n W = coeff n (jtSeries * gOf m jtSeries LH))
    (x : Fin (w + 1) → Lambda) (hρ : rhoRow w W ⬝ᵥ lamVec x = 0) :
    ∃ D : DerOn LambdaField, Direction f m a0 (lamVec x) D
      ((X : LambdaField⟦X⟧) ^ a0 * ofVec w (lamVec x)) := by
  have hgl : ∀ i, FLoc f (coeff i ((X : LambdaField⟦X⟧) ^ a0 * ofVec w (lamVec x))) := by
    intro i
    rw [coeff_X_pow_mul']
    split_ifs with h1
    · simp only [ofVec, coeff_mk]
      split_ifs with h2
      · exact FLoc.algebraMap' hf _
      · exact FLoc.zero hf
    · exact FLoc.zero hf
  refine direction_of_varDer hf hfe hc hcS hr hS m a0 (lamVec x) _ ?_ ?_ ?_
    (fun k _ _ => floc_coeff_mul hf (floc_coeff_jt hf) hgl k) ?_
  · rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul]
  · intro l hl
    rw [coeff_X_pow_mul', if_neg (by omega)]
  · intro i
    rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
    simp only [ofVec, coeff_mk, lamVec, dif_pos i.2]
  · intro D hv
    rw [← hχdef, deriv_chi_of_variation hLH D _ hv]
    have e : gOf m jtSeries LH * (jtSeries * ((X : LambdaField⟦X⟧) ^ a0 * ofVec w (lamVec x))) =
        (X : LambdaField⟦X⟧) ^ a0 * ((jtSeries * gOf m jtSeries LH) * ofVec w (lamVec x)) := by
      ring
    have hr' : rhoRow w (jtSeries * gOf m jtSeries LH) = rhoRow w W :=
      funext fun j => (hWb _ (by omega)).symm
    rw [e, coeff_X_pow_mul', if_pos (by omega), show m - a0 = w by omega,
      coeff_w_mul_ofVec, hr']
    exact hρ

/-- **The coefficients of an inverse series with constant term one stay integral at the prime.** -/
theorem floc_inv_coeff {f : Lambda} (hf : Prime f) {G : LambdaField⟦X⟧}
    (h0 : constantCoeff G = 1) {T : ℕ} (hG : ∀ j, j < T → FLoc f (coeff j G)) :
    ∀ n, n < T → FLoc f (coeff n G⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [PowerSeries.coeff_inv]
    split_ifs with h
    · rw [h0]; simp only [inv_one]; exact FLoc.one hf
    · rw [h0, inv_one]
      refine Subring.mul_mem (Sloc hf) (Subring.neg_mem (Sloc hf) (FLoc.one hf))
        (Subring.sum_mem (Sloc hf) fun y hy => ?_)
      have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
      by_cases hlt : y.2 < n
      · rw [if_pos hlt]
        exact FLoc.mul hf (hG y.1 (by omega)) (ih y.2 hlt (by omega))
      · rw [if_neg hlt]; exact FLoc.zero hf

/-- **The coefficients of `b_x = [W x]_{≤ w}` are integral at the prime**, for `W ≡ 𝓗 Γ` through
degree `w`, `Γ` integral below `w + 1` and `x` integral. -/
theorem floc_bSeries {f : Lambda} (hf : Prime f) {Γ W : LambdaField⟦X⟧} {w T : ℕ}
    (x : Fin (w + 1) → LambdaField) (hΓ : ∀ j, j < T → FLoc f (coeff j Γ)) (hwT : w < T)
    (hW : ∀ n, n ≤ w → coeff n W = coeff n (jtSeries * Γ))
    (hx : ∀ j, FLoc f (x j)) (i : ℕ) : FLoc f (coeff i (bSeries W w x)) := by
  unfold bSeries
  rw [coeff_mk]
  split_ifs with hi
  · rw [coeff_mul]
    refine Subring.sum_mem (Sloc hf) fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    refine FLoc.mul hf ?_ ?_
    · rw [hW y.1 (by omega), coeff_mul]
      refine Subring.sum_mem (Sloc hf) fun z hz => ?_
      have hz' := Finset.HasAntidiagonal.mem_antidiagonal.1 hz
      exact FLoc.mul hf (floc_coeff_jt hf _) (hΓ z.2 (by omega))
    · simp only [ofVec, coeff_mk]
      split_ifs with h'
      · exact hx _
      · exact FLoc.zero hf
  · exact FLoc.zero hf

/-- **The strip driver `𝓗 f°` is integral at the prime below `a p + T`**, given integrality of `Γ`
below `T`. -/
theorem floc_strip_driver {f : Lambda} (hf : Prime f) {Γ W : LambdaField⟦X⟧} {w a p T : ℕ}
    (x : Fin (w + 1) → LambdaField) (h0 : constantCoeff Γ = 1)
    (hΓ : ∀ j, j < T → FLoc f (coeff j Γ)) (hwT : w < T)
    (hW : ∀ n, n ≤ w → coeff n W = coeff n (jtSeries * Γ)) (hx : ∀ j, FLoc f (x j))
    {k : ℕ} (hkT : k < a * p + T) :
    FLoc f (coeff k (jtSeries * fcirc (jtSeries * Γ) W w a p x)) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have e : jtSeries * fcirc (jtSeries * Γ) W w a p x =
      X ^ (a * p) * (bSeries W w x * Γ⁻¹) := by
    unfold fcirc
    rw [PowerSeries.mul_inv_rev]
    calc jtSeries * (X ^ (a * p) * bSeries W w x * (Γ⁻¹ * jtSeries⁻¹))
        = X ^ (a * p) * (bSeries W w x * Γ⁻¹) * (jtSeries * jtSeries⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ hH0, mul_one]
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mul]
    refine Subring.sum_mem (Sloc hf) fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    exact FLoc.mul hf (floc_bSeries hf x hΓ hwT hW hx y.1)
      (floc_inv_coeff hf h0 hΓ y.2 (by omega))
  · exact FLoc.zero hf

/-- **The strip direction.**  For the row strip `ω ∘ R` (span `N ≥ l ≥ 1`), `S ≥ l p`,
`1 ≤ a`, `W ≡ 𝓗 Γ_E` through degree `w < p`, and `x ∈ Λ^{w+1}`, the driver
`f° = z^{ap} b_x / (𝓗 Γ_E)` has head `x` and is a `Direction` at `m` (`a p + w ≤ m`), provided

* `hhigh`: `[z^k](𝓗 f°)` is integral at `f` for `a p + l p ≤ k ≤ m` (vacuous for `m < a p + l p`;
  below this bound it is proved from the cuts);
* `hχ`: every variation of `f°` through degree `m + 1` fixes `f / c` (the board condition
  `D χ = 0`; `deriv_chi_of_topBand` reduces it to `TopBand`). -/
theorem direction_of_strip {ω : MarkedInner} {R : Diagram} {p N l a : ℕ} {f c r : Lambda}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) {S : ℕ+} (hS1 : l * p ≤ (S : ℕ))
    (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → Lambda)
    (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ f.vars) (m : ℕ)
    (hhigh : ∀ k, a * p + l * p ≤ k → k ≤ m → FLoc f (coeff k (jtSeries *
      fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p (lamVec x))))
    (hχ : ∀ D : DerOn LambdaField, IsVariation D (m + 1) jtSeries
        (fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p (lamVec x)) →
      D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c) = 0) :
    ∃ D : DerOn LambdaField, Direction f m (a * p) (lamVec x) D
      (fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p (lamVec x)) := by
  have hap : a * p ≠ 0 := by
    have : 0 < p := by omega
    exact Nat.pos_iff_ne_zero.1 (Nat.mul_pos ha this)
  have hH0 : constantCoeff (jtSeries * gammaPair (ω.compose R)) ≠ 0 := by
    rw [map_mul, constantCoeff_jtSeries, constantCoeff_gammaPair]
    simp
  refine direction_of_varDer hf hfe hc hcS hr hSf m (a * p) (lamVec x) _ ?_
    (fun l' hl' => coeff_fcirc_lt _ _ _ _ _ _ hl')
    (fun i => coeff_fcirc_head hH0 (fun n hn => (hW n hn).symm) a p _ i)
    (fun k _ hk => ?_) hχ
  · unfold fcirc
    rw [map_mul, map_mul, map_pow, constantCoeff_X, zero_pow hap]
    simp
  · by_cases hkl : k < a * p + l * p
    · refine floc_strip_driver hf (T := l * p) (lamVec x) (constantCoeff_gammaPair _)
        (fun j hj => floc_of_letterFree hSf
          (letterFree_gammaPair_below hω hp hf2 hR hspR hRrow hl hlN S hS1 hj))
        (by have := Nat.le_mul_of_pos_left p hl; omega) hW
        (fun j => FLoc.algebraMap' hf _) hkl
    · exact hhigh k (by omega) hk

end SkewRestorationClock.Windows
