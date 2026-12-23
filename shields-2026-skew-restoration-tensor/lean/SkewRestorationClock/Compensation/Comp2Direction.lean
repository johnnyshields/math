/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Direction.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Operators.HeadAlgebra

/-!
# The direction `f°_{a,v}` and the coefficients that fix the source row monics

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:lifts`): "For `v ∈ R_0`, write `b_v = [W v]_{≤ w}`; its coefficient at `w`
is zero. ...  For a direction `f` starting at or after `p`, the derivative of the source row monic at
`j p + w` is `[z^{jp+w}] 𝓗 Γ_E f` ...  For the second this follows from the missing coefficient of
`b_v`."

`bSeries W w v` is `b_v`.  Its coefficient at `w` is `ρ(v)` (`coeff_bSeries_w`), zero for `v ∈ R_0`
(`coeff_bSeries_w_zero`).  For `0 < w < p`, `a ≥ 1` and every `j ≥ 1` the coefficient of
`z^{a p} b_v` at `j p + w` is zero (`coeff_shift_bSeries_zero`): `j p + w` is below `a p` for `j < a`,
at `a p + w` for `j = a`, and beyond the degree `a p + w - 1` of `z^{ap} b_v` otherwise.
`fcirc` is `f° = z^{ap} b_v / (𝓗 Γ_E)`: it satisfies `𝓗 Γ_E f° = z^{ap} b_v` (`mul_fcirc`) and vanishes
below `a p` (`coeff_fcirc_lt`).  Hence `[z^{jp+w}] 𝓗 Γ_E f° = 0` (`coeff_mul_fcirc_zero`), the
coefficient that gives the derivative of every row monic along `f°`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K]

/-- `b_v = [W v]_{≤ w}`. -/
noncomputable def bSeries (W : K⟦X⟧) (w : ℕ) (v : Fin (w + 1) → K) : K⟦X⟧ :=
  PowerSeries.mk fun n => if n ≤ w then coeff n (W * ofVec w v) else 0

theorem coeff_bSeries_of_gt (W : K⟦X⟧) (w : ℕ) (v : Fin (w + 1) → K) {n : ℕ} (h : w < n) :
    coeff n (bSeries W w v) = 0 := by
  simp [bSeries, coeff_mk, not_le.mpr h]

/-- `[z^w] W v = ρ(v)`. -/
theorem coeff_w_mul_ofVec (W : K⟦X⟧) (w : ℕ) (v : Fin (w + 1) → K) :
    coeff w (W * ofVec w v) = rhoRow w W ⬝ᵥ v := by
  rw [mul_comm, coeff_mul, dotProduct, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  rw [← Fin.sum_univ_eq_sum_range (fun i => coeff i (ofVec w v) * coeff (w - i) W) (w + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_ofVec_fin, rhoRow, mul_comm]

theorem coeff_bSeries_w (W : K⟦X⟧) (w : ℕ) (v : Fin (w + 1) → K) :
    coeff w (bSeries W w v) = rhoRow w W ⬝ᵥ v := by
  simp [bSeries, coeff_mk, coeff_w_mul_ofVec]

/-- **The missing coefficient of `b_v`.** -/
theorem coeff_bSeries_w_zero (W : K⟦X⟧) (w : ℕ) (v : Fin (w + 1) → K)
    (hv : rhoRow w W ⬝ᵥ v = 0) : coeff w (bSeries W w v) = 0 := by
  rw [coeff_bSeries_w, hv]

/-- **The coefficient of `z^{ap} b_v` at `j p + w` vanishes** for `v ∈ R_0`, `w < p`, `a, j ≥ 1`. -/
theorem coeff_shift_bSeries_zero (W : K⟦X⟧) {w p a j : ℕ} (hwp : w < p) (_hj : 1 ≤ j)
    (v : Fin (w + 1) → K) (hv : rhoRow w W ⬝ᵥ v = 0) :
    coeff (j * p + w) ((X : K⟦X⟧) ^ (a * p) * bSeries W w v) = 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · by_cases hja : j = a
    · subst hja
      have : j * p + w - j * p = w := by omega
      rw [this]; exact coeff_bSeries_w_zero W w v hv
    · apply coeff_bSeries_of_gt
      rcases lt_or_gt_of_ne hja with hlt | hgt
      · exfalso
        have : j * p + w < a * p := by nlinarith
        omega
      · have : a * p + p ≤ j * p := by nlinarith
        omega
  · rfl

/-- **The direction `f° = z^{ap} b_v / (𝓗 Γ_E)`.** -/
noncomputable def fcirc (HG : K⟦X⟧) (W : K⟦X⟧) (w a p : ℕ) (v : Fin (w + 1) → K) : K⟦X⟧ :=
  (X : K⟦X⟧) ^ (a * p) * bSeries W w v * HG⁻¹

theorem mul_fcirc {HG : K⟦X⟧} (h0 : constantCoeff HG ≠ 0) (W : K⟦X⟧) (w a p : ℕ)
    (v : Fin (w + 1) → K) :
    HG * fcirc HG W w a p v = (X : K⟦X⟧) ^ (a * p) * bSeries W w v := by
  unfold fcirc
  have := PowerSeries.mul_inv_cancel HG h0
  linear_combination ((X : K⟦X⟧) ^ (a * p) * bSeries W w v) * this

theorem coeff_fcirc_lt (HG W : K⟦X⟧) (w a p : ℕ) (v : Fin (w + 1) → K) {l : ℕ} (hl : l < a * p) :
    coeff l (fcirc HG W w a p v) = 0 := by
  unfold fcirc
  have h : (X : K⟦X⟧) ^ (a * p) ∣ (X : K⟦X⟧) ^ (a * p) * bSeries W w v * HG⁻¹ :=
    ⟨bSeries W w v * HG⁻¹, by ring⟩
  obtain ⟨q, hq⟩ := h
  rw [hq, coeff_X_pow_mul', if_neg (by omega)]

/-- **`[z^{jp+w}] 𝓗 Γ_E f° = 0`.**  The derivative of every source row monic along `f°` vanishes. -/
theorem coeff_mul_fcirc_zero {HG : K⟦X⟧} (h0 : constantCoeff HG ≠ 0) (W : K⟦X⟧) {w p a j : ℕ}
    (hwp : w < p) (hj : 1 ≤ j) (v : Fin (w + 1) → K) (hv : rhoRow w W ⬝ᵥ v = 0) :
    coeff (j * p + w) (HG * fcirc HG W w a p v) = 0 := by
  rw [mul_fcirc h0]
  exact coeff_shift_bSeries_zero W hwp hj v hv

/-- **The head of `f°` is `v`.**  If `𝓗 Γ_E ≡ W` through degree `w` (`Γ_E ≡ G` below `p`) and
`W(0) ≠ 0`, the coefficients of `f° = z^{ap} b_v / (𝓗 Γ_E)` at `a p + i`, `i ≤ w`, are those of `v`. -/
theorem coeff_fcirc_head {w : ℕ} {HG W : K⟦X⟧} (hHG : constantCoeff HG ≠ 0)
    (hW : ∀ n ≤ w, coeff n HG = coeff n W) (a p : ℕ) (v : Fin (w + 1) → K) (i : Fin (w + 1)) :
    coeff (a * p + (i : ℕ)) (fcirc HG W w a p v) = v i := by
  unfold fcirc
  rw [mul_assoc, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
  set e := bSeries W w v - ofVec w v * HG with he
  have hHGinv : HG * HG⁻¹ = 1 := PowerSeries.mul_inv_cancel HG hHG
  have hz : ∀ n ≤ w, coeff n e = 0 := by
    intro n hn
    have h1 : coeff n (W * ofVec w v) = coeff n (ofVec w v * HG) := by
      rw [mul_comm W, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [hW x.2 (by omega)]
    rw [he, map_sub, bSeries, coeff_mk, if_pos hn, h1, sub_self]
  have hdvd : (X : K⟦X⟧) ^ (w + 1) ∣ e := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm; exact hz m (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hb : bSeries W w v = ofVec w v * HG + (X : K⟦X⟧) ^ (w + 1) * q := by
    rw [← hq, he]; ring
  have : bSeries W w v * HG⁻¹ = ofVec w v + (X : K⟦X⟧) ^ (w + 1) * (q * HG⁻¹) := by
    rw [hb]; linear_combination (ofVec w v) * hHGinv
  rw [this, map_add, coeff_ofVec_fin, coeff_X_pow_mul', if_neg (by have := i.2; omega), add_zero]

end SkewRestorationClock.Compensation
