-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Kind.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Kind.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Kind.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.WaveCrossing
import SkewRibbonRecognition.Comparison.KindWaves
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# Homogeneity and the mate alias of the responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Its coherent degree makes
its `P` part constant and its `G` part proportional to `R_0`", and "Every nonreturned positive low
coordinate has its actual high mate and `∂_low F_n = ∂_high F_{n+1}`"), at the level of the
alphabet.

* `serDer_kindF_euler`: a derivation sending every letter `h_m` of the alphabet to itself (the
  coherent scaling of the numerator) sends a numerator response to zero and a denominator response
  to itself: coherent degree `0` and `1`.
* `serDer_kindF_alias`: two derivations moving the alphabet by the shifted letters `g`, the second
  displaced by `c` periods, move either response by `u^c`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Euler

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

theorem serDer_respSeries_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (δ : ℤ) : serDer d (respSeries h r δ) = respSeries h r δ := by
  ext n; rw [coeff_serDer, respSeries, coeff_mk, hE]

theorem serDer_leftRecord_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    serDer d (leftRecord h r s B₀ C₀ b) = 0 := by
  set D := fixedBlock h r B₀ C₀
  have hDv : D.map (serDer d) = D := by
    refine Matrix.ext fun b c' => ?_
    have := serDer_respSeries_euler d h hE r (B₀ b - C₀ c')
    simpa [D, fixedBlock] using this
  have hinv : D⁻¹.map (serDer d) = -D⁻¹ := by
    have := derivation_inv (serDer d) D hD
    simp only [derMatrix, hDv] at this
    have h2 : D⁻¹ * D * D⁻¹ = D⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
    rw [this, h2]
  have hρ : (fun c' => serDer d (respSeries h r (s - C₀ c'))) = fun c' => respSeries h r (s - C₀ c') :=
    funext fun c' => serDer_respSeries_euler d h hE r _
  have hvm : (fun b => serDer d (Matrix.vecMul (fun c' => respSeries h r (s - C₀ c')) D⁻¹ b))
      = Matrix.vecMul (fun c' => serDer d (respSeries h r (s - C₀ c'))) D⁻¹
        + Matrix.vecMul (fun c' => respSeries h r (s - C₀ c')) (D⁻¹.map (serDer d)) := by
    funext b
    simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
      map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have := congrFun hvm b
  simp only [hρ, hinv, Matrix.vecMul_neg, Pi.add_apply, Pi.neg_apply, add_neg_cancel] at this
  exact this

theorem serDer_thetaSeries_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (x : ℤ) :
    serDer d (thetaSeries h r s B₀ C₀ x) = thetaSeries h r s B₀ C₀ x := by
  unfold thetaSeries
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
    serDer_leftRecord_euler d h hE r s B₀ C₀ hD, serDer_respSeries_euler d h hE,
    mul_zero, add_zero]

theorem serDer_rowRecordAt_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    serDer d (rowRecordAt h r s B₀ C₀ β) = 0 := by
  classical
  unfold rowRecordAt
  by_cases hβ : ∃ b, B₀ b = β
  · rw [dif_pos hβ]; exact serDer_leftRecord_euler d h hE r s B₀ C₀ hD _
  · rw [dif_neg hβ]; exact map_zero _

theorem serDer_lambdaSeries_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : ℤ) :
    serDer d (lambdaSeries h r s B₀ C₀ b) = 0 := by
  unfold lambdaSeries
  split_ifs with hb
  · exact map_zero _
  · rw [serDer_X_pow_mul]
    unfold lambdaBase
    split_ifs
    · rw [Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero]
    · rw [serDer_rowRecordAt_euler d h hE r s B₀ C₀ hD, mul_zero]

/-- **Coherent degree of the responses.**  A derivation sending every letter of the alphabet to
itself annihilates a numerator response and fixes a denominator response. -/
theorem serDer_kindF_euler (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (κ : Bool) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (i : ℤ) :
    serDer d (kindF κ h r s δ B₀ C₀ i)
      = if κ then 0 else kindF κ h r s δ B₀ C₀ i := by
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG]
    exact serDer_thetaSeries_euler d h hE r s B₀ C₀ hD _
  · simp only [kindF, ite_true, ordinaryFP]
    exact serDer_lambdaSeries_euler d h hE r s B₀ C₀ hD _

end Euler

section Zero

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

theorem serDer_leftRecord_zero (d : Derivation ℚ K K) (h : ℤ → K) (hz : ∀ m, d (h m) = 0)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    serDer d (leftRecord h r s B₀ C₀ b) = 0 := by
  set D := fixedBlock h r B₀ C₀
  have hr : ∀ δ, serDer d (respSeries h r δ) = 0 := fun δ => by
    ext n; rw [coeff_serDer, respSeries, coeff_mk, hz]; simp
  have hDv : D.map (serDer d) = 0 := by
    refine Matrix.ext fun b c' => ?_
    simpa [D, fixedBlock] using hr (B₀ b - C₀ c')
  have hinv : D⁻¹.map (serDer d) = 0 := by
    have := derivation_inv (serDer d) D hD
    simp only [derMatrix, hDv] at this
    rw [this]; simp
  have hvm : (fun b => serDer d (Matrix.vecMul (fun c' => respSeries h r (s - C₀ c')) D⁻¹ b))
      = Matrix.vecMul (fun c' => serDer d (respSeries h r (s - C₀ c'))) D⁻¹
        + Matrix.vecMul (fun c' => respSeries h r (s - C₀ c')) (D⁻¹.map (serDer d)) := by
    funext b
    simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
      map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 := congrFun hvm b
  have h2 : (fun c' => serDer d (respSeries h r (s - C₀ c'))) = 0 := funext fun c' => hr _
  rw [h2, hinv] at h1
  simp only [Matrix.zero_vecMul, Matrix.vecMul_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h1
  exact h1

/-- **A derivation killing every letter of the alphabet kills every response.** -/
theorem serDer_kindF_zero (d : Derivation ℚ K K) (h : ℤ → K) (hz : ∀ m, d (h m) = 0)
    (κ : Bool) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (i : ℤ) :
    serDer d (kindF κ h r s δ B₀ C₀ i) = 0 := by
  have hr : ∀ δ, serDer d (respSeries h r δ) = 0 := fun δ => by
    ext n; rw [coeff_serDer, respSeries, coeff_mk, hz]; simp
  have hL := serDer_leftRecord_zero d h hz r s B₀ C₀ hD
  have hrow : ∀ β, serDer d (rowRecordAt h r s B₀ C₀ β) = 0 := fun β => by
    classical
    unfold rowRecordAt
    by_cases hβ : ∃ b, B₀ b = β
    · rw [dif_pos hβ]; exact hL _
    · rw [dif_neg hβ]; exact map_zero _
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG, thetaSeries]
    simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, hr, hL, mul_zero, zero_mul,
      add_zero, Finset.sum_const_zero, sub_zero]
  · simp only [kindF, ite_true, ordinaryFP, lambdaSeries]
    split_ifs
    · exact map_zero _
    · rw [serDer_X_pow_mul]
      unfold lambdaBase
      split_ifs
      · rw [Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero]
      · rw [hrow, mul_zero]

end Zero

section Alias

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

theorem serDer_rowRecordAt_alias (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    serDer d (rowRecordAt h r s B₀ C₀ β) = X ^ c * serDer d₀ (rowRecordAt h r s B₀ C₀ β) := by
  classical
  unfold rowRecordAt
  by_cases hβ : ∃ b, B₀ b = β
  · rw [dif_pos hβ]
    have := congrFun (serDer_leftRecord_wave d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD) hβ.choose
    simpa using this
  · rw [dif_neg hβ]; simp

theorem serDer_lambdaSeries_alias (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : ℤ) :
    serDer d (lambdaSeries h r s B₀ C₀ b) = X ^ c * serDer d₀ (lambdaSeries h r s B₀ C₀ b) := by
  unfold lambdaSeries
  split_ifs with hb
  · simp
  · rw [serDer_X_pow_mul, serDer_X_pow_mul]
    unfold lambdaBase
    split_ifs
    · simp
    · rw [serDer_rowRecordAt_alias d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD]
      ring

/-- **The mate alias of the responses.**  If a derivation `d` moves the alphabet by the letters `g`
shifted by `c r + i` and `d₀` moves it by `g` shifted by `i`, then `d` moves either response by
`u^c` times the variation under `d₀`.  The input satisfies the range hypothesis of the denominator
response. -/
theorem serDer_kindF_alias (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s δ : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (κ : Bool) (j : ℤ)
    (hj : κ = false → 0 ≤ j - δ) (hr : κ = false → ∀ b, B₀ b - (j - δ) - i < r)
    (hs : κ = false → s - (j - δ) - i < r) :
    serDer d (kindF κ h r s δ B₀ C₀ j) = X ^ c * serDer d₀ (kindF κ h r s δ B₀ C₀ j) := by
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG]
    exact serDer_thetaSeries_wave d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD _ (hs rfl) (hr rfl)
  · simp only [kindF, ite_true, ordinaryFP]
    exact serDer_lambdaSeries_alias d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD _

end Alias

end SkewRibbonRecognition.Comparison
