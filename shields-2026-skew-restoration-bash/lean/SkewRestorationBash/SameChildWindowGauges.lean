/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildGauge

/-!
# Incoming native coframes on the true closed child window

A translated Toeplitz window reads the initial coefficients of its own
ambient coframe. Native factorization through the whole child span is
sufficient; no exterior or gap later in the original need be native.
-/

open scoped Matrix

namespace SkewRestorationBash

private theorem child_window_toeplitz {K : Type*} [CommRing K]
    {N start len : ℕ} (hw : start + len ≤ N) (a : ℕ → K) :
    (Shields.toeplitzLower a N).submatrix (strideWindow hw) (strideWindow hw) =
      Shields.toeplitzLower a len := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if start + j.val ≤ start + i.val then a (start + i.val - (start + j.val)) else 0) = _
  have hle : start + j.val ≤ start + i.val ↔ j.val ≤ i.val := by omega
  have hsub : start + i.val - (start + j.val) = i.val - j.val := by omega
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hsub]
  · rw [ite_eq_right (fun hh => h (hle.mp hh)), ite_eq_right h]

/-- The closed child window's gauge is determined by the initial coframe
coefficients through its own last coordinate, even when the offset in the
ambient response is arbitrarily large. -/
theorem native_prefix_gauge_on_whole_child {K : Type*} [CommRing K]
    {N start len : ℕ} (hw : start + len ≤ N) (G : (Matrix (Fin N) (Fin N) K)ˣ)
    (hlower : (↑G : Matrix (Fin N) (Fin N) K).IsLowerTriangular)
    (g gamma a : ℕ → K) (hG : (G : Matrix (Fin N) (Fin N) K) = Shields.toeplitzLower g N)
    (hgamma : gamma 0 = 1) (ha : a 0 = 1)
    (hprefix : ∀ k < len, g k = Shields.convCoeff gamma a k) :
    regularWindowGauge hw G hlower = toeplitzGaugeUnit len hgamma * toeplitzGaugeUnit len ha := by
  apply Units.ext
  change ((G : Matrix (Fin N) (Fin N) K).submatrix (strideWindow hw) (strideWindow hw)) =
    Shields.toeplitzLower gamma len * Shields.toeplitzLower a len
  rw [hG, child_window_toeplitz hw, Shields.toeplitzLower_mul]
  apply Matrix.ext
  intro i j
  by_cases hij : j.val ≤ i.val
  · simp only [Shields.toeplitzLower_apply, ite_eq_left hij]
    exact hprefix _ ((Nat.sub_le _ _).trans_lt i.isLt)
  · simp only [Shields.toeplitzLower_apply, ite_eq_right hij]

/-- In the actual auxiliary the complete native factorization already gives
its ambient gauge as a product. Restriction carries that same product to
the true closed child window without solving a second coframe there. -/
theorem native_factored_gauge_on_whole_child {K : Type*} [CommRing K]
    {N start len : ℕ} (hw : start + len ≤ N) (G : (Matrix (Fin N) (Fin N) K)ˣ)
    (hlower : (↑G : Matrix (Fin N) (Fin N) K).IsLowerTriangular)
    (gamma a : ℕ → K) (hgamma : gamma 0 = 1) (ha : a 0 = 1)
    (hG : G = toeplitzGaugeUnit N hgamma * toeplitzGaugeUnit N ha) :
    regularWindowGauge hw G hlower = toeplitzGaugeUnit len hgamma * toeplitzGaugeUnit len ha := by
  have h : (G : Matrix (Fin N) (Fin N) K) =
      Shields.toeplitzLower (Shields.convCoeff gamma a) N := by
    rw [hG, Units.val_mul]
    exact Shields.toeplitzLower_mul gamma a N
  exact native_prefix_gauge_on_whole_child hw G hlower (Shields.convCoeff gamma a)
    gamma a h hgamma ha (fun _ _ => rfl)

end SkewRestorationBash
