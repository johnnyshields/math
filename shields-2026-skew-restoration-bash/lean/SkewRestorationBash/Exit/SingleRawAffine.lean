/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The top overlap raw enters a repeated board affinely

The determinant of a board with rows `r` and columns `c` is the determinant of the matrix
`(h_{r i - c j})`.  When exactly one entry sits at the difference `k` and no entry exceeds it,
the determinant is affine in the raw `h_k` with the cofactor of that entry as coefficient, and
involves no raw above `h_k`.  Separately, a polynomial in the weighted generators that is
homogeneous of weight `j` and has weighted degree below `j` vanishes.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

/-- The board matrix of rows `r` and columns `c` in the raws `h`. -/
def rawMatrix {R : Type*} (h : ℤ → R) {m : ℕ} (r c : Fin m → ℤ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => h (r i - c j)

/-- A unique entry at difference `k` makes the determinant affine in `h_k`. -/
theorem det_rawMatrix_update {R : Type*} [CommRing R] (h : ℤ → R) {m : ℕ} (r c : Fin m → ℤ)
    (k : ℤ) (i₀ j₀ : Fin m) (huniq : ∀ i j, r i - c j = k ↔ (i = i₀ ∧ j = j₀)) (t : R) :
    (rawMatrix (Function.update h k t) r c).det =
      (rawMatrix (Function.update h k 0) r c).det +
        t * (rawMatrix (Function.update h k 0) r c).adjugate j₀ i₀ := by
  set M := rawMatrix (Function.update h k 0) r c with hM
  have hrow : rawMatrix (Function.update h k t) r c =
      M.updateRow i₀ (M i₀ + t • Pi.single j₀ 1) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = j₀
      · subst hj
        have := (huniq i j).mpr ⟨rfl, rfl⟩
        simp [rawMatrix, hM, this]
      · have hne : r i - c j ≠ k := fun h' => hj ((huniq i j).mp h').2
        simp [rawMatrix, hM, hne, hj]
    · have hne : r i - c j ≠ k := fun h' => hi ((huniq i j).mp h').1
      simp [rawMatrix, hM, hne, hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    ← Matrix.adjugate_apply]

/-- No raw above the top difference enters the determinant. -/
theorem det_rawMatrix_eq_of_agree {R : Type*} [CommRing R] (h h' : ℤ → R) {m : ℕ}
    (r c : Fin m → ℤ) (k : ℤ) (hmax : ∀ i j, r i - c j ≤ k) (hagree : ∀ d ≤ k, h d = h' d) :
    (rawMatrix h r c).det = (rawMatrix h' r c).det := by
  congr 1
  ext i j
  exact hagree _ (hmax i j)

/-- The repeated-row shape: every row is at most `k`, every column is nonnegative, with exactly
one row at `k` and exactly one column at `0`.  Then the entry at `k` is unique and the determinant
is affine in `h_k`. -/
theorem det_rawMatrix_top_affine {R : Type*} [CommRing R] (h : ℤ → R) {m : ℕ}
    (r c : Fin m → ℤ) (k : ℤ) (hr : ∀ i, r i ≤ k) (hc : ∀ j, 0 ≤ c j)
    (i₀ j₀ : Fin m) (hi₀ : r i₀ = k) (hj₀ : c j₀ = 0)
    (hri : ∀ i, r i = k → i = i₀) (hcj : ∀ j, c j = 0 → j = j₀) (t : R) :
    (rawMatrix (Function.update h k t) r c).det =
      (rawMatrix (Function.update h k 0) r c).det +
        t * (rawMatrix (Function.update h k 0) r c).adjugate j₀ i₀ := by
  refine det_rawMatrix_update h r c k i₀ j₀ (fun i j => ⟨fun hd => ?_, ?_⟩) t
  · have h1 := hr i
    have h2 := hc j
    exact ⟨hri i (by omega), hcj j (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    omega

/-- A polynomial homogeneous of weight `j` whose monomials all have weight below `j` is zero. -/
theorem weight_separation {σ K : Type*} [CommSemiring K] (w : σ → ℕ) {j : ℕ}
    {P : MvPolynomial σ K} (hP : MvPolynomial.IsWeightedHomogeneous w P j)
    (hlow : ∀ d ∈ P.support, Finsupp.weight w d < j) : P = 0 := by
  ext d
  by_cases hd : P.coeff d = 0
  · simpa using hd
  · exfalso
    have hs : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hd
    have h1 : Finsupp.weight w d = j := hP hd
    have h2 := hlow d hs
    omega

end PeriodBand

end SkewRestorationBash
