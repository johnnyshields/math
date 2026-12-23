/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairWiring
import SkewRestorationBash.Exit.OneTailNormalizedColumn


/-!
# Uniqueness of the last component start, and the last column from the normalized one

The start of the last square component of a cap is unique.  If the normalized last column of a
matrix vanishes above row \(i\), its entry at row \(i\) equals the entry of the matrix itself:
the converse of `normalizedInverse_toeplitzGaugeUnit_last`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

namespace BlockCorner

/-- The start of the last square component is unique. -/
theorem ReaderStart.unique {D : Diagram} {w : ℕ} {A : OneTailActualCap D w}
    {c c' : Fin (w + 1)} (h : ReaderStart A c) (h' : ReaderStart A c') : c = c' := by
  by_contra hne
  have hv : c.val ≠ c'.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have h1 := h.balpos c'.val hlt (by omega)
    have h2 := h'.bal0
    omega
  · have h1 := h'.balpos c.val hgt (by omega)
    have h2 := h.bal0
    omega

end BlockCorner

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The converse of `normalizedInverse_toeplitzGaugeUnit_last`. -/
theorem normalizedInverse_toeplitzGaugeUnit_last_inv {a : ℕ → K} (ha : a 0 = 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1))
    (hN : ∀ b, b < i → normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P b (Fin.last n) = 0) :
    normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P i (Fin.last n) = P i (Fin.last n) := by
  set G := toeplitzGaugeUnit (n + 1) ha with hG
  have hlow : ∀ (f : ℕ → K) (i j : Fin (n + 1)), i < j → Shields.toeplitzLower f (n + 1) i j = 0 :=
    fun f i j h => by
      rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr h)]
  have hdiag : ∀ (f : ℕ → K) (i : Fin (n + 1)), Shields.toeplitzLower f (n + 1) i i = f 0 :=
    fun f i => by rw [Shields.toeplitzLower_apply, if_pos le_rfl, Nat.sub_self]
  have e1 : (↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * ((G⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := Units.mul_inv G
  have hPN : P = normalizedInverse G⁻¹ (normalizedInverse G P) := by
    unfold normalizedInverse
    rw [inv_inv]
    calc P = ((↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * ((G⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) * P *
          ((↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * ((G⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) := by rw [e1]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have key := normalizedInverse_last_column (G := G⁻¹)
    (fun i j h => hlow _ i j h)
    (fun i j h => by rw [inv_inv]; exact hlow a i j h)
    (fun i => (hdiag _ i).trans (Shields.recipCoeff_zero a))
    (fun i => by rw [inv_inv]; exact (hdiag a i).trans ha)
    (normalizedInverse G P) i hN
  rw [← hPN] at key
  exact key.symm

end SkewRestorationBash
