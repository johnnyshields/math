/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotFixed
import SkewRestorationBash.Exit.MultipleWindowOfCuts

/-!
# The pivot column of a profile with two square cuts is a constant of the low-letter spectators

Let `(r, s, B)` be an embedded profile with both inverse laws and square cuts at `a` and at `a + d`.
For a pivot row `p` and an output position `n`, both in the window `[a, a + d)`, the product of the
raw Toeplitz matrix with the `p`-th column of the embedded negative inverse at `n` is read off the
local block of the window, whose entries are raw letters of index below `d`.  Every derivation that
kills these letters therefore kills the value.  This is the scalar `ν` of the boundary module.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

namespace Rational

/-- The local block of raw letters: entries of the `d`-th raw Toeplitz matrix are constants of every
derivation that kills the letters of index below `d`. -/
theorem raw_matrix_fixed {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {d : ℕ}
    (hraw : ∀ k, k < d → δ (residuePhysicalLetters c k) = 0) :
    Fixed δ (residuePhysicalRawMatrix c d) := by
  intro i j
  unfold residuePhysicalRawMatrix
  rw [Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h]; exact hraw _ (by have := i.isLt; omega)
  · rw [ite_eq_right h]; exact hδ.zero

/-- The embedded negative inverse of a block of constants consists of constants. -/
theorem embedded_inverse_fixed {K : Type*} [Field K] {δ : K → K} (hδ : IsDer δ) {d : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] (rr ss : J ↪ Fin d) (Bc : Matrix J J K)
    (hB : Fixed δ Bc) : Fixed δ (embeddedNegativeInverse rr ss Bc) := by
  unfold embeddedNegativeInverse
  have hsel : ∀ (e : J ↪ Fin d), Fixed δ ((1 : Matrix (Fin d) (Fin d) K).submatrix e id) :=
    fun e i j => Fixed.one hδ _ _
  refine Fixed.neg hδ (Fixed.mul hδ (Fixed.mul hδ ?_ hB) ?_)
  · intro i j; exact Fixed.one hδ _ _
  · exact hsel rr

/-- The local block computation: product of the raw block with a column of its own embedded
inverse. -/
theorem local_block_product_fixed {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {d : ℕ}
    (hraw : ∀ k, k < d → δ (residuePhysicalLetters c k) = 0)
    {J : Type*} [Fintype J] [DecidableEq J] (rr ss : J ↪ Fin d) (Bc : Matrix J J (OtherField c.top))
    (h1 : (residuePhysicalRawMatrix c d).submatrix rr ss * Bc = 1)
    (h2 : Bc * (residuePhysicalRawMatrix c d).submatrix rr ss = 1) (pl nl : Fin d) :
    δ ((residuePhysicalRawMatrix c d *ᵥ
      (embeddedNegativeInverse rr ss Bc *ᵥ Pi.single pl (1 : OtherField c.top))) nl) = 0 := by
  have hFA : Fixed δ ((residuePhysicalRawMatrix c d).submatrix rr ss) :=
    fun i j => raw_matrix_fixed c hδ hraw _ _
  have hFB := Fixed.inverse hδ h1 h2 hFA
  have hFP := embedded_inverse_fixed hδ rr ss Bc hFB
  refine Fixed.mulVec hδ (raw_matrix_fixed c hδ hraw) (fun j => ?_) nl
  rw [Matrix.mulVec_single_one]
  exact hFP j pl

/-- **The pivot-column product at a window position is a constant.** -/
theorem window_pivot_product_fixed {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {N a d : ℕ} (hd : a + d ≤ N)
    {I : Type*} [Fintype I] [DecidableEq I] (r s : I ↪ Fin N) (B : Matrix I I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix r s * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix r s = 1)
    (hL : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) a)
    (hR : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) (a + d))
    (hraw : ∀ k, k < d → δ (residuePhysicalLetters c k) = 0)
    (p n : Fin N) (hpa : a ≤ p.val) (hpd : p.val < a + d) (han : a ≤ n.val)
    (hnd : n.val < a + d) :
    δ ((residuePhysicalRawMatrix c N *ᵥ
      (embeddedNegativeInverse r s B *ᵥ Pi.single p (1 : OtherField c.top))) n) = 0 := by
  classical
  let W := residueWindowOfCuts c r s B hAB hBA hd hL hR
  obtain ⟨h1, h2, h3⟩ := W.child_receipt
  -- the local vector
  let pl : Fin d := ⟨p.val - a, by omega⟩
  let nl : Fin d := ⟨n.val - a, by omega⟩
  have hstride : ∀ j : Fin d, (strideWindow hd j) = ⟨a + j.val, by have := j.isLt; omega⟩ :=
    fun j => rfl
  have hpl : strideWindow hd pl = p := by
    apply Fin.ext; change a + (p.val - a) = p.val; omega
  have hcut := residue_embedded_inverse_has_cut c r s B a hL hAB hBA
  let P := embeddedNegativeInverse r s B
  have hv : ∀ x : Fin N, (P *ᵥ Pi.single p (1 : OtherField c.top)) x = P x p := by
    intro x
    rw [Matrix.mulVec_single_one]
    rfl
  have hv0 : ∀ x : Fin N, x.val < a → (P *ᵥ Pi.single p (1 : OtherField c.top)) x = 0 := by
    intro x hx
    rw [hv]
    exact hcut x p hx hpa
  have hHn : ∀ x : Fin N, a + d ≤ x.val → residuePhysicalRawMatrix c N n x = 0 := by
    intro x hx
    rw [residuePhysicalRawMatrix_apply]
    rw [CornerGluing.hh_of_neg (by omega), map_zero]
  have hsum : (residuePhysicalRawMatrix c N *ᵥ (P *ᵥ Pi.single p (1 : OtherField c.top))) n =
      ∑ j : Fin d, residuePhysicalRawMatrix c N n (strideWindow hd j) *
        (P *ᵥ Pi.single p (1 : OtherField c.top)) (strideWindow hd j) := by
    rw [Matrix.mulVec, dotProduct]
    symm
    refine Fintype.sum_of_injective (strideWindow hd) ?_ _ _ ?_ (fun j => rfl)
    · intro i j hij
      apply Fin.ext
      have := congrArg Fin.val hij
      change a + i.val = a + j.val at this
      omega
    · intro x hx
      by_cases hxa : x.val < a
      · rw [hv0 x hxa, mul_zero]
      · have hxd : a + d ≤ x.val := by
          by_contra hcon
          exact hx ⟨⟨x.val - a, by omega⟩, Fin.ext (by change a + (x.val - a) = x.val; omega)⟩
        rw [hHn x hxd, zero_mul]
  have hloc : ∀ j : Fin d, residuePhysicalRawMatrix c N n (strideWindow hd j) =
      residuePhysicalRawMatrix c d nl j := by
    intro j
    rw [residuePhysicalRawMatrix_apply, residuePhysicalRawMatrix_apply]
    have e : ((n.val : ℤ) - ((strideWindow hd j).val : ℤ)) = ((nl.val : ℤ) - (j.val : ℤ)) := by
      change (n.val : ℤ) - ((a + j.val : ℕ) : ℤ) = (((n.val - a : ℕ)) : ℤ) - (j.val : ℤ)
      push_cast
      rw [Nat.cast_sub han]
      ring
    rw [e]
  have hvloc := fun j : Fin d => congrFun (congrFun h3 j) pl
  have key := local_block_product_fixed c hδ hraw _ _ W.childInverse h1 h2 pl nl
  rw [hsum]
  convert key using 2
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hloc j, hv, Matrix.mulVec_single_one]
  congr 1
  have hp2 : strideWindow W.fits pl = p := hpl
  have h4 := hvloc j
  simp only [Matrix.submatrix_apply] at h4
  rw [hp2] at h4
  exact h4

end Rational

end SkewRestorationBash
