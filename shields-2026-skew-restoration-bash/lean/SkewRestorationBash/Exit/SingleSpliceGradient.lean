/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleSpliceProfile
import SkewRestorationBash.Exit.SingleSpliceCoframe

/-!
# Coframes of a splice read in decreasing order

A profile lists its flags in decreasing order, so the proper matrix of a splice `Q ⋆ B` has the
shifted rows of `B` first and the rows of `Q` last.  Its lower-left block is then zero, the
trailing block is the proper matrix of `Q`, and the leading block is that of `B`.
-/

namespace SkewRestorationBash

namespace SpliceCoframe

open Matrix SkewGluing SkewRibbonPeriod.Response

variable {F : Type*} [Field F]

/-- The trailing block of a block upper triangular solve is the solve against the trailing
block. -/
theorem inv_mulVec_block_right {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : M.det ≠ 0) (M₂ : Matrix (Fin q) (Fin q) F) (hM₂ : M₂.det ≠ 0) (b : Fin (p + q) → F)
    (hblk : ∀ i j, M (Fin.natAdd p i) (Fin.natAdd p j) = M₂ i j)
    (hz : ∀ (i : Fin q) (j : Fin p), M (Fin.natAdd p i) (Fin.castAdd q j) = 0) (i : Fin q) :
    (M⁻¹ *ᵥ b) (Fin.natAdd p i) = (M₂⁻¹ *ᵥ fun i => b (Fin.natAdd p i)) i := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hM₂u : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hM₂
  set y := M⁻¹ *ᵥ b with hy
  have hMy : M *ᵥ y = b := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
  have h1 : M₂ *ᵥ (fun i => y (Fin.natAdd p i)) = fun i => b (Fin.natAdd p i) := by
    funext i'
    have := congrFun hMy (Fin.natAdd p i')
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at this
    simp only [hz, hblk, zero_mul, Finset.sum_const_zero, zero_add] at this
    exact this
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₂u, Matrix.one_mulVec]

/-- The leading block of a block upper triangular left solve is the left solve against the
leading block. -/
theorem vecMul_inv_block_left {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : M.det ≠ 0) (M₁ : Matrix (Fin p) (Fin p) F) (hM₁ : M₁.det ≠ 0) (w : Fin (p + q) → F)
    (hblk : ∀ i j, M (Fin.castAdd q i) (Fin.castAdd q j) = M₁ i j)
    (hz : ∀ (i : Fin q) (j : Fin p), M (Fin.natAdd p i) (Fin.castAdd q j) = 0) (j : Fin p) :
    (w ᵥ* M⁻¹) (Fin.castAdd q j) = ((fun j => w (Fin.castAdd q j)) ᵥ* M₁⁻¹) j := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hM₁u : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁
  set v := w ᵥ* M⁻¹ with hv
  have hvM : v ᵥ* M = w := by
    rw [hv, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMu, Matrix.vecMul_one]
  have h1 : (fun i => v (Fin.castAdd q i)) ᵥ* M₁ = fun j => w (Fin.castAdd q j) := by
    funext j'
    have := congrFun hvM (Fin.castAdd q j')
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_add] at this
    simp only [hz, hblk, mul_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM₁u, Matrix.vecMul_one]

/-- Decreasing order: the forward coframe of a splice agrees with that of its trailing factor
`Q` through the degrees `≤ N`, where `N` is the seam. -/
theorem splice_forward_coframe_prefix' {p q : ℕ} (I₁ C₁ : Fin p → ℤ) (I₂ C₂ : Fin q → ℤ) (N : ℤ)
    (hκ : (jtMatrix (Fin.append (fun i => N + I₁ i) I₂)
      (Fin.append (fun j => N + C₁ j) C₂)).det ≠ 0)
    (hκ₂ : (jtMatrix I₂ C₂).det ≠ 0)
    (hz : ∀ i j, I₂ i - (N + C₁ j) < 0) (hC₁ : ∀ j, 0 < C₁ j) (k : ℕ) (hk : (k : ℤ) ≤ N) :
    (srcR (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)).coeff k =
      (srcR I₂ C₂).coeff k := by
  have hU : ∀ i, srcU (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)
      (Fin.natAdd p i) = srcU I₂ C₂ i := by
    intro i
    unfold srcU
    have hb : (fun i : Fin q => srcB (Fin.append (fun i => N + I₁ i) I₂) (Fin.natAdd p i)) =
        srcB I₂ := funext fun i => by simp [srcB]
    rw [← hb]
    refine inv_mulVec_block_right _ (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ)) _
      (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ₂))
      (srcB (Fin.append (fun i => N + I₁ i) I₂)) ?_ ?_ i
    · intro a b; simp [srcMat, jtMatrix]
    · intro a b; simp [srcMat, jtMatrix, hh_of_neg (hz a b)]
  unfold srcR
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Fin.sum_univ_add]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.append_left, Fin.append_right, hU]
  have : ∀ j : Fin p, (if k = (N + C₁ j).toNat then
      srcU (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)
        (Fin.castAdd q j) else 0) = 0 := fun j => by
    rw [if_neg]; have := hC₁ j; omega
  simp [this]

/-- Decreasing order: the reflected coframe of a splice agrees with that of its leading factor
`B` through the degrees `≤ dB`. -/
theorem splice_reflected_coframe_block' {p q : ℕ} (I₁ C₁ : Fin p → ℤ) (I₂ C₂ : Fin q → ℤ)
    (N dB : ℤ)
    (hκ : (jtMatrix (Fin.append (fun i => N + I₁ i) I₂)
      (Fin.append (fun j => N + C₁ j) C₂)).det ≠ 0)
    (hκ₁ : (jtMatrix I₁ C₁).det ≠ 0)
    (hz : ∀ i j, I₂ i - (N + C₁ j) < 0) (hI₂ : ∀ i, I₂ i < N) (k : ℕ) (hk : (k : ℤ) ≤ dB) :
    (srcL (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)
      (N + dB)).coeff k = (srcL I₁ C₁ dB).coeff k := by
  have hV : ∀ j, srcV (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂)
      (N + dB) (Fin.castAdd q j) = srcV I₁ C₁ dB j := by
    intro j
    unfold srcV
    have hw : (fun j : Fin p => srcW (Fin.append (fun j => N + C₁ j) C₂) (N + dB)
        (Fin.castAdd q j)) = srcW C₁ dB := funext fun j => by simp [srcW]
    rw [← hw]
    refine vecMul_inv_block_left _ (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ)) _
      (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ₁))
      (srcW (Fin.append (fun j => N + C₁ j) C₂) (N + dB)) ?_ ?_ j
    · intro a b; simp [srcMat, jtMatrix]
    · intro a b; simp [srcMat, jtMatrix, hh_of_neg (hz a b)]
  unfold srcL
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Fin.sum_univ_add]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.append_left, Fin.append_right, hV]
  have h1 : ∀ i : Fin q, (if k = (N + dB - I₂ i).toNat then
      srcV (Fin.append (fun i => N + I₁ i) I₂) (Fin.append (fun j => N + C₁ j) C₂) (N + dB)
        (Fin.natAdd p i) else 0) = 0 := fun i => by
    rw [if_neg]; have := hI₂ i; omega
  simp [h1]

/-- The leading block of a block upper triangular solve is the leading block's solve against the
source corrected by the coupling to the trailing block's solution. -/
theorem inv_mulVec_block_lead {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : M.det ≠ 0) (M₁ : Matrix (Fin p) (Fin p) F) (hM₁ : M₁.det ≠ 0)
    (X : Matrix (Fin p) (Fin q) F) (b : Fin (p + q) → F)
    (hblk : ∀ i j, M (Fin.castAdd q i) (Fin.castAdd q j) = M₁ i j)
    (hX : ∀ i j, M (Fin.castAdd q i) (Fin.natAdd p j) = X i j) (i : Fin p) :
    (M⁻¹ *ᵥ b) (Fin.castAdd q i) =
      (M₁⁻¹ *ᵥ ((fun i => b (Fin.castAdd q i)) -
        X *ᵥ fun j => (M⁻¹ *ᵥ b) (Fin.natAdd p j))) i := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hM₁u : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁
  set y := M⁻¹ *ᵥ b with hy
  have hMy : M *ᵥ y = b := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
  have h1 : M₁ *ᵥ (fun i => y (Fin.castAdd q i)) =
      (fun i => b (Fin.castAdd q i)) - X *ᵥ fun j => y (Fin.natAdd p j) := by
    funext i'
    have := congrFun hMy (Fin.castAdd q i')
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at this
    simp only [hblk, hX] at this
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    linear_combination this
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₁u, Matrix.one_mulVec]

end SpliceCoframe

end SkewRestorationBash

namespace SkewRestorationBash

open SkewCofactorIndependence SkewCoframeRigidity SkewGluing SkewRibbonPeriod.Response

theorem splice_proper_rows {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q) :
    (fun i : Fin (b + q) => (splice B Q hB hQ).row i.succ) =
      Fin.append (fun i : Fin b => Q.row 0 + B.row i.succ) (fun i : Fin q => Q.row i.succ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    change spliceRow B Q (Fin.castAdd q i).succ = _
    rw [spliceRow_top B Q _ (by simp)]
    rfl
  · simp only [Fin.append_right]
    change spliceRow B Q (Fin.natAdd b i).succ = _
    rw [spliceRow_bot B Q _ (by simp)]
    congr 2
    simp
    omega

theorem splice_proper_cols {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q) :
    (fun i : Fin (b + q) => (splice B Q hB hQ).col i.castSucc) =
      Fin.append (fun i : Fin b => Q.row 0 + B.col i.castSucc)
        (fun i : Fin q => Q.col i.castSucc) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    change spliceCol B Q (Fin.castAdd q i).castSucc = _
    rw [spliceCol_top B Q _ (by simp)]
    rfl
  · simp only [Fin.append_right]
    change spliceCol B Q (Fin.natAdd b i).castSucc = _
    rw [spliceCol_bot B Q _ (by simp)]
    congr 2
    simp

theorem coeff_mul_congr {L : Type*} [Field L] (A A' C C' : Polynomial L) (t : ℕ)
    (hA : ∀ i ≤ t, A.coeff i = A'.coeff i) (hC : ∀ j ≤ t, C.coeff j = C'.coeff j) :
    (A * C).coeff t = (A' * C').coeff t := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hC p.2 (by omega)]

theorem col_pos_of_norm {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (j : Fin n) :
    0 < D.col j.castSucc := by
  have := D.col_strictAnti (Fin.castSucc_lt_last j)
  rw [show D.col (Fin.last n) = 0 from hD] at this
  exact this

/-- The splice gradient: the derivative of the monic whole of `Q ⋆ B` at the raw `h_m` below the
top is the coefficient of the product of the forward coframe of `Q` and the reflected coframe of
`B`, for `t = N_Q + dB - m` at most the spans of both. -/
theorem splice_gradient {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (m : ℕ+) (hm : ((m : ℕ) : ℤ) ≤ Q.row 0 + B.row 0) (t : ℕ)
    (ht : (Q.row 0 + B.row 0 - ((m : ℕ) : ℤ)).toNat = t)
    (htQ : (t : ℤ) ≤ Q.row 0) (htB : (t : ℤ) ≤ B.row 0) :
    gradK m (profileMonicWhole P) =
      (profileForwardCoframe PQ * profileReflectedCoframe PB).coeff t := by
  have hP0 : P.xi 0 = Q.row 0 + B.row 0 := by rw [hxU]; exact splice_span B Q hB hQ
  have hPB0 : PB.xi 0 = B.row 0 := by rw [hxB]
  have hκ : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile P
  have hκQ : (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile PQ
  have hκB : (jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile PB
  rw [profile_monic_gradient P m (hP0 ▸ hm), hP0, ht]
  rw [profile_reflected_coframe_eq P, profile_reflected_coframe_eq PB]
  unfold profileForwardCoframe
  have hrQ : ∀ i : Fin q, Q.row i.succ < Q.row 0 := fun i => Q.row_strictAnti (Fin.succ_pos i)
  have hcB : ∀ j : Fin b, 0 < B.col j.castSucc := col_pos_of_norm B hB
  have hz : ∀ (i : Fin q) (j : Fin b), Q.row i.succ - (Q.row 0 + B.col j.castSucc) < 0 :=
    fun i j => by have := hrQ i; have := hcB j; omega
  rw [profile_proper_rows _ P hxU, profile_proper_cols _ P hzU, splice_proper_rows,
    splice_proper_cols] at hκ ⊢
  rw [hP0]
  rw [profile_proper_rows Q PQ hxQ, profile_proper_cols Q PQ hzQ] at hκQ ⊢
  rw [profile_proper_rows B PB hxB, profile_proper_cols B PB hzB] at hκB ⊢
  rw [hPB0]
  exact coeff_mul_congr _ _ _ _ t
    (fun i hi => SpliceCoframe.splice_forward_coframe_prefix' (fun i : Fin b => B.row i.succ)
      (fun j : Fin b => B.col j.castSucc) (fun i : Fin q => Q.row i.succ)
      (fun j : Fin q => Q.col j.castSucc) (Q.row 0) hκ hκQ hz hcB i (by omega))
    (fun j hj => SpliceCoframe.splice_reflected_coframe_block' (fun i : Fin b => B.row i.succ)
      (fun j : Fin b => B.col j.castSucc) (fun i : Fin q => Q.row i.succ)
      (fun j : Fin q => Q.col j.castSucc) (Q.row 0) (B.row 0) hκ hκB hz hrQ j (by omega))

end SkewRestorationBash
