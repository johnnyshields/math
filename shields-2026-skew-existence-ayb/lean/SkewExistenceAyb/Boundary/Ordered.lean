/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization

/-!
# The identity before averaging on the two boards

Formalizes `shields-2026-skew-existence-ayb.tex`, `eq:ordered`: with
`D_k = ∑_{0<j<N} (H_W^{-1})_{jk} ∂_{h_j}` and `C = C_F`,
`D_k X(u,v) = [w^k] { C(u,w)(X(w,v) - X(u,v)) + C(w,v)(X(u,w) - X(u,v))
+ C(u,v)(X(v,w) - X(u,w)) + ∑_cyc X(u,v) X(v,w) }` for `0 ≤ k < N`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-- The right side of `eq:ordered` as a linear map of the column vector. -/
noncomputable def omegaMap (C X : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    (Fin (N + 1) → HField) →ₗ[HField] Matrix (Fin (N + 1)) (Fin (N + 1)) HField where
  toFun v := C * hk v * X + X * hk v * C + X * hk v * X + C * (mcol (X *ᵥ v))ᵀ
    - mcol (X *ᵥ v) * C - mcol (C *ᵥ v) * X + X * (mcol (X *ᵥ v))ᵀ - mcol (X *ᵥ v) * X
    - X * (mcol (Cᵀ *ᵥ v))ᵀ
  map_add' v w := by
    simp only [hk_add, mulVec_add, mcol_add, transpose_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c v := by
    simp only [hk_smul, mulVec_smul, mcol_smul, transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, RingHom.id_apply, smul_add, smul_sub]

/-- `Q_A e_N = 0`. -/
theorem qM_mulVec_eVec_top {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    qM hA hN *ᵥ eVec N N = 0 := by
  have hb : toep N (uS hA) *ᵥ eVec N N = eVec N N := by
    rw [eVec, toep_mulVec_vec]
    funext i
    have := i.isLt
    simp only [vec, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · rw [show i.val - N = 0 by omega, uS, PowerSeries.coeff_mk, uA_zero]
    · omega
    · omega
    · rfl
  have hL : lM hA hN *ᵥ eVec N N = 0 := by
    have := eVec_eq_single (Fin.last N)
    rw [Fin.val_last] at this
    rw [this, mulVec_single_one]
    funext y
    exact (isProperInv_lM hA hN).col_eq_zero (x := Fin.last N) (by simp) y
  rw [qM, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hb, hL, mulVec_zero, neg_zero]

/-- `H_W e_N = e_0`. -/
theorem hankelW_mulVec_top {w : PowerSeries HField} (hw : coeff 0 w = 1) :
    hankelW N w *ᵥ eVec N N = eVec N 0 := by
  have e : hankelW N w *ᵥ eVec N N = fun i => vec N (w * PowerSeries.X ^ N) i.rev := by
    rw [eVec, ← toep_mulVec_vec]
    rfl
  rw [e]
  funext i
  have := i.isLt
  simp only [eVec, vec, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, Fin.val_rev]
  split_ifs with h1 h2 h2
  · rw [show N + 1 - (i.val + 1) - N = 0 by omega, hw]
  · omega
  · omega
  · rfl

namespace Coequal

variable {F G : Diagram}

/-- `∂_{h_ℓ} X` as the right side at `H_W e_ℓ`. -/
theorem dM_xM (h : Coequal F G N) (ℓ : Fin (N + 1)) (hℓ : ℓ ≠ 0) :
    dM ⟨ℓ.val, Nat.pos_of_ne_zero fun e => hℓ (Fin.ext e)⟩ h.xM
      = omegaMap (cM h.left h.span_left) h.xM
          (hankelW N (wS h.left) *ᵥ eVec N ℓ.val) := by
  set L : ℕ+ := ⟨ℓ.val, Nat.pos_of_ne_zero fun e => hℓ (Fin.ext e)⟩ with hL
  have eL : ℓ.val = (L : ℕ) := rfl
  set w := wS h.left with hw
  have hw0 : PowerSeries.constantCoeff w ≠ 0 := constantCoeff_wS _
  set P := qM h.left h.span_left with hP
  set D := h.dQ with hD
  set X := h.xM with hX
  set C := cM h.left h.span_left with hC
  set Ps := qM (isConnectedSkew_rotate h.left) h.span_leftT with hPs
  set H := hankelW N w with hH
  set Hi := hankelInv N w with hHi
  set v := H *ᵥ eVec N ℓ.val with hv
  have hHHi : H * Hi = 1 := hankelW_mul_inv hw0
  have hDX : D = X * H := h.xM_mul_hankelW.symm
  have hPC : P = C * H := by
    rw [hC, cM, Matrix.mul_assoc, hH, hankelInv_mul hw0, Matrix.mul_one]
  have hPsC : Ps = Cᵀ * H := by
    rw [hC, ← cM_rotate h.left h.span_left h.span_leftT, cM, wS_rotate h.left, ← hw,
      Matrix.mul_assoc, hH, hankelInv_mul hw0, Matrix.mul_one]
  have hPe : P *ᵥ eVec N ℓ.val = vec N (qS h.left L) := by rw [eL, hP, qM_mulVec_eVec]
  have hPse : Ps *ᵥ eVec N ℓ.val = vec N (qS (isConnectedSkew_rotate h.left) L) := by
    rw [eL, hPs, qM_mulVec_eVec]
  -- the derivative of `H_W`
  have hdH : dM L H = H * (mcol (P *ᵥ eVec N ℓ.val) + mcol (Ps *ᵥ eVec N ℓ.val)) := by
    have e1 : dM L H = (dM L (toep N w)).submatrix Fin.rev id := rfl
    have e2 : H * (toep N (qS h.left L) + toep N (qS (isConnectedSkew_rotate h.left) L))
        = (toep N w * (toep N (qS h.left L)
            + toep N (qS (isConnectedSkew_rotate h.left) L))).submatrix Fin.rev id := rfl
    rw [hPe, hPse, mcol_vec, mcol_vec, e1, e2, dM_toep, Matrix.mul_add, toep_mul, toep_mul]
    have e : dS L w = w * qS h.left L + w * qS (isConnectedSkew_rotate h.left) L := by
      have h1 := uS_mul_inv h.left
      have h2 := uS_mul_inv (isConnectedSkew_rotate h.left)
      rw [hw, wS, dS_mul, qS, qS]
      linear_combination (-(uS (isConnectedSkew_rotate h.left) * dS L (uS h.left))) * h1
        - (uS h.left * dS L (uS (isConnectedSkew_rotate h.left))) * h2
    rw [e]
    congr 1
    ext i j
    simp only [Matrix.add_apply, toep, of_apply, map_add]
    split_ifs <;> simp
  -- the derivative of `Q_G - Q_F`
  have hdD : dM L D = bForm L P D + bForm L D P + bForm L D D := by
    have hG : qM h.right h.span_right = P + D := by rw [hD, dQ, ← hP]; abel
    have e : D = qM h.right h.span_right + -P := by rw [hG]; abel
    conv_lhs => rw [e]
    rw [dM_add, dM_neg, hP, dM_qM, dM_qM, ← hP, hG]
    simp only [bForm_add_left, bForm_add_right]
    abel
  have hprod : dM L X * H = dM L D - X * dM L H := by
    rw [hDX, dM_mul]; abel
  have hdX : dM L X = (dM L D - X * dM L H) * Hi := by
    rw [← hprod, Matrix.mul_assoc, hHHi, Matrix.mul_one]
  have hXdH : X * dM L H = D * (mcol (P *ᵥ eVec N ℓ.val) + mcol (Ps *ᵥ eVec N ℓ.val)) := by
    rw [hdH, ← Matrix.mul_assoc, ← hDX]
  -- evaluate each term
  have eDe : D *ᵥ eVec N ℓ.val = X *ᵥ v := by rw [hDX, ← mulVec_mulVec]
  have ePe : P *ᵥ eVec N ℓ.val = C *ᵥ v := by rw [hPC, ← mulVec_mulVec]
  have ePse : Ps *ᵥ eVec N ℓ.val = Cᵀ *ᵥ v := by rw [hPsC, ← mulVec_mulVec]
  have hZ : H * toep N (PowerSeries.X ^ (L : ℕ)) = hk v := by
    rw [hH, ← eL, hankelW_mul_toep_X]
  have conj : ∀ u : Fin (N + 1) → HField, H * mcol u * Hi = (mcol u)ᵀ := fun u =>
    hankelW_mcol hw0 u
  have cancel : ∀ M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField, M * H * Hi = M := fun M => by
    rw [Matrix.mul_assoc, hHHi, Matrix.mul_one]
  have z : ∀ A B : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      (A * H) * toep N (PowerSeries.X ^ (L : ℕ)) * (B * H) * Hi = A * hk v * B := by
    intro A B
    rw [← hZ]
    simp only [Matrix.mul_assoc]
    rw [hHHi, Matrix.mul_one]
  have m1 : ∀ (A : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (u : Fin (N + 1) → HField),
      (A * H) * mcol u * Hi = A * (mcol u)ᵀ := fun A u => by
    rw [← conj]; simp only [Matrix.mul_assoc]
  have m2 : ∀ (A : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (u : Fin (N + 1) → HField),
      mcol u * (A * H) * Hi = mcol u * A := fun A u => by
    rw [← Matrix.mul_assoc, cancel]
  have t1 : P * toep N (PowerSeries.X ^ (L : ℕ)) * D * Hi = C * hk v * X := by
    rw [hPC, hDX]; exact z C X
  have t2 : D * toep N (PowerSeries.X ^ (L : ℕ)) * P * Hi = X * hk v * C := by
    rw [hPC, hDX]; exact z X C
  have t3 : D * toep N (PowerSeries.X ^ (L : ℕ)) * D * Hi = X * hk v * X := by
    rw [hDX]; exact z X X
  have t4 : ∀ u, P * mcol u * Hi = C * (mcol u)ᵀ := fun u => by rw [hPC]; exact m1 C u
  have t5 : ∀ u, mcol u * P * Hi = mcol u * C := fun u => by rw [hPC]; exact m2 C u
  have t6 : ∀ u, D * mcol u * Hi = X * (mcol u)ᵀ := fun u => by rw [hDX]; exact m1 X u
  have t7 : ∀ u, mcol u * D * Hi = mcol u * X := fun u => by rw [hDX]; exact m2 X u
  change _ = C * hk v * X + X * hk v * C + X * hk v * X + C * (mcol (X *ᵥ v))ᵀ
    - mcol (X *ᵥ v) * C - mcol (C *ᵥ v) * X + X * (mcol (X *ᵥ v))ᵀ - mcol (X *ᵥ v) * X
    - X * (mcol (Cᵀ *ᵥ v))ᵀ
  rw [hdX, hdD, hXdH]
  simp only [bForm, ← eL]
  rw [eDe, ePe, ePse]
  rw [eL] at *
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, t1, t2, t3, t4, t5, t6, t7]
  abel

/-- The right side of `eq:ordered` vanishes at `H_W e_N = e_0`: a terminal component acts as
zero. -/
theorem omegaMap_eVec_zero (h : Coequal F G N) :
    omegaMap (cM h.left h.span_left) h.xM (eVec N 0) = 0 := by
  set C := cM h.left h.span_left with hC
  set X := h.xM with hX
  have hw1 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW]; simp [uA_zero]
  have he : eVec N 0 = Pi.single (0 : Fin (N + 1)) 1 := eVec_eq_single 0
  have hXe : X *ᵥ eVec N 0 = 0 := by
    rw [he, mulVec_single_one]
    funext i
    exact h.xM_zero_col i
  have hCe : C *ᵥ eVec N 0 = 0 := by
    have hPC : C * hankelW N (wS h.left) = qM h.left h.span_left := by
      rw [hC, cM, Matrix.mul_assoc, hankelInv_mul (constantCoeff_wS _), Matrix.mul_one]
    rw [← hankelW_mulVec_top hw1, mulVec_mulVec, hPC, qM_mulVec_eVec_top]
  have hCte : Cᵀ *ᵥ eVec N 0 = 0 := by
    rw [he, mulVec_single_one]
    funext i
    change C 0 i = 0
    rw [hC, cM, mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [qM_zero_row, zero_mul]
  have hkX : hk (eVec N 0) * X = 0 := by
    ext a b
    rw [mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p = 0
    · rw [hp, hX, h.xM_zero_row, mul_zero]
    · have : hk (eVec N 0) a p = 0 := by
        have hp' : p.val ≠ 0 := fun e => hp (Fin.ext e)
        simp only [hk, of_apply, eVec, vec, pow_zero, PowerSeries.coeff_one]
        split_ifs <;> first | rfl | omega
      rw [this, zero_mul]
  have hXk : X * hk (eVec N 0) = 0 := by
    ext a b
    rw [mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p = 0
    · rw [hp, hX, h.xM_zero_col, zero_mul]
    · have : hk (eVec N 0) p b = 0 := by
        have hp' : p.val ≠ 0 := fun e => hp (Fin.ext e)
        simp only [hk, of_apply, eVec, vec, pow_zero, PowerSeries.coeff_one]
        split_ifs <;> first | rfl | omega
      rw [this, mul_zero]
  change C * hk (eVec N 0) * X + X * hk (eVec N 0) * C + X * hk (eVec N 0) * X
    + C * (mcol (X *ᵥ eVec N 0))ᵀ - mcol (X *ᵥ eVec N 0) * C - mcol (C *ᵥ eVec N 0) * X
    + X * (mcol (X *ᵥ eVec N 0))ᵀ - mcol (X *ᵥ eVec N 0) * X
    - X * (mcol (Cᵀ *ᵥ eVec N 0))ᵀ = 0
  rw [hXe, hCe, hCte, hXk, mcol_zero, Matrix.mul_assoc C, hkX]
  simp

/-- `eq:ordered` as a matrix identity. -/
theorem ordered_matrix (h : Coequal F G N) (k : Fin (N + 1)) (hk' : k.val < N) :
    ∑ ℓ ∈ Finset.Ico 1 N, ent (hankelInv N (wS h.left)) ℓ k.val • dM ℓ.toPNat' h.xM
      = omegaMap (cM h.left h.span_left) h.xM (Pi.single k 1) := by
  set w := wS h.left with hw
  set Ω := omegaMap (cM h.left h.span_left) h.xM with hΩ
  have hw0 : PowerSeries.constantCoeff w ≠ 0 := constantCoeff_wS _
  have hw1 : coeff 0 w = 1 := by
    rw [hw, coeff_wS, pairedW]; simp [uA_zero]
  set c : Fin (N + 1) → HField := fun ℓ => hankelInv N w ℓ k with hc
  have hsum : Pi.single k 1 = ∑ ℓ, c ℓ • (hankelW N w *ᵥ eVec N ℓ.val) := by
    have h1 : hankelW N w *ᵥ c = Pi.single k 1 := by
      have : c = hankelInv N w *ᵥ Pi.single k 1 := by
        rw [mulVec_single_one]; rfl
      rw [this, mulVec_mulVec, hankelW_mul_inv hw0, one_mulVec]
    rw [← h1]
    funext i
    rw [Finset.sum_apply]
    change (∑ ℓ, hankelW N w i ℓ * c ℓ) = _
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [eVec_eq_single, mulVec_single_one, Pi.smul_apply, col_apply, smul_eq_mul, mul_comm]
  rw [hsum, map_sum]
  simp only [map_smul]
  have hterm : ∀ ℓ : Fin (N + 1), c ℓ • Ω (hankelW N w *ᵥ eVec N ℓ.val)
      = if 1 ≤ ℓ.val ∧ ℓ.val < N
          then ent (hankelInv N w) ℓ.val k.val • dM ℓ.val.toPNat' h.xM else 0 := by
    intro ℓ
    by_cases h0 : ℓ = 0
    · subst h0
      have : c 0 = 0 := by
        simp only [hc, hankelInv, submatrix_apply, id_eq, toep, of_apply]
        refine ite_eq_right fun hle => ?_
        have : k.rev.val ≤ 0 := hle
        rw [Fin.val_rev] at this
        omega
      rw [this, zero_smul, ite_eq_right (by simp)]
    have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
    split_ifs with hr
    · have e : ℓ.val.toPNat' = ⟨ℓ.val, hpos⟩ := PNat.coe_injective (by
        simp [Nat.toPNat'_coe, hpos])
      rw [e, h.dM_xM ℓ h0, ent_of_lt _ ℓ.isLt k.isLt]
    · have hN : ℓ.val = N := by have := ℓ.isLt; omega
      rw [hN, hankelW_mulVec_top hw1, h.omegaMap_eVec_zero, smul_zero]
  rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ,
    Fin.sum_univ_eq_sum_range (fun ℓ => if 1 ≤ ℓ ∧ ℓ < N
      then ent (hankelInv N w) ℓ k.val • dM ℓ.toPNat' h.xM else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ℓ
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- **`eq:ordered`.**  For `0 ≤ k < N` and `a, b ≤ N`, the coefficient of `u^a v^b` of
`D_k X`. -/
theorem ordered (h : Coequal F G N) {a b k : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hk' : k < N) :
    let X := ent h.xM
    let C := ent (cM h.left h.span_left)
    ∑ ℓ ∈ Finset.Ico 1 N,
        ent (hankelInv N (wS h.left)) ℓ k * dh ℓ.toPNat' (X a b)
      = ∑ p ∈ Finset.range (k + 1), (C a p * X (k - p) b + X a p * C (k - p) b
          + X a p * X (k - p) b)
        + ∑ p ∈ Finset.range (b + 1), (C a p * X (b - p) k - X a p * C k (b - p)
          + X a p * X (b - p) k)
        - ∑ p ∈ Finset.range (a + 1), (X (a - p) k * C p b + C (a - p) k * X p b
          + X (a - p) k * X p b) := by
  intro X C
  have ha' : a < N + 1 := by omega
  have hb' : b < N + 1 := by omega
  have hk'' : k < N + 1 := by omega
  have H := congrFun (congrFun (h.ordered_matrix ⟨k, hk''⟩ hk') ⟨a, ha'⟩) ⟨b, hb'⟩
  have eL : (∑ ℓ ∈ Finset.Ico 1 N,
        ent (hankelInv N (wS h.left)) ℓ k • dM ℓ.toPNat' h.xM) ⟨a, ha'⟩ ⟨b, hb'⟩
      = ∑ ℓ ∈ Finset.Ico 1 N,
        ent (hankelInv N (wS h.left)) ℓ k * dh ℓ.toPNat' (X a b) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [X, Matrix.smul_apply, smul_eq_mul, dM, map_apply, ent_of_lt h.xM ha' hb']
  rw [eL] at H
  rw [H]
  set Cm := cM h.left h.span_left with hCm
  set v : Fin (N + 1) → HField := Pi.single ⟨k, hk''⟩ 1 with hv
  change (Cm * hk v * h.xM + h.xM * hk v * Cm + h.xM * hk v * h.xM
    + Cm * (mcol (h.xM *ᵥ v))ᵀ - mcol (h.xM *ᵥ v) * Cm - mcol (Cm *ᵥ v) * h.xM
    + h.xM * (mcol (h.xM *ᵥ v))ᵀ - mcol (h.xM *ᵥ v) * h.xM
    - h.xM * (mcol (Cmᵀ *ᵥ v))ᵀ) ⟨a, ha'⟩ ⟨b, hb'⟩ = _
  have hT : ∑ p ∈ Finset.range (b + 1), ent h.xM a p * ent Cmᵀ (b - p) k
      = ∑ p ∈ Finset.range (b + 1), X a p * C k (b - p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : b - p < N + 1 := by omega
    change _ * ent Cmᵀ (b - p) k = _ * ent Cm k (b - p)
    rw [ent_of_lt Cmᵀ h1 hk'', ent_of_lt Cm hk'' h1]
    rfl
  simp only [hv, Matrix.add_apply, Matrix.sub_apply, mul_hk_mul_apply _ _ ha' hb' hk'',
    mul_mcol_transpose_apply _ _ ha' hb' hk'', mcol_mul_apply _ _ ha' hb' hk'', hT]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, X, C, ← hCm]
  abel

end Coequal

end SkewExistenceAyb
