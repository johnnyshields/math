/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Kernel

/-!
# The polarized identity

Formalizes `shields-2026-skew-existence-ayb.tex`, «The polarized identity and its first nonzero
diagonals» (`sec:lowest`): `prop:polarization` with `eq:polarized` and `eq:log-row`, and the
identity `eq:ordered`.

For connected coequal `F`, `G` of span `N`, `X = C_G - C_F` and `Y = C_{G*} - C_F`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-! ## Series lemmas -/

theorem dS_mul (ℓ : ℕ+) (f g : PowerSeries HField) :
    dS ℓ (f * g) = dS ℓ f * g + f * dS ℓ g := by
  ext n
  simp only [dS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, dh_sum, dh_mul,
    Finset.sum_add_distrib]

theorem toep_dS_congr {f g : PowerSeries HField} (h : toep N f = toep N g) (ℓ : ℕ+) :
    toep N (dS ℓ f) = toep N (dS ℓ g) := by
  rw [← dM_toep, ← dM_toep, h]

theorem toep_inv_congr {f g : PowerSeries HField} (hf : PowerSeries.constantCoeff f ≠ 0)
    (hg : PowerSeries.constantCoeff g ≠ 0) (h : toep N f = toep N g) :
    toep N f⁻¹ = toep N g⁻¹ := by
  have h1 : toep N f⁻¹ * toep N f = 1 := by
    rw [toep_mul, PowerSeries.inv_mul_cancel _ hf, toep_one]
  have h2 : toep N g * toep N g⁻¹ = 1 := by
    rw [toep_mul, PowerSeries.mul_inv_cancel _ hg, toep_one]
  rw [h] at h1
  exact left_inv_eq_right_inv h1 h2

/-! ## The paired boards -/

theorem toep_wS_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hN : span A = N) : toep N (wS hA) = toep N (wS hB) :=
  toep_congr fun n hn => by
    rw [coeff_wS, coeff_wS, paired_input hA hB h (hN ▸ hn)]

theorem wS_rotate {A : Diagram} (hA : IsConnectedSkew A) :
    wS (isConnectedSkew_rotate hA) = wS hA := by
  rw [wS, wS, rotate_rotate_uS, mul_comm]

/-- The columns of positive index of `Q_A + Q_{A*}` are those of `M_{∂ log W}`. -/
theorem qM_add_mulVec {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) (ℓ : ℕ+) :
    (qM hA hN + qM (isConnectedSkew_rotate hA) hN') *ᵥ eVec N ℓ
      = vec N (dS ℓ (wS hA) * (wS hA)⁻¹) := by
  have e : dS ℓ (wS hA) * (wS hA)⁻¹ = qS hA ℓ + qS (isConnectedSkew_rotate hA) ℓ := by
    have h1 := uS_mul_inv hA
    have h2 := uS_mul_inv (isConnectedSkew_rotate hA)
    rw [wS, dS_mul, PowerSeries.mul_inv_rev, qS, qS]
    linear_combination (dS ℓ (uS hA) * (uS hA)⁻¹) * h2
      + (dS ℓ (uS (isConnectedSkew_rotate hA)) * (uS (isConnectedSkew_rotate hA))⁻¹) * h1
  rw [add_mulVec, qM_mulVec_eVec, qM_mulVec_eVec, e]
  funext i
  simp only [vec, Pi.add_apply, map_add]

theorem eVec_eq_single (j : Fin (N + 1)) : eVec N j.val = Pi.single j 1 := by
  funext i
  simp only [eVec, vec, PowerSeries.coeff_X_pow, Pi.single_apply, Fin.ext_iff]

/-- **`Q_A + Q_{A*} = Q_B + Q_{B*}`** on coequal diagrams. -/
theorem qM_add_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hN : span A = N) (hN' : span (rotate A) = N)
    (hM : span B = N) (hM' : span (rotate B) = N) :
    qM hA hN + qM (isConnectedSkew_rotate hA) hN'
      = qM hB hM + qM (isConnectedSkew_rotate hB) hM' := by
  set D := (qM hA hN + qM (isConnectedSkew_rotate hA) hN')
      - (qM hB hM + qM (isConnectedSkew_rotate hB) hM') with hD
  have hw := toep_wS_eq hA hB h hN
  have hpos : ∀ j : Fin (N + 1), j ≠ 0 → D *ᵥ eVec N j.val = 0 := by
    intro j hj
    have hj' : 0 < j.val := Nat.pos_of_ne_zero fun e => hj (Fin.ext e)
    set ℓ : ℕ+ := ⟨j.val, hj'⟩
    have e : j.val = (ℓ : ℕ) := rfl
    have key : toep N (dS ℓ (wS hA) * (wS hA)⁻¹) = toep N (dS ℓ (wS hB) * (wS hB)⁻¹) := by
      rw [← toep_mul, ← toep_mul, toep_dS_congr hw ℓ,
        toep_inv_congr (constantCoeff_wS hA) (constantCoeff_wS hB) hw]
    rw [hD, sub_mulVec, e, qM_add_mulVec hA hN hN', qM_add_mulVec hB hM hM', sub_eq_zero,
      ← toep_mulVec_eVec_zero, ← toep_mulVec_eVec_zero (dS ℓ (wS hB) * (wS hB)⁻¹), key]
  have hcol : ∀ (j : Fin (N + 1)), j ≠ 0 → ∀ i, D i j = 0 := by
    intro j hj i
    have := congrFun (hpos j hj) i
    rwa [eVec_eq_single, mulVec_single_one] at this
  have hheat : D *ᵥ vec N hS = 0 := by
    rw [hD, sub_mulVec, add_mulVec, add_mulVec, qM_mulVec_hS, qM_mulVec_hS, qM_mulVec_hS,
      qM_mulVec_hS, sub_self]
  have hzero : ∀ i, D i 0 = 0 := by
    intro i
    have h0 := congrFun hheat i
    change (∑ j, D i j * vec N hS j) = 0 at h0
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hcol j hj, zero_mul]) (by simp)] at h0
    have : vec N hS 0 = 1 := by simp [vec, hS, hK]
    rwa [this, mul_one] at h0
  refine sub_eq_zero.mp ?_
  rw [← hD]
  ext i j
  by_cases hj : j = 0
  · rw [hj, hzero, Matrix.zero_apply]
  · rw [hcol j hj, Matrix.zero_apply]

/-! ## The pair -/

/-- Connected coequal diagrams of span `N`. -/
structure Coequal (F G : Diagram) (N : ℕ) : Prop where
  left : IsConnectedSkew F
  right : IsConnectedSkew G
  schur : cellSchur F = cellSchur G
  span_left : span F = N

namespace Coequal

variable {F G : Diagram}

theorem span_right (h : Coequal F G N) : span G = N :=
  (coequal_invariants h.left h.right h.schur).1.symm.trans h.span_left

theorem span_leftT (h : Coequal F G N) : span (rotate F) = N := span_rotate.trans h.span_left

theorem span_rightT (h : Coequal F G N) : span (rotate G) = N := span_rotate.trans h.span_right

/-- The reading of the mate by its turn. -/
theorem turn (h : Coequal F G N) : Coequal F (rotate G) N :=
  ⟨h.left, isConnectedSkew_rotate h.right, h.schur.trans (cellSchur_rotate G).symm, h.span_left⟩

/-- `X = C_G - C_F`.  The matrix `Y` of the other reading is `h.turn.xM`. -/
noncomputable def xM (h : Coequal F G N) : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  cM h.right h.span_right - cM h.left h.span_left

/-- `Q_G - Q_F`. -/
noncomputable def dQ (h : Coequal F G N) : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  qM h.right h.span_right - qM h.left h.span_left

theorem hankelInv_eq (h : Coequal F G N) : hankelInv N (wS h.right) = hankelInv N (wS h.left) := by
  unfold hankelInv
  rw [toep_inv_congr (constantCoeff_wS _) (constantCoeff_wS _)
    (toep_wS_eq h.left h.right h.schur h.span_left)]

theorem xM_eq (h : Coequal F G N) : h.xM = h.dQ * hankelInv N (wS h.left) := by
  rw [xM, cM, cM, h.hankelInv_eq, dQ, Matrix.sub_mul]

theorem xM_mul_hankelW (h : Coequal F G N) : h.xM * hankelW N (wS h.left) = h.dQ := by
  rw [h.xM_eq, Matrix.mul_assoc, hankelInv_mul (constantCoeff_wS _), Matrix.mul_one]

/-- **`X` is skew** (`prop:polarization`). -/
theorem xM_transpose (h : Coequal F G N) : h.xMᵀ = -h.xM := by
  have hsum := qM_add_eq h.left h.right h.schur h.span_left h.span_leftT h.span_right
    h.span_rightT
  have hF : (cM h.left h.span_left)ᵀ = qM (isConnectedSkew_rotate h.left) h.span_leftT
      * hankelInv N (wS h.left) := by
    rw [← cM_rotate h.left h.span_left h.span_leftT, cM, wS_rotate h.left]
  have hG : (cM h.right h.span_right)ᵀ = qM (isConnectedSkew_rotate h.right) h.span_rightT
      * hankelInv N (wS h.left) := by
    rw [← cM_rotate h.right h.span_right h.span_rightT, cM, wS_rotate h.right, h.hankelInv_eq]
  have e : h.xM + h.xMᵀ = 0 := by
    have : h.xMᵀ = (cM h.right h.span_right)ᵀ - (cM h.left h.span_left)ᵀ := transpose_sub _ _
    rw [this, hF, hG, h.xM_eq, dQ, ← Matrix.sub_mul, ← Matrix.add_mul]
    have : qM h.right h.span_right - qM h.left h.span_left
        + (qM (isConnectedSkew_rotate h.right) h.span_rightT
          - qM (isConnectedSkew_rotate h.left) h.span_leftT) = 0 := by
      rw [sub_add_sub_comm, ← hsum, sub_self]
    rw [this, Matrix.zero_mul]
  exact eq_neg_of_add_eq_zero_right e

/-- Row `0` of `X` vanishes. -/
theorem xM_zero_row (h : Coequal F G N) (j : Fin (N + 1)) : h.xM 0 j = 0 := by
  rw [h.xM_eq, mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dQ, Matrix.sub_apply, qM_zero_row, qM_zero_row, sub_self, zero_mul]

/-- Column `0` of `X` vanishes. -/
theorem xM_zero_col (h : Coequal F G N) (i : Fin (N + 1)) : h.xM i 0 = 0 := by
  have := congrFun (congrFun h.xM_transpose 0) i
  rw [transpose_apply, Matrix.neg_apply, h.xM_zero_row, neg_zero] at this
  exact this

/-! ## The mixed identity on the whole box -/

/-- `Q_{F*} = Q_F + (Q_G - Q_F) + (Q_{G*} - Q_F)`. -/
theorem qM_turn_eq (h : Coequal F G N) :
    qM (isConnectedSkew_rotate h.left) h.span_leftT
      = qM h.left h.span_left + h.dQ + h.turn.dQ := by
  have hsum := qM_add_eq h.left h.right h.schur h.span_left h.span_leftT h.span_right
    h.span_rightT
  have e : qM (isConnectedSkew_rotate h.left) h.span_leftT
      = qM h.right h.span_right + qM (isConnectedSkew_rotate h.right) h.span_rightT
        - qM h.left h.span_left := by
    rw [← hsum]; abel
  rw [e, dQ, dQ]
  change _ = _ + _ + (qM (isConnectedSkew_rotate h.right) h.span_rightT
    - qM h.left h.span_left)
  abel

private theorem mixed_pos (h : Coequal F G N) (ℓ : ℕ+) :
    bForm ℓ h.dQ h.turn.dQ + bForm ℓ h.turn.dQ h.dQ = 0 := by
  have hsum := congrArg (dM ℓ) (qM_add_eq h.left h.right h.schur h.span_left h.span_leftT
    h.span_right h.span_rightT)
  rw [dM_add, dM_add, dM_qM, dM_qM, dM_qM, dM_qM] at hsum
  have hG : qM h.right h.span_right = qM h.left h.span_left + h.dQ := by rw [dQ]; abel
  have hG' : qM (isConnectedSkew_rotate h.right) h.span_rightT
      = qM h.left h.span_left + h.turn.dQ := by
    change _ = _ + (qM (isConnectedSkew_rotate h.right) h.span_rightT - qM h.left h.span_left)
    abel
  rw [h.qM_turn_eq, hG, hG', ← sub_eq_zero] at hsum
  rw [← hsum]
  simp only [bForm_add_left, bForm_add_right]
  abel

private theorem sum_hK_bForm (P R : Matrix (Fin (N + 1)) (Fin (N + 1)) HField)
    (hR : R *ᵥ vec N hS = 0) :
    ∑ ℓ : Fin (N + 1), hK ℓ.val • bForm ℓ.val P R = P * toep N hS * R := by
  have hZ : ∑ ℓ : Fin (N + 1), hK ℓ.val • toep N (PowerSeries.X ^ ℓ.val) = toep N hS := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, toep, of_apply, PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases hij : j ≤ i
    · have hlt : i.val - j.val < N + 1 := by omega
      rw [Finset.sum_eq_single ⟨i.val - j.val, hlt⟩]
      · simp [hij, hS]
      · intro ℓ _ hℓ
        rw [ite_eq_left hij, ite_eq_right fun e => hℓ (Fin.ext e.symm), mul_zero]
      · simp
    · simp [hij]
  have hV : ∑ ℓ : Fin (N + 1), hK ℓ.val • mcol (R *ᵥ eVec N ℓ.val) = 0 := by
    have hv : ∀ a : Fin (N + 1), ∑ ℓ : Fin (N + 1), hK ℓ.val * (R *ᵥ eVec N ℓ.val) a = 0 := by
      intro a
      have := congrFun hR a
      change (∑ ℓ, R a ℓ * vec N hS ℓ) = 0 at this
      rw [← this]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [eVec_eq_single, mulVec_single_one, mul_comm]
      simp [vec, hS, col_apply]
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, mcol, of_apply, smul_eq_mul, mul_ite, mul_zero,
      Matrix.zero_apply]
    split_ifs
    · exact hv _
    · exact Finset.sum_const_zero
  have e : ∀ ℓ : Fin (N + 1), hK ℓ.val • bForm ℓ.val P R
      = P * (hK ℓ.val • toep N (PowerSeries.X ^ ℓ.val)) * R
        + P * (hK ℓ.val • mcol (R *ᵥ eVec N ℓ.val))
        - (hK ℓ.val • mcol (R *ᵥ eVec N ℓ.val)) * P := fun ℓ => by
    simp only [bForm, smul_sub, smul_add, Matrix.mul_smul, Matrix.smul_mul]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Matrix.sum_mul,
    ← Matrix.mul_sum]
  rw [hZ, hV, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero]

/-- **The mixed term of the two differences vanishes** on every column, the zeroth included. -/
theorem mixed (h : Coequal F G N) (ℓ : Fin (N + 1)) :
    bForm ℓ.val h.dQ h.turn.dQ + bForm ℓ.val h.turn.dQ h.dQ = 0 := by
  have pos : ∀ ℓ : Fin (N + 1), ℓ ≠ 0 →
      bForm ℓ.val h.dQ h.turn.dQ + bForm ℓ.val h.turn.dQ h.dQ = 0 := fun ℓ hℓ =>
    mixed_pos h ⟨ℓ.val, Nat.pos_of_ne_zero fun e => hℓ (Fin.ext e)⟩
  by_cases hℓ : ℓ ≠ 0
  · exact pos ℓ hℓ
  obtain rfl : ℓ = 0 := not_not.mp hℓ
  have heat : ∀ h' : Coequal F G N, h'.dQ *ᵥ vec N hS = 0 := fun h' => by
    rw [dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
  have heat2 : h.turn.dQ *ᵥ vec N hS = 0 := by
    rw [dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
  have hsum : ∑ ℓ : Fin (N + 1), hK ℓ.val •
      (bForm ℓ.val h.dQ h.turn.dQ + bForm ℓ.val h.turn.dQ h.dQ)
      = h.dQ * toep N hS * h.turn.dQ + h.turn.dQ * toep N hS * h.dQ := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [sum_hK_bForm _ _ heat2, sum_hK_bForm _ _ (heat h)]
  have hT : h.dQ * toep N hS * h.turn.dQ + h.turn.dQ * toep N hS * h.dQ = 0 := by
    have q1 := qM_toep_qM h.left h.span_left
    have q2 := qM_toep_qM (isConnectedSkew_rotate h.left) h.span_leftT
    have q3 := qM_toep_qM h.right h.span_right
    have q4 := qM_toep_qM (isConnectedSkew_rotate h.right) h.span_rightT
    have hG : qM h.right h.span_right = qM h.left h.span_left + h.dQ := by rw [dQ]; abel
    have hG' : qM (isConnectedSkew_rotate h.right) h.span_rightT
        = qM h.left h.span_left + h.turn.dQ := by
      change _ = _ + (qM (isConnectedSkew_rotate h.right) h.span_rightT - qM h.left h.span_left)
      abel
    rw [h.qM_turn_eq] at q2
    rw [hG] at q3
    rw [hG'] at q4
    have e : h.dQ * toep N hS * h.turn.dQ + h.turn.dQ * toep N hS * h.dQ
        = ((qM h.left h.span_left + h.dQ + h.turn.dQ) * toep N hS
            * (qM h.left h.span_left + h.dQ + h.turn.dQ)
          + qM h.left h.span_left * toep N hS * qM h.left h.span_left)
          - ((qM h.left h.span_left + h.dQ) * toep N hS * (qM h.left h.span_left + h.dQ)
          + (qM h.left h.span_left + h.turn.dQ) * toep N hS
            * (qM h.left h.span_left + h.turn.dQ)) := by
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    rw [e, q1, q2, q3, q4]
    abel
  rw [hT, Finset.sum_eq_single 0 (fun ℓ _ hℓ => by rw [pos ℓ hℓ, smul_zero]) (by simp)] at hsum
  have h0 : hK (0 : Fin (N + 1)).val = 1 := by simp [hK]
  rwa [h0, one_smul] at hsum

end Coequal

/-! ## Passing to the coordinate vectors -/

/-- The Hankel matrix `v_{a+b}` of a vector. -/
noncomputable def hk (v : Fin (N + 1) → HField) : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Matrix.of fun a b => if h : a.val + b.val < N + 1 then v ⟨a.val + b.val, h⟩ else 0

theorem hk_add (v w : Fin (N + 1) → HField) : hk (v + w) = hk v + hk w := by
  ext a b
  simp only [hk, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem hk_smul (c : HField) (v : Fin (N + 1) → HField) : hk (c • v) = c • hk v := by
  ext a b
  simp only [hk, of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem mcol_smul (c : HField) (v : Fin (N + 1) → HField) : mcol (c • v) = c • mcol v := by
  ext a b
  simp only [mcol, of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- `H_W Z^ℓ` is the Hankel matrix of `H_W e_ℓ`. -/
theorem hankelW_mul_toep_X (w : PowerSeries HField) (ℓ : Fin (N + 1)) :
    hankelW N w * toep N (PowerSeries.X ^ ℓ.val) = hk (hankelW N w *ᵥ eVec N ℓ.val) := by
  have e : hankelW N w * toep N (PowerSeries.X ^ ℓ.val)
      = (toep N w * toep N (PowerSeries.X ^ ℓ.val)).submatrix Fin.rev id := rfl
  have e2 : hankelW N w *ᵥ eVec N ℓ.val = fun i => vec N (w * PowerSeries.X ^ ℓ.val) i.rev := by
    rw [← toep_mulVec_vec]
    rfl
  rw [e, toep_mul, e2]
  ext a b
  simp only [submatrix_apply, id_eq, toep_apply_col, hk, of_apply, vec, Fin.val_rev, mul_assoc,
    ← pow_add]
  rw [add_comm ℓ.val]
  have ha := a.isLt
  have hb := b.isLt
  rw [pow_add, ← mul_assoc, mul_right_comm, PowerSeries.coeff_mul_X_pow']
  split_ifs with h1 h2 h2
  · congr 2; omega
  · omega
  · omega
  · rfl

/-- `H_W M_f H_W^{-1} = M_f^t`. -/
theorem hankelW_conj {w : PowerSeries HField} (hw : PowerSeries.constantCoeff w ≠ 0)
    (f : PowerSeries HField) :
    hankelW N w * toep N f * hankelInv N w = (toep N f)ᵀ := by
  have e : hankelW N w * toep N f * hankelInv N w
      = (toep N w * toep N f * toep N w⁻¹).submatrix Fin.rev Fin.rev := rfl
  have e2 : toep N w * toep N f * toep N w⁻¹ = toep N f := by
    rw [toep_comm w, Matrix.mul_assoc, toep_mul w, PowerSeries.mul_inv_cancel _ hw, toep_one,
      Matrix.mul_one]
  rw [e, e2]
  ext a b
  rw [submatrix_apply, transpose_apply, toep_rev]

/-- The series whose column is `v`. -/
noncomputable def ser (v : Fin (N + 1) → HField) : PowerSeries HField :=
  PowerSeries.mk fun n => if h : n < N + 1 then v ⟨n, h⟩ else 0

theorem mcol_eq_toep (v : Fin (N + 1) → HField) : mcol v = toep N (ser v) := by
  ext a b
  simp only [mcol, toep, of_apply, ser, PowerSeries.coeff_mk]
  split_ifs <;> first | rfl | omega

theorem hankelW_mcol {w : PowerSeries HField} (hw : PowerSeries.constantCoeff w ≠ 0)
    (v : Fin (N + 1) → HField) : hankelW N w * mcol v * hankelInv N w = (mcol v)ᵀ := by
  rw [mcol_eq_toep, hankelW_conj hw]

/-! ## `eq:polarized` -/

/-- The linear map `v ↦ X Han(v) Y + X M_{Y v}^t - M_{Y v} X`. -/
noncomputable def gMap (X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    (Fin (N + 1) → HField) →ₗ[HField] Matrix (Fin (N + 1)) (Fin (N + 1)) HField where
  toFun v := X * hk v * Y + X * (mcol (Y *ᵥ v))ᵀ - mcol (Y *ᵥ v) * X
  map_add' v w := by
    simp only [hk_add, mulVec_add, mcol_add, transpose_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c v := by
    simp only [hk_smul, mulVec_smul, mcol_smul, transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, RingHom.id_apply, smul_add, smul_sub]

/-- A linear map vanishing on every `H_W e_ℓ` vanishes. -/
theorem linearMap_eq_zero_of_hankel {M : Type*} [AddCommGroup M] [Module HField M]
    {w : PowerSeries HField} (hw : PowerSeries.constantCoeff w ≠ 0)
    (f : (Fin (N + 1) → HField) →ₗ[HField] M)
    (h : ∀ ℓ : Fin (N + 1), f (hankelW N w *ᵥ eVec N ℓ.val) = 0) : f = 0 := by
  have h1 : f ∘ₗ (hankelW N w).mulVecLin = 0 := by
    refine LinearMap.pi_ext' fun ℓ => LinearMap.ext_ring ?_
    have := h ℓ
    rw [eVec_eq_single] at this
    simpa using this
  refine LinearMap.ext fun v => ?_
  have h2 := LinearMap.congr_fun h1 (hankelInv N w *ᵥ v)
  rwa [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, hankelW_mul_inv hw, one_mulVec] at h2

/-- Entry of a matrix at natural indices, zero outside the box. -/
noncomputable def ent (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (i j : ℕ) : HField :=
  if h : i < N + 1 ∧ j < N + 1 then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem ent_of_lt (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) {i j : ℕ} (hi : i < N + 1)
    (hj : j < N + 1) : ent M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := dite_eq_left ⟨hi, hj⟩

private theorem sum_fin_le {k : ℕ} (hk' : k < N + 1) (f : ℕ → HField)
    (g : Fin (N + 1) → HField) (hg : ∀ p : Fin (N + 1), g p = if p.val ≤ k then f p.val else 0) :
    ∑ p, g p = ∑ p ∈ Finset.range (k + 1), f p := by
  simp only [hg]
  rw [Fin.sum_univ_eq_sum_range (fun p => if p ≤ k then f p else 0),
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hk'))]
  · refine Finset.sum_congr rfl fun p hp => ite_eq_left ?_
    have := Finset.mem_range.mp hp; omega
  · intro p _ hp
    rw [Finset.mem_range] at hp
    exact ite_eq_right (by omega)

/-- `[A Han(e_k) B]_{ab} = ∑_{p ≤ k} A_{ap} B_{k-p,b}`. -/
theorem mul_hk_mul_apply (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) {a b k : ℕ}
    (ha : a < N + 1) (hb : b < N + 1) (hk' : k < N + 1) :
    (A * hk (Pi.single ⟨k, hk'⟩ 1) * B) ⟨a, ha⟩ ⟨b, hb⟩
      = ∑ p ∈ Finset.range (k + 1), ent A a p * ent B (k - p) b := by
  have hin : ∀ p : Fin (N + 1), (A * hk (Pi.single ⟨k, hk'⟩ 1)) ⟨a, ha⟩ p
      = if p.val ≤ k then ent A a (k - p.val) else 0 := by
    intro p
    rw [mul_apply]
    have e : ∀ q : Fin (N + 1), hk (Pi.single (⟨k, hk'⟩ : Fin (N + 1)) (1 : HField)) q p
        = if q.val + p.val = k then 1 else 0 := by
      intro q
      simp only [hk, of_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    simp only [e, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · have hlt : k - p.val < N + 1 := by omega
      rw [Finset.sum_eq_single ⟨k - p.val, hlt⟩, ite_eq_left (by simp; omega),
        ent_of_lt A ha hlt]
      · intro q _ hq
        exact ite_eq_right fun e => hq (Fin.ext (by simp; omega))
      · simp
    · exact Finset.sum_eq_zero fun q _ => ite_eq_right (by omega)
  rw [mul_apply]
  have := sum_fin_le hk' (fun p => ent A a (k - p) * ent B p b)
    (fun p => (A * hk (Pi.single ⟨k, hk'⟩ 1)) ⟨a, ha⟩ p * B p ⟨b, hb⟩) (fun p => by
      rw [hin]
      split_ifs
      · rw [ent_of_lt B p.isLt hb]
      · rw [zero_mul])
  rw [this, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_range.mp hp
  congr 2; omega

/-- `[A M_{B e_k}^t]_{ab} = ∑_{p ≤ b} A_{ap} B_{b-p,k}`. -/
theorem mul_mcol_transpose_apply (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) {a b k : ℕ}
    (ha : a < N + 1) (hb : b < N + 1) (hk' : k < N + 1) :
    (A * (mcol (B *ᵥ Pi.single ⟨k, hk'⟩ 1))ᵀ) ⟨a, ha⟩ ⟨b, hb⟩
      = ∑ p ∈ Finset.range (b + 1), ent A a p * ent B (b - p) k := by
  rw [mul_apply]
  refine sum_fin_le hb (fun p => ent A a p * ent B (b - p) k) _ fun p => ?_
  simp only [transpose_apply, mcol, of_apply, mulVec_single_one, col_apply, Fin.le_def]
  split_ifs with h
  · rw [ent_of_lt A ha p.isLt, ent_of_lt B (by omega) hk']
  · rw [mul_zero]

/-- `[M_{B e_k} A]_{ab} = ∑_{p ≤ a} B_{a-p,k} A_{pb}`. -/
theorem mcol_mul_apply (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) {a b k : ℕ}
    (ha : a < N + 1) (hb : b < N + 1) (hk' : k < N + 1) :
    (mcol (B *ᵥ Pi.single ⟨k, hk'⟩ 1) * A) ⟨a, ha⟩ ⟨b, hb⟩
      = ∑ p ∈ Finset.range (a + 1), ent B (a - p) k * ent A p b := by
  rw [mul_apply]
  refine sum_fin_le ha (fun p => ent B (a - p) k * ent A p b) _ fun p => ?_
  simp only [mcol, of_apply, mulVec_single_one, col_apply, Fin.le_def]
  split_ifs with h
  · rw [ent_of_lt A p.isLt hb, ent_of_lt B (by omega) hk']
  · rw [zero_mul]

/-- One cyclic term `X(u,v) (Y(v,w) + Y(w,u))` at `u^a v^b w^c`. -/
noncomputable def polTerm (X Y : ℕ → ℕ → HField) (a b c : ℕ) : HField :=
  ∑ p ∈ Finset.range (b + 1), X a p * Y (b - p) c
    + ∑ p ∈ Finset.range (a + 1), X p b * Y c (a - p)

namespace Coequal

variable {F G : Diagram}

theorem ent_skew (h : Coequal F G N) (i j : ℕ) : ent h.xM i j = -ent h.xM j i := by
  unfold ent
  by_cases hij : i < N + 1 ∧ j < N + 1
  · rw [dite_eq_left hij, dite_eq_left ⟨hij.2, hij.1⟩]
    have := congrFun (congrFun h.xM_transpose ⟨j, hij.2⟩) ⟨i, hij.1⟩
    rwa [transpose_apply, Matrix.neg_apply] at this
  · rw [dite_eq_right hij, dite_eq_right (fun c => hij ⟨c.2, c.1⟩), neg_zero]

private theorem bForm_mul_hankelInv (h : Coequal F G N) (ℓ : Fin (N + 1)) :
    bForm ℓ.val h.dQ h.turn.dQ * hankelInv N (wS h.left)
      = gMap h.xM h.turn.xM (hankelW N (wS h.left) *ᵥ eVec N ℓ.val) := by
  set w := wS h.left with hw
  have hw0 : PowerSeries.constantCoeff w ≠ 0 := constantCoeff_wS _
  have hX : h.dQ = h.xM * hankelW N w := h.xM_mul_hankelW.symm
  have hY : h.turn.dQ = h.turn.xM * hankelW N w := h.turn.xM_mul_hankelW.symm
  have hf : h.turn.dQ *ᵥ eVec N ℓ.val = h.turn.xM *ᵥ (hankelW N w *ᵥ eVec N ℓ.val) := by
    rw [hY, mulVec_mulVec]
  have h1 : h.dQ * toep N (PowerSeries.X ^ ℓ.val) * h.turn.dQ * hankelInv N w
      = h.xM * hk (hankelW N w *ᵥ eVec N ℓ.val) * h.turn.xM := by
    rw [hX, hY, ← hankelW_mul_toep_X]
    simp only [Matrix.mul_assoc]
    rw [hankelW_mul_inv hw0, Matrix.mul_one]
  have h2 : ∀ v : Fin (N + 1) → HField, h.dQ * mcol v * hankelInv N w = h.xM * (mcol v)ᵀ := by
    intro v
    rw [hX, ← hankelW_mcol hw0 v]
    simp only [Matrix.mul_assoc]
  have h3 : ∀ v : Fin (N + 1) → HField, mcol v * h.dQ * hankelInv N w = mcol v * h.xM := by
    intro v
    rw [Matrix.mul_assoc, h.xM_eq]
  change _ = h.xM * hk _ * h.turn.xM + h.xM * (mcol (h.turn.xM *ᵥ _))ᵀ
    - mcol (h.turn.xM *ᵥ _) * h.xM
  rw [bForm, Matrix.sub_mul, Matrix.add_mul, h1, h2, h3, hf]

/-- **`eq:polarized`** on the whole box:
`∑_cyc X(u,v) (Y(v,w) + Y(w,u)) = 0` modulo `u^{N+1}, v^{N+1}, w^{N+1}`. -/
theorem polarized (h : Coequal F G N) {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    polTerm (ent h.xM) (ent h.turn.xM) a b c + polTerm (ent h.xM) (ent h.turn.xM) b c a
      + polTerm (ent h.xM) (ent h.turn.xM) c a b = 0 := by
  have ha' : a < N + 1 := by omega
  have hb' : b < N + 1 := by omega
  have hc' : c < N + 1 := by omega
  have hw0 : PowerSeries.constantCoeff (wS h.left) ≠ 0 := constantCoeff_wS _
  have hturnback : gMap h.turn.xM h.xM + gMap h.xM h.turn.xM = 0 := by
    refine linearMap_eq_zero_of_hankel hw0 _ fun ℓ => ?_
    rw [LinearMap.add_apply, ← h.bForm_mul_hankelInv]
    have e : gMap h.turn.xM h.xM (hankelW N (wS h.left) *ᵥ eVec N ℓ.val)
        = bForm ℓ.val h.turn.dQ h.dQ * hankelInv N (wS h.left) := by
      set w := wS h.left with hw
      have hX : h.dQ = h.xM * hankelW N w := h.xM_mul_hankelW.symm
      have hY : h.turn.dQ = h.turn.xM * hankelW N w := h.turn.xM_mul_hankelW.symm
      have hf : h.dQ *ᵥ eVec N ℓ.val = h.xM *ᵥ (hankelW N w *ᵥ eVec N ℓ.val) := by
        rw [hX, mulVec_mulVec]
      have h1 : h.turn.dQ * toep N (PowerSeries.X ^ ℓ.val) * h.dQ * hankelInv N w
          = h.turn.xM * hk (hankelW N w *ᵥ eVec N ℓ.val) * h.xM := by
        rw [hX, hY, ← hankelW_mul_toep_X]
        simp only [Matrix.mul_assoc]
        rw [hankelW_mul_inv hw0, Matrix.mul_one]
      have h2 : ∀ v : Fin (N + 1) → HField,
          h.turn.dQ * mcol v * hankelInv N w = h.turn.xM * (mcol v)ᵀ := by
        intro v
        rw [hY, ← hankelW_mcol hw0 v]
        simp only [Matrix.mul_assoc]
      have h3 : ∀ v : Fin (N + 1) → HField,
          mcol v * h.turn.dQ * hankelInv N w = mcol v * h.turn.xM := by
        intro v
        rw [Matrix.mul_assoc, hY, Matrix.mul_assoc, hankelW_mul_inv hw0, Matrix.mul_one]
      change h.turn.xM * hk _ * h.xM + h.turn.xM * (mcol (h.xM *ᵥ _))ᵀ
        - mcol (h.xM *ᵥ _) * h.turn.xM = _
      rw [bForm, Matrix.sub_mul, Matrix.add_mul, h1, h2, h3, hf]
    have m := h.mixed ℓ
    refine (congrArg (· + bForm ℓ.val h.dQ h.turn.dQ * hankelInv N (wS h.left)) e).trans ?_
    rw [← Matrix.add_mul, add_comm (bForm _ h.turn.dQ h.dQ)]
    exact (congrArg (· * hankelInv N (wS h.left)) m).trans (Matrix.zero_mul _)
  have := congrFun (congrFun (LinearMap.congr_fun hturnback (Pi.single ⟨c, hc'⟩ 1)) ⟨a, ha'⟩)
    ⟨b, hb'⟩
  rw [LinearMap.add_apply, LinearMap.zero_apply, Matrix.zero_apply] at this
  change (h.turn.xM * hk (Pi.single ⟨c, hc'⟩ 1) * h.xM
      + h.turn.xM * (mcol (h.xM *ᵥ Pi.single ⟨c, hc'⟩ 1))ᵀ
      - mcol (h.xM *ᵥ Pi.single ⟨c, hc'⟩ 1) * h.turn.xM
    + (h.xM * hk (Pi.single ⟨c, hc'⟩ 1) * h.turn.xM
      + h.xM * (mcol (h.turn.xM *ᵥ Pi.single ⟨c, hc'⟩ 1))ᵀ
      - mcol (h.turn.xM *ᵥ Pi.single ⟨c, hc'⟩ 1) * h.xM)) ⟨a, ha'⟩ ⟨b, hb'⟩ = 0 at this
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_hk_mul_apply _ _ ha' hb' hc',
    mul_mcol_transpose_apply _ _ ha' hb' hc', mcol_mul_apply _ _ ha' hb' hc'] at this
  have sX := h.ent_skew
  have sY := h.turn.ent_skew
  set x := ent h.xM with hx
  set y := ent h.turn.xM with hy
  have r : ∀ (m : ℕ) (f : ℕ → HField),
      ∑ p ∈ Finset.range (m + 1), f p = ∑ p ∈ Finset.range (m + 1), f (m - p) := fun m f => by
    rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun p _ => by rw [show m + 1 - 1 - p = m - p by omega]
  have rr : ∀ (m p : ℕ), p ∈ Finset.range (m + 1) → m - (m - p) = p := fun m p hp => by
    have := Finset.mem_range.mp hp; omega
  -- the six sums of the matrix identity against the six sums of the cyclic terms
  have e1 : ∑ p ∈ Finset.range (a + 1), x p b * y c (a - p)
      = -∑ p ∈ Finset.range (a + 1), y (a - p) c * x p b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [sY c]; ring
  have e2 : ∑ p ∈ Finset.range (c + 1), x b p * y (c - p) a
      = ∑ p ∈ Finset.range (c + 1), y a p * x (c - p) b := by
    rw [r c]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [rr c p hp, sX b, sY p]; ring
  have e3 : ∑ p ∈ Finset.range (b + 1), x p c * y a (b - p)
      = ∑ p ∈ Finset.range (b + 1), y a p * x (b - p) c := by
    rw [r b]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [rr b p hp]; ring
  have e4 : ∑ p ∈ Finset.range (a + 1), x c p * y (a - p) b
      = -∑ p ∈ Finset.range (a + 1), x (a - p) c * y p b := by
    rw [r a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [rr a p hp, sX c]; ring
  have e5 : ∑ p ∈ Finset.range (c + 1), x p a * y b (c - p)
      = ∑ p ∈ Finset.range (c + 1), x a p * y (c - p) b := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sX p, sY b]; ring
  unfold polTerm
  rw [e1, e2, e3, e4, e5]
  linear_combination this

/-! ## `eq:log-row` -/

/-- **`eq:log-row`**: `∂_{h_ℓ} c_i = ∑_{a ≤ N-ℓ} X_{ia} W[N-ℓ-a]` with `c = log R`, written as
the difference of the logarithmic derivatives of `U_G` and `U_F`. -/
theorem log_row (h : Coequal F G N) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) ≤ N) {i : ℕ} (hi : i ≤ N) :
    coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ)
      = ∑ a ∈ Finset.range (N - ℓ + 1),
          ent h.xM i a * coeff (N - ℓ - a) (wS h.left) := by
  have hi' : i < N + 1 := by omega
  have e : h.dQ *ᵥ eVec N ℓ = h.xM *ᵥ (hankelW N (wS h.left) *ᵥ eVec N ℓ) := by
    rw [mulVec_mulVec, h.xM_mul_hankelW]
  have e1 := congrFun e ⟨i, hi'⟩
  rw [dQ, sub_mulVec, qM_mulVec_eVec, qM_mulVec_eVec] at e1
  change coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = _ at e1
  rw [e1]
  refine sum_fin_le (by omega) (fun a => ent h.xM i a * coeff (N - ℓ - a) (wS h.left)) _
    fun a => ?_
  have hℓ' : (ℓ : ℕ) < N + 1 := by omega
  have hv : (hankelW N (wS h.left) *ᵥ eVec N ℓ) a
      = if a.val ≤ N - ℓ then coeff (N - ℓ - a.val) (wS h.left) else 0 := by
    have := eVec_eq_single (N := N) ⟨ℓ, hℓ'⟩
    change (hankelW N (wS h.left) *ᵥ eVec N (⟨ℓ, hℓ'⟩ : Fin (N + 1)).val) a = _
    rw [this, mulVec_single_one, col_apply]
    simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def, Fin.val_rev]
    have := a.isLt
    split_ifs <;> first | rfl | (congr 2; omega)
  rw [hv]
  split_ifs
  · rw [ent_of_lt _ hi' a.isLt]
  · rw [mul_zero]

end Coequal

end SkewExistenceAyb
