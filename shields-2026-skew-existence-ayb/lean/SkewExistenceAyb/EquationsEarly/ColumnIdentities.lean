/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization

/-!
# The actual equations of a column, the turned cap identity, and the linear terms

Formalizes `shields-2026-skew-existence-ayb.tex`:

* `eq:hole-force` (`subsec:empty-colors`): the equations of a column `z` of `[C]` on the input and
  output holes;
* `eq:turn-cap` (`subsec:reverse-cap`): the two identities for coequal caps;
* `eq:mixed-rules` (`sec:lowest`): the linear and quadratic terms of `(∂_{h_j} X) H_W`.
-/

namespace SkewExistenceAyb.EquationsEarly

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-! ## `eq:hole-force` -/

/-- The column `j` of `[C_A] = C_A J = -M_{1/U_A} L_A M_{1/U_{A*}}`. -/
noncomputable def bracketCol {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (j : Fin (N + 1)) : Fin (N + 1) → HField :=
  fun i => cM hA hN i j.rev

/-- The forcing `g = e_j / U_{A*}` of the column `j`. -/
private noncomputable def forcing {A : Diagram} (hA : IsConnectedSkew A) (j : Fin (N + 1)) :
    Fin (N + 1) → HField :=
  vec N ((uS (isConnectedSkew_rotate hA))⁻¹ * PowerSeries.X ^ j.val)

private theorem forcing_apply {A : Diagram} (hA : IsConnectedSkew A) (j i : Fin (N + 1)) :
    forcing hA j i
      = if j ≤ i then coeff (i.val - j.val) (uS (isConnectedSkew_rotate hA))⁻¹ else 0 := by
  rw [forcing, vec, PowerSeries.coeff_mul_X_pow']
  rfl

private theorem uS_mulVec_bracketCol {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (j : Fin (N + 1)) :
    toep N (uS hA) *ᵥ bracketCol hA hN j = -(lM hA hN *ᵥ forcing hA j) := by
  have hz : bracketCol hA hN j
      = -(toep N (uS hA)⁻¹ *ᵥ (lM hA hN *ᵥ forcing hA j)) := by
    have hg : forcing hA j = fun k => toep N (uS (isConnectedSkew_rotate hA))⁻¹ k j :=
      funext fun k => (toep_apply_col _ k j).symm
    funext i
    rw [bracketCol, cM_eq, mulVec_mulVec, hg]
    simp only [Matrix.neg_apply, submatrix_apply, id_eq, Fin.rev_rev, Pi.neg_apply]
    rfl
  rw [hz, mulVec_neg, mulVec_mulVec, toep_mul, uS_mul_inv, toep_one, one_mulVec]

/-- **`eq:hole-force`, input holes.**  With `z` the column `j` of `[C]`, `(U z)[i] = 0` at every
position `i` which is not a proper input. -/
theorem hole_force_input {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (j i : Fin (N + 1)) (hi : ¬(i.val ∈ boundaryY A ∧ i.val ≠ 0)) :
    (toep N (uS hA) *ᵥ bracketCol hA hN j) i = 0 := by
  rw [uS_mulVec_bracketCol, Pi.neg_apply, neg_eq_zero]
  change (∑ k, lM hA hN i k * forcing hA j k) = 0
  exact Finset.sum_eq_zero fun k _ => by
    rw [(isProperInv_lM hA hN).row_eq_zero hi, zero_mul]

/-- **`eq:hole-force`, output holes.**  With `V = T U`,
`(V z)[i] = -[z_0^{i-j}] (1/U_{A*})(z_0)` at every proper test `i`. -/
theorem hole_force_output {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (j i : Fin (N + 1)) (hi : i.val ∈ boundaryX A ∧ i.val ≠ N) :
    (toep N hS *ᵥ (toep N (uS hA) *ᵥ bracketCol hA hN j)) i
      = -(if j ≤ i then coeff (i.val - j.val) (uS (isConnectedSkew_rotate hA))⁻¹ else 0) := by
  have h := isProperInv_lM hA hN
  rw [uS_mulVec_bracketCol, mulVec_neg, mulVec_mulVec, Pi.neg_apply, neg_inj, ← forcing_apply hA]
  change (∑ x, (toep N hS * lM hA hN) i x * forcing hA j x) = _
  rw [Finset.sum_eq_single i]
  · rw [h.right i i hi.1 hi.2 hi.1 hi.2, one_apply_eq, one_mul]
  · intro x _ hx
    by_cases hxt : x.val ∈ boundaryX A ∧ x.val ≠ N
    · rw [h.right i x hi.1 hi.2 hxt.1 hxt.2, one_apply_ne hx.symm, zero_mul]
    · have : (toep N hS * lM hA hN) i x = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun w _ => by rw [h.col_eq_zero hxt, mul_zero]
      rw [this, zero_mul]
  · simp

/-! ## `eq:turn-cap` -/

/-- **`eq:turn-cap`.**  For coequal caps `A`, `Z`: `Q_Z - Q_{A*} = Q_A - Q_{Z*}` and
`U_A U_{A*} = U_Z U_{Z*}` through the span. -/
theorem turn_cap {A Z : Diagram} (hA : IsConnectedSkew A) (hZ : IsConnectedSkew Z)
    (h : cellSchur A = cellSchur Z) (hNA : span A = N) (hNA' : span (rotate A) = N)
    (hNZ : span Z = N) (hNZ' : span (rotate Z) = N) :
    qM hZ hNZ - qM (isConnectedSkew_rotate hA) hNA'
        = qM hA hNA - qM (isConnectedSkew_rotate hZ) hNZ' ∧
      toep N (uS hA * uS (isConnectedSkew_rotate hA))
        = toep N (uS hZ * uS (isConnectedSkew_rotate hZ)) := by
  refine ⟨?_, toep_wS_eq hA hZ h hNA⟩
  have hsum := qM_add_eq hA hZ h hNA hNA' hNZ hNZ'
  rw [sub_eq_sub_iff_add_eq_add, hsum]

/-! ## `eq:mixed-rules` -/

variable {F G : Diagram}

/-- **`eq:mixed-rules`.**  With `D = Q_G - Q_F` and `j = ℓ ≥ 1`, `(∂_{h_j} X) H_W` is the sum of
the linear terms
`Q_F Z^j D + D Z^j Q_F + [Q_F, M_{D e_j}] - M_{Q_F e_j} D - D M_{Q_{F*} e_j}`
and the quadratic terms `D Z^j D + [D, M_{D e_j}]`. -/
theorem mixed_rules (h : Coequal F G N) (ℓ : ℕ+) :
    dM ℓ h.xM * hankelW N (wS h.left)
      = (qM h.left h.span_left * toep N (PowerSeries.X ^ (ℓ : ℕ)) * h.dQ
          + h.dQ * toep N (PowerSeries.X ^ (ℓ : ℕ)) * qM h.left h.span_left
          + (qM h.left h.span_left * mcol (h.dQ *ᵥ eVec N ℓ)
              - mcol (h.dQ *ᵥ eVec N ℓ) * qM h.left h.span_left)
          - mcol (qM h.left h.span_left *ᵥ eVec N ℓ) * h.dQ
          - h.dQ * mcol (qM (isConnectedSkew_rotate h.left) h.span_leftT *ᵥ eVec N ℓ))
        + bForm ℓ h.dQ h.dQ := by
  -- differentiate `X H_W = D`
  have hleib : dM ℓ h.xM * hankelW N (wS h.left)
      = dM ℓ h.dQ - h.xM * dM ℓ (hankelW N (wS h.left)) := by
    rw [← h.xM_mul_hankelW, dM_mul, add_sub_cancel_right]
  -- `∂ H_W = H_W M_{∂ log W}`, written through `X = D H_W^{-1}`
  have hlog : h.xM * dM ℓ (hankelW N (wS h.left))
      = h.dQ * (mcol (qM h.left h.span_left *ᵥ eVec N ℓ)
          + mcol (qM (isConnectedSkew_rotate h.left) h.span_leftT *ᵥ eVec N ℓ)) := by
    have hd : dM ℓ (hankelW N (wS h.left))
        = (toep N (dS ℓ (wS h.left))).submatrix Fin.rev id := by
      rw [← dM_toep]; rfl
    have hcomp : hankelInv N (wS h.left) * dM ℓ (hankelW N (wS h.left))
        = toep N ((wS h.left)⁻¹ * dS ℓ (wS h.left)) := by
      rw [hd, ← toep_mul]
      have := Matrix.submatrix_mul_equiv (toep N (wS h.left)⁻¹) (toep N (dS ℓ (wS h.left))) id
        Fin.revPerm id
      simpa [hankelInv, Fin.revPerm] using this
    have hW : (wS h.left)⁻¹ * dS ℓ (wS h.left)
        = qS h.left ℓ + qS (isConnectedSkew_rotate h.left) ℓ := by
      rw [wS, dS_mul, PowerSeries.mul_inv_rev, qS, qS]
      have e1 := uS_mul_inv h.left
      have e2 := uS_mul_inv (isConnectedSkew_rotate h.left)
      linear_combination
        (dS ℓ (uS h.left) * (uS h.left)⁻¹) * e2
          + (dS ℓ (uS (isConnectedSkew_rotate h.left))
              * (uS (isConnectedSkew_rotate h.left))⁻¹) * e1
    have hcol : ∀ {B : Diagram} (hB : IsConnectedSkew B) (hNB : span B = N),
        mcol (qM hB hNB *ᵥ eVec N ℓ) = toep N (qS hB ℓ) := fun hB hNB => by
      rw [qM_mulVec_eVec, mcol_vec]
    rw [h.xM_eq, Matrix.mul_assoc, hcomp, hW, hcol, hcol]
    congr 1
    ext i j
    simp only [toep, of_apply, Matrix.add_apply, map_add]
    split_ifs <;> simp
  have hsplit : qM h.right h.span_right = qM h.left h.span_left + h.dQ := by
    rw [Coequal.dQ]; abel
  have hdD : dM ℓ h.dQ = bForm ℓ (qM h.left h.span_left) h.dQ
      + bForm ℓ h.dQ (qM h.left h.span_left) + bForm ℓ h.dQ h.dQ := by
    have : dM ℓ h.dQ = dM ℓ (qM h.right h.span_right) - dM ℓ (qM h.left h.span_left) := by
      rw [Coequal.dQ]
      ext i j
      simp only [dM, Matrix.map_apply, Matrix.sub_apply]
      rw [sub_eq_add_neg, dh_add, dh_neg, ← sub_eq_add_neg]
    rw [this, dM_qM, dM_qM, hsplit, bForm_add_left, bForm_add_right, bForm_add_right]
    abel
  rw [hleib, hlog, hdD]
  simp only [bForm, Matrix.mul_add]
  abel

end SkewExistenceAyb.EquationsEarly
