/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LastColumn.Data
import SkewExistenceAyb.ForceInputs.Incoming

/-!
# The directional derivative `∇_y` of `subsec:charge-derivative`

`∇_y = ∑_{t ≥ y} (1/G)[t - y] ∂_{h_t}` with `G = U_A U_{A*}`, for `y ≥ 1`.  Differentiating
`eq:individual` gives, on the kernel in exponent coordinates,
`∇_y C = C Z^y C - M_{C[·,y]} C - C M_{C_{A*}[·,y]}`, where `Z` is the lower shift.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewExistenceAyb SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ}

/-- The index of the `k`-th term of `∇_y`. -/
noncomputable def nablaIndex (y : ℕ+) (k : ℕ) : ℕ+ := ⟨y + k, by have := y.pos; omega⟩

/-- **`∇_y = ∑_{t = y}^{y+N} (1/G)[t - y] ∂_{h_t}`.** -/
noncomputable def nab (hA : IsConnectedSkew A) (N : ℕ) (y : ℕ+) (x : HField) : HField :=
  ∑ k ∈ range (N + 1), coeff k (wS hA)⁻¹ * dh (nablaIndex y k) x

/-- `∇_y` entrywise on a matrix. -/
noncomputable def nabM (hA : IsConnectedSkew A) (y : ℕ+)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField := M.map (nab hA N y)

theorem nabM_eq_sum (hA : IsConnectedSkew A) (y : ℕ+)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    nabM hA y M = ∑ k ∈ range (N + 1), coeff k (wS hA)⁻¹ • dM (nablaIndex y k) M := by
  ext i j
  simp only [nabM, nab, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dM]

theorem nabM_mul (hA : IsConnectedSkew A) (y : ℕ+)
    (M M' : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    nabM hA y (M * M') = nabM hA y M * M' + M * nabM hA y M' := by
  simp only [nabM_eq_sum, dM_mul, smul_add, sum_add_distrib, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]

theorem nabM_neg (hA : IsConnectedSkew A) (y : ℕ+)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) : nabM hA y (-M) = -nabM hA y M := by
  simp only [nabM_eq_sum, dM_neg, smul_neg, sum_neg_distrib]

theorem nabM_one (hA : IsConnectedSkew A) (y : ℕ+) :
    nabM hA y (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) = 0 := by
  simp only [nabM_eq_sum, dM_one, smul_zero, sum_const_zero]

/-- The series `∑_k (1/G)[k] z^{y+k}` agrees with `z^y / G` through `z^N`. -/
theorem toep_shift_sum (g : PowerSeries HField) {y : ℕ} :
    ∑ k ∈ range (N + 1), coeff k g • toep N (PowerSeries.X ^ (y + k))
      = toep N (PowerSeries.X ^ y * g) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toep, of_apply]
  split_ifs with ji
  swap
  · exact sum_eq_zero fun _ _ => mul_zero _
  have := i.isLt
  generalize hm : i.val - j.val = m
  have mN : m < N + 1 := by omega
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with ym
  · rw [sum_eq_single (m - y)]
    · rw [ite_eq_left (by omega)]
    · intro k _ hk
      rw [ite_eq_right (by omega)]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  · exact sum_eq_zero fun k _ => ite_eq_right (by omega)

/-- **`∇_y L_A = -L_A Z^y G^{-1} L_A`.** -/
theorem nabM_lM (hA : IsConnectedSkew A) (hN : span A = N) (y : ℕ+) :
    nabM hA y (lM hA hN)
      = -(lM hA hN * toep N (PowerSeries.X ^ (y : ℕ) * (wS hA)⁻¹) * lM hA hN) := by
  rw [nabM_eq_sum, ← toep_shift_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [dM_lM, smul_neg, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem wS_inv (hA : IsConnectedSkew A) :
    (wS hA)⁻¹ = (rightUnit hA)⁻¹ * (uS hA)⁻¹ :=
  PowerSeries.mul_inv_rev _ _

theorem constantCoeff_rightUnit (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (rightUnit hA) ≠ 0 := constantCoeff_uS _

/-- **`∇_y U_A = -L_A (z^y / U_{A*})`.** -/
theorem nab_vec_uS (hA : IsConnectedSkew A) (hN : span A = N) (y : ℕ+) :
    (fun i => nab hA N y (vec N (uS hA) i)) = -colSol hA hN y := by
  have d : ∀ (ℓ : ℕ+) (i : Fin (N + 1)), dh ℓ (vec N (uS hA) i)
      = -(lM hA hN *ᵥ (toep N (PowerSeries.X ^ (ℓ : ℕ)) *ᵥ vec N (uS hA))) i := by
    intro ℓ i
    have := congrFun (vec_dS_uS hA hN ℓ) i
    rw [← toep_mulVec_vec] at this
    simpa only [vec, dS, PowerSeries.coeff_mk, Pi.neg_apply] using this
  have series : PowerSeries.X ^ (y : ℕ) * (wS hA)⁻¹ * uS hA
      = (rightUnit hA)⁻¹ * PowerSeries.X ^ (y : ℕ) := by
    rw [wS_inv, mul_assoc, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA),
      mul_one, mul_comm]
  have sum : ∑ k ∈ range (N + 1), coeff k (wS hA)⁻¹
        • (lM hA hN *ᵥ (toep N (PowerSeries.X ^ ((y : ℕ) + k)) *ᵥ vec N (uS hA)))
      = colSol hA hN y := by
    unfold colSol
    rw [← series, ← toep_mulVec_vec, ← toep_shift_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
    exact sum_congr rfl fun k _ => by rw [smul_mulVec, mulVec_smul]
  funext i
  rw [Pi.neg_apply, ← sum, Finset.sum_apply]
  unfold nab
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [d, mul_neg]
  rfl

/-- The column series `C_A[·, y]`, through `z^N`. -/
noncomputable def columnSeries (hA : IsConnectedSkew A) (hN : span A = N) (y : ℕ) :
    PowerSeries HField :=
  PowerSeries.mk fun i => if i ≤ N then kernelEntry hA hN i y else 0

theorem vec_columnSeries (hA : IsConnectedSkew A) (hN : span A = N) {y : ℕ} (hy : y ≤ N) :
    vec N (columnSeries hA hN y) = -(toep N (uS hA)⁻¹ *ᵥ colSol hA hN y) := by
  funext i
  have := i.isLt
  rw [vec, columnSeries, PowerSeries.coeff_mk, ite_eq_left (by omega),
    kernelEntry_eq hA hN (by omega) hy]
  rfl

/-- The kernel in exponent coordinates: the matrix of `[C_A]_{i j}`. -/
noncomputable def kernelM (hA : IsConnectedSkew A) (hN : span A = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Matrix.of fun i j => kernelEntry hA hN i j

theorem kernelM_eq (hA : IsConnectedSkew A) (hN : span A = N) :
    kernelM hA hN = -(toep N (uS hA)⁻¹ * lM hA hN * toep N (rightUnit hA)⁻¹) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have col : (fun k => toep N (rightUnit hA)⁻¹ k j)
      = vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ j.val) :=
    funext fun k => toep_apply_col _ k _
  rw [kernelM, of_apply, kernelEntry_eq hA hN (by omega) (by omega), Matrix.mul_assoc, neg_apply]
  unfold colSol
  rw [← col]
  rfl

/-- `∇_y M_{1/U_A} = -M_{C_A[·,y]} M_{1/U_A}`. -/
theorem nabM_toep_inv (hA : IsConnectedSkew A) (hN : span A = N) (y : ℕ+) (hy : (y : ℕ) ≤ N) :
    nabM hA y (toep N (uS hA)⁻¹)
      = -(toep N (columnSeries hA hN y) * toep N (uS hA)⁻¹) := by
  have unit : toep N (uS hA) * toep N (uS hA)⁻¹ = 1 := by
    rw [toep_mul, uS_mul_inv, toep_one]
  have unit' : toep N (uS hA)⁻¹ * toep N (uS hA) = 1 := by rw [toep_comm, unit]
  -- `∇_y M_U = M_U M_{C[·,y]}`
  have du : nabM hA y (toep N (uS hA))
      = toep N (uS hA) * toep N (columnSeries hA hN y) := by
    have series : toep N (PowerSeries.mk fun n => nab hA N y (coeff n (uS hA)))
        = toep N (uS hA * columnSeries hA hN y) := by
      refine toep_congr fun n hn => ?_
      have e : vec N (PowerSeries.mk fun n => nab hA N y (coeff n (uS hA)))
          = vec N (uS hA * columnSeries hA hN y) := by
        rw [← toep_mulVec_vec, vec_columnSeries hA hN hy, mulVec_neg, mulVec_mulVec, unit,
          one_mulVec, ← nab_vec_uS hA hN y]
        funext i
        simp only [vec, PowerSeries.coeff_mk]
      exact congrFun e ⟨n, by omega⟩
    rw [toep_mul, ← series]
    ext i j
    simp only [nabM, map_apply, toep, of_apply, PowerSeries.coeff_mk]
    split_ifs
    · rfl
    · simp [nab, dh_zero]
  have h := congrArg (nabM hA y) unit
  rw [nabM_mul, nabM_one, du] at h
  have h' := congrArg (toep N (uS hA)⁻¹ * ·) h
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, unit', Matrix.one_mul] at h'
  exact eq_neg_of_add_eq_zero_right h'

/-- The unit `G` of `∇_y` is the same on the turned heading. -/
theorem wS_rotate (hA : IsConnectedSkew A) : wS (isConnectedSkew_rotate hA) = wS hA := by
  unfold wS
  rw [rotate_rotate_uS, mul_comm]

theorem nabM_rotate (hA : IsConnectedSkew A) (y : ℕ+)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    nabM (isConnectedSkew_rotate hA) y M = nabM hA y M := by
  unfold nabM nab
  rw [wS_rotate]

theorem columnSeries_rotate_rotate (hA : IsConnectedSkew A) :
    rightUnit (isConnectedSkew_rotate hA) = uS hA := rotate_rotate_uS hA

/-- **The derivative of `eq:individual`** (`subsec:charge-derivative`):
`∇_y C = C Z^y C - M_{C[·,y]} C - C M_{C_{A*}[·,y]}` for `1 ≤ y ≤ N`. -/
theorem nabla_kernel (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) (y : ℕ+) (hy : (y : ℕ) ≤ N) :
    nabM hA y (kernelM hA hN)
      = kernelM hA hN * toep N (PowerSeries.X ^ (y : ℕ)) * kernelM hA hN
        - toep N (columnSeries hA hN y) * kernelM hA hN
        - kernelM hA hN * toep N (columnSeries (isConnectedSkew_rotate hA) hN' y) := by
  have du := nabM_toep_inv hA hN y hy
  have dv := nabM_toep_inv (isConnectedSkew_rotate hA) hN' y hy
  rw [nabM_rotate] at dv
  change nabM hA y (toep N (rightUnit hA)⁻¹)
    = -(toep N (columnSeries (isConnectedSkew_rotate hA) hN' y) * toep N (rightUnit hA)⁻¹) at dv
  have Z : toep N (PowerSeries.X ^ (y : ℕ) * (wS hA)⁻¹)
      = toep N (rightUnit hA)⁻¹ * toep N (PowerSeries.X ^ (y : ℕ)) * toep N (uS hA)⁻¹ := by
    rw [toep_mul, toep_mul, wS_inv]
    congr 1
    ring
  have comm : toep N (columnSeries (isConnectedSkew_rotate hA) hN' y) * toep N (rightUnit hA)⁻¹
      = toep N (rightUnit hA)⁻¹ * toep N (columnSeries (isConnectedSkew_rotate hA) hN' y) :=
    toep_comm _ _
  rw [kernelM_eq, nabM_neg, nabM_mul, nabM_mul, du, dv, nabM_lM, comm, Z]
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
    neg_neg, sub_neg_eq_add]
  abel

end SkewExistenceAyb.ForceInputs
