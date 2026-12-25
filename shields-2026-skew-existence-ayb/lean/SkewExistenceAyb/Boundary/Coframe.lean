/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Chi

/-!
# The boundary inputs `U_A`, `V_A`

Formalizes `shields-2026-skew-existence-ayb.tex`, «The two boundary inputs», «Proper and whole
squares» (`sec:inputs`, `subsec:proper`).

`L_A` is the inverse of the proper square and `U_A = 1 - L_A H`.  Here `U_A` is characterized
directly: it is supported on `Y_A`, has `U_A(0) = 1`, and `V_A = H U_A` vanishes on the proper
tests `X_A \ {N}`.  Then `U_A[N] = 0` and `V_A[N] = χ_A`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix

/-- The complete letter `h_n` in the field `ℚ(h_1, h_2, …)`. -/
noncomputable def hK (n : ℕ) : HField := algebraMap Lambda HField (hPos n)

/-- `(H u)[k] = ∑_{j ≤ k} h_{k-j} u[j]`. -/
noncomputable def heat (u : ℕ → HField) (k : ℕ) : HField :=
  ∑ j ∈ Finset.range (k + 1), hK (k - j) * u j

/-- The defining properties of the input `U_A`. -/
structure IsInput (A : Diagram) (u : ℕ → HField) : Prop where
  /-- Supported on `Y_A`. -/
  support : ∀ k, k ∉ boundaryY A → u k = 0
  /-- The unit head. -/
  head : u 0 = 1
  /-- The proper tests. -/
  test : ∀ k ∈ boundaryX A, k ≠ span A → heat u k = 0

namespace Seats

variable {A : Diagram}

theorem x_le (S : Seats A) (i : Fin (S.rows + 1)) : S.x i ≤ span A := by
  rw [← S.x_last]; exact S.x_mono.monotone (Fin.le_last i)

theorem mem_boundaryX (S : Seats A) {k : ℕ} : k ∈ boundaryX A ↔ ∃ i, S.x i = k := by
  rw [← S.image_x]; simp

theorem mem_boundaryY (S : Seats A) {k : ℕ} : k ∈ boundaryY A ↔ ∃ i, S.y i = k := by
  rw [← S.image_y]; simp

theorem y_lt (S : Seats A) (i : Fin (S.rows + 1)) : S.y i < span A :=
  (S.y_lt_x i).trans_le (S.x_le i)

theorem y_succ_pos (S : Seats A) (j : Fin S.rows) : 0 < S.y j.succ := by
  have := S.y_mono (Fin.succ_pos j)
  omega

/-- On an input supported on `Y_A`, `H u` is the row of the whole Jacobi--Trudi matrix. -/
theorem heat_eq_sum (S : Seats A) {u : ℕ → HField} (hu : ∀ k, k ∉ boundaryY A → u k = 0)
    (k : ℕ) :
    heat u k = ∑ j, algebraMap Lambda HField (hh ((k : ℤ) - S.y j)) * u (S.y j) := by
  have h1 : heat u k
      = ∑ m ∈ (Finset.range (k + 1)).filter (· ∈ boundaryY A), hK (k - m) * u m := by
    rw [heat, Finset.sum_filter_of_ne]
    intro m _ hm
    by_contra h
    exact hm (by rw [hu m h, mul_zero])
  have h2 : (Finset.range (k + 1)).filter (· ∈ boundaryY A)
      = (Finset.univ.filter fun j => S.y j ≤ k).image S.y := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, S.mem_boundaryY, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm, j, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, j, rfl⟩
  rw [h1, h2, Finset.sum_image fun a _ b _ e => S.y_mono.injective e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← Nat.cast_sub h, hh_natCast]; rfl
  · rw [hh_of_neg (by omega), map_zero, zero_mul]

/-- The proper square over the field. -/
noncomputable def properMatrix (S : Seats A) : Matrix (Fin S.rows) (Fin S.rows) Lambda :=
  Matrix.of fun i j => hh ((S.properX i : ℤ) - S.properY j)

theorem det_properMatrix (S : Seats A) : S.properMatrix.det = S.properDet := rfl

/-- The forcing at column zero. -/
noncomputable def forcing (S : Seats A) (i : Fin S.rows) : Lambda := hPos (S.properX i)

/-- The cleared proper input: `D U_A` on the positive input seats. -/
noncomputable def numer (S : Seats A) : Fin S.rows → Lambda :=
  -(S.properMatrix.adjugate *ᵥ S.forcing)

theorem mulVec_numer (S : Seats A) :
    S.properMatrix *ᵥ S.numer = -(S.properDet • S.forcing) := by
  rw [numer, mulVec_neg, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
    det_properMatrix]

/-- The input `U_A`, built on a listing of the two supports. -/
noncomputable def input (S : Seats A) (k : ℕ) : HField :=
  if k = 0 then 1 else ∑ j, if S.y j.succ = k then
    algebraMap Lambda HField (S.numer j) / algebraMap Lambda HField S.properDet else 0

theorem input_zero (S : Seats A) : S.input 0 = 1 := by simp [input]

theorem input_succ (S : Seats A) (j : Fin S.rows) :
    S.input (S.y j.succ)
      = algebraMap Lambda HField (S.numer j) / algebraMap Lambda HField S.properDet := by
  rw [input, ite_eq_right (S.y_succ_pos j).ne', Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right]
    exact fun e => hij (Fin.succ_injective _ (S.y_mono.injective e))
  · simp

theorem input_support (S : Seats A) (k : ℕ) (hk : k ∉ boundaryY A) : S.input k = 0 := by
  have h0 : k ≠ 0 := fun e => hk (S.mem_boundaryY.mpr ⟨0, by rw [S.y_zero, e]⟩)
  rw [input, ite_eq_right h0]
  refine Finset.sum_eq_zero fun j _ => ite_eq_right fun e => hk (S.mem_boundaryY.mpr ⟨_, e⟩)

/-- `H u` on a proper test row, split into the forcing and the proper square. -/
theorem heat_properX (S : Seats A) {u : ℕ → HField} (hu : ∀ k, k ∉ boundaryY A → u k = 0)
    (h0 : u 0 = 1) (i : Fin S.rows) :
    heat u (S.properX i) = algebraMap Lambda HField (S.forcing i) +
      (S.properMatrix.map (algebraMap Lambda HField) *ᵥ fun j => u (S.y j.succ)) i := by
  rw [S.heat_eq_sum hu, Fin.sum_univ_succ, S.y_zero, h0, mul_one, Nat.cast_zero, sub_zero,
    hh_natCast]
  rfl

theorem properDet_map_ne_zero (S : Seats A) : algebraMap Lambda HField S.properDet ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr S.properDet_ne_zero

theorem isInput_input (S : Seats A) : IsInput A S.input := by
  refine ⟨S.input_support, S.input_zero, fun k hk hkN => ?_⟩
  obtain ⟨i, rfl⟩ := S.mem_boundaryX.mp hk
  obtain ⟨i, rfl⟩ : ∃ i' : Fin S.rows, i'.castSucc = i :=
    Fin.exists_castSucc_eq.mpr fun e => hkN (by rw [e, S.x_last])
  change heat S.input (S.properX i) = 0
  rw [S.heat_properX S.input_support S.input_zero]
  have e : (fun j : Fin S.rows => S.input (S.y j.succ)) = (algebraMap Lambda HField S.properDet)⁻¹ •
      (algebraMap Lambda HField ∘ S.numer) := by
    funext j
    rw [S.input_succ, div_eq_inv_mul]; rfl
  have h := (algebraMap Lambda HField).map_mulVec S.properMatrix S.numer i
  rw [S.mulVec_numer] at h
  rw [e, mulVec_smul, Pi.smul_apply, ← h, smul_eq_mul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    map_neg, map_mul]
  have := S.properDet_map_ne_zero
  field_simp
  ring

/-- **Uniqueness in the proper square.** -/
theorem eq_input (S : Seats A) {u : ℕ → HField} (hu : IsInput A u) : u = S.input := by
  have hsys : (fun j : Fin S.rows => u (S.y j.succ)) =
      fun j : Fin S.rows => S.input (S.y j.succ) := by
    have hdet : (S.properMatrix.map (algebraMap Lambda HField)).det ≠ 0 := by
      have := (algebraMap Lambda HField).map_det S.properMatrix
      rw [RingHom.mapMatrix_apply] at this
      rw [← this, det_properMatrix]
      exact S.properDet_map_ne_zero
    refine sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero hdet ?_)
    rw [mulVec_sub, sub_eq_zero]
    funext i
    have test : ∀ v : ℕ → HField, IsInput A v → heat v (S.properX i) = 0 := fun v hv =>
      hv.test _ (S.mem_boundaryX.mpr ⟨_, rfl⟩) (S.properX_lt i).ne
    have h1 := test u hu
    have h2 := test _ S.isInput_input
    rw [S.heat_properX hu.support hu.head] at h1
    rw [S.heat_properX S.input_support S.input_zero] at h2
    exact add_left_cancel (h1.trans h2.symm)
  funext k
  by_cases hk : k ∈ boundaryY A
  · obtain ⟨j, rfl⟩ := S.mem_boundaryY.mp hk
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rw [S.y_zero, hu.head, S.input_zero]
    · exact congrFun hsys j
  · rw [hu.support k hk, S.input_support k hk]

end Seats

/-- **The input `U_A`** of a connected skew diagram. -/
noncomputable def uA {A : Diagram} (hA : IsConnectedSkew A) : ℕ → HField :=
  (Classical.choice (nonempty_seats hA)).input

/-- **The output `V_A = H U_A`.** -/
noncomputable def vA {A : Diagram} (hA : IsConnectedSkew A) : ℕ → HField := heat (uA hA)

theorem isInput_uA {A : Diagram} (hA : IsConnectedSkew A) : IsInput A (uA hA) :=
  (Classical.choice (nonempty_seats hA)).isInput_input

theorem eq_uA {A : Diagram} (hA : IsConnectedSkew A) {u : ℕ → HField} (hu : IsInput A u) :
    u = uA hA :=
  (Classical.choice (nonempty_seats hA)).eq_input hu

theorem uA_eq_input {A : Diagram} (hA : IsConnectedSkew A) (S : Seats A) : uA hA = S.input :=
  S.eq_input (isInput_uA hA)

theorem uA_zero {A : Diagram} (hA : IsConnectedSkew A) : uA hA 0 = 1 := (isInput_uA hA).head

theorem vA_zero {A : Diagram} (hA : IsConnectedSkew A) : vA hA 0 = 1 := by
  simp [vA, heat, uA_zero, hK]

/-- `U_A` has no term at or beyond the span. -/
theorem uA_of_le {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : span A ≤ k) :
    uA hA k = 0 := by
  obtain ⟨S⟩ := nonempty_seats hA
  refine (isInput_uA hA).support k fun h => ?_
  obtain ⟨j, rfl⟩ := S.mem_boundaryY.mp h
  exact absurd (S.y_lt j) (not_lt.mpr hk)

theorem vA_test {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ∈ boundaryX A)
    (hkN : k ≠ span A) : vA hA k = 0 :=
  (isInput_uA hA).test k hk hkN

/-- **`V_A[N] = χ_A`**, the Schur complement. -/
theorem vA_span {A : Diagram} (hA : IsConnectedSkew A) : vA hA (span A) = chi hA := by
  obtain ⟨S⟩ := nonempty_seats hA
  set φ := algebraMap Lambda HField with hφ
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) HField :=
    (Matrix.of fun i j => hh ((S.x i : ℤ) - S.y j)).map φ with hM
  set w : Fin (S.rows + 1) → HField := fun j => uA hA (S.y j) with hw
  have hdet : M.det = φ (cellSchur A) := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, S.schur_eq]; rfl
  have hMw : M *ᵥ w = Pi.single (Fin.last S.rows) (vA hA (span A)) := by
    funext i
    have e : (M *ᵥ w) i = vA hA (S.x i) :=
      (S.heat_eq_sum (isInput_uA hA).support (S.x i)).symm
    rw [e]
    rcases eq_or_ne i (Fin.last S.rows) with rfl | hi
    · rw [Pi.single_eq_same, S.x_last]
    · rw [Pi.single_eq_of_ne hi]
      refine vA_test hA (S.mem_boundaryX.mpr ⟨_, rfl⟩) fun h => hi ?_
      exact S.x_mono.injective (h.trans S.x_last.symm)
  have hadj := congrFun (congrArg (M.adjugate *ᵥ ·) hMw) 0
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hadj
  have hw0 : w 0 = 1 := by simp only [hw, S.y_zero, uA_zero]
  have hcof : M.adjugate 0 (Fin.last S.rows)
      = φ (pderiv (lastLetter hA) (cellSchur A)) := by
    rw [adjugate_fin_succ_eq_det_submatrix, S.pderiv_cellSchur hA, Fin.val_last, Fin.val_zero,
      add_zero, map_mul]
    congr 1
    · simp
    · have e : M.submatrix (Fin.last S.rows).succAbove (0 : Fin (S.rows + 1)).succAbove
          = φ.mapMatrix S.properMatrix := by
        ext i j
        simp [hM, Fin.succAbove_last, Seats.properMatrix, Seats.properX, Seats.properY]
      rw [e, ← RingHom.map_det, S.det_properMatrix]
  rw [hw0, mul_one, hdet, hcof] at hadj
  have hne : φ (pderiv (lastLetter hA) (cellSchur A)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (S.pderiv_cellSchur_ne_zero hA)
  rw [chi, eq_div_iff hne, hadj, mul_comm]

end SkewExistenceAyb
