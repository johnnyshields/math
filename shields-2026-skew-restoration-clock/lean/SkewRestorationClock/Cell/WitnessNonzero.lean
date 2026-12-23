/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.WitnessAdmission

/-!
# A nonzero-head witness for `admission_of_cases`

The profile `wP` (row lengths `1, 2`, overlap `0`: the ribbon of span `3 = 2 + 1`, pitch `p = 2`,
width `w = 1`).  Its proper padded inverse is the single entry `1` at `(2, 2)`; the terminal head
`T_+` is `diag(1, 0)` (nonzero), the initial head `A_+` is zero.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix

/-- The profile with row lengths `1, 2` and overlap `0`. -/
def wP : Profile 1 where
  r := ![1, 2]
  g := ![0]
  r_pos := by intro i; fin_cases i <;> simp
  g_lt_castSucc := by intro j; fin_cases j; simp
  g_lt_succ := by intro j; fin_cases j; simp

theorem wP_zeta0 : wP.zeta 0 = 2 := by
  simp [Profile.zeta, wP]

theorem wP_zeta1 : wP.zeta 1 = 0 := wP.zeta_last

theorem wP_xi0 : wP.xi 0 = 3 := by
  change wP.zeta 0 + (wP.r 0 : ℤ) = 3
  rw [wP_zeta0]; simp [wP]

theorem wP_xi1 : wP.xi 1 = 2 := by
  change wP.zeta 1 + (wP.r 1 : ℤ) = 2
  rw [wP_zeta1]; simp [wP]

theorem wP_span : Prof.span wP = 3 := by
  unfold Prof.span
  rw [wP_xi0]; rfl

theorem wP_row : Prof.properRow wP 0 = (⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1)) := by
  apply Fin.ext
  simp only [Prof.properRow, Prof.rowIdx]
  have : (Fin.succ (0 : Fin 1) : Fin (1 + 1)) = 1 := rfl
  rw [this, wP_xi1]; rfl

theorem wP_col : Prof.properCol wP 0 = (⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1)) := by
  apply Fin.ext
  simp only [Prof.properCol, Prof.colIdx]
  have : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) = 0 := rfl
  rw [this, wP_zeta0]; rfl

/-- The proper padded inverse of `wP`: the single entry `1` at `(2, 2)`. -/
noncomputable def L0 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField :=
  Matrix.of fun i j => if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then 1 else 0

theorem wP_colSet : Finset.univ.image (Prof.properCol wP) =
    {(⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1))} := by
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact wP_col
  · rintro rfl; exact ⟨0, wP_col⟩

theorem wP_rowSet : Finset.univ.image (Prof.properRow wP) =
    {(⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1))} := by
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact wP_row
  · rintro rfl; exact ⟨0, wP_row⟩

theorem L0_padded : IsPaddedInverse (mulMat (Prof.span wP) jtSeries) (L0 _)
    {(⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1))}
    {(⟨2, by rw [wP_span]; omega⟩ : Fin (Prof.span wP + 1))} := by
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · have : (c : ℕ) ≠ 2 := fun h => hc (by simp [Fin.ext_iff, h])
    simp [L0, this]
  · have : (i : ℕ) ≠ 2 := fun h => hi (by simp [Fin.ext_iff, h])
    simp [L0, this]
  · simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [L0]
    exact constantCoeff_jtSeries
  · simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [L0]
    exact constantCoeff_jtSeries

theorem wP_inverse : Prof.properPaddedInverse wP = L0 (Prof.span wP) := by
  have h := Prof.isPaddedInverse_properPaddedInverse wP
  rw [wP_colSet, wP_rowSet] at h
  exact h.unique L0_padded

/-! ### The coefficients at `m = 3` -/

section Concrete

variable {m : ℕ} (hm : m = 3)
include hm

omit hm in
theorem L0_row_zero (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 2) (j : Fin (m + 1)) : L0 m i j = 0 := by
  simp [L0, hi]

omit hm in
theorem unitU_coeff_zero : coeff 0 (unitU m (L0 m) jtSeries) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_unitU _ _ (fun l => L0_row_zero 0 (by simp) l)

theorem unitU_coeff_one : coeff 1 (unitU m (L0 m) jtSeries) = 0 := by
  subst hm
  unfold unitU
  rw [map_sub, coeff_one,
    coeff_ofVec_of_lt _ (by omega : 1 < 3 + 1)]
  simp [Matrix.mulVec, dotProduct, L0, Fin.sum_univ_succ]

theorem unitU'_coeff_zero : coeff 0 (unitU m (antiT (L0 m)) jtSeries) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  refine constantCoeff_unitU _ _ (fun l => ?_)
  subst hm
  simp [antiT_apply, L0]

theorem unitU'_coeff_one :
    coeff 1 (unitU m (antiT (L0 m)) jtSeries) = - coeff 1 jtSeries := by
  subst hm
  unfold unitU
  rw [map_sub, coeff_one,
    coeff_ofVec_of_lt _ (by omega : 1 < 3 + 1)]
  simp [Matrix.mulVec, dotProduct, antiT_apply, L0, Fin.sum_univ_succ]

theorem inv_coeff_zero : coeff 0 (unitU m (L0 m) jtSeries)⁻¹ = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← coeff_zero_eq_constantCoeff_apply, unitU_coeff_zero, inv_one]

theorem inv_coeff_one : coeff 1 (unitU m (L0 m) jtSeries)⁻¹ = 0 := by
  have hU : constantCoeff (unitU m (L0 m) jtSeries) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, unitU_coeff_zero]; exact one_ne_zero
  have h := congrArg (coeff 1) (PowerSeries.inv_mul_cancel _ hU)
  rw [coeff_mul] at h
  simp [Finset.Nat.antidiagonal_succ, unitU_coeff_zero, unitU_coeff_one hm,
    inv_coeff_zero hm] at h
  exact h

theorem boardW_coeff_zero : coeff 0 (boardW m (L0 m) jtSeries) = 1 := by
  unfold boardW wOf
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    unitU_coeff_zero, unitU'_coeff_zero hm]
  have : coeff 0 (jtSeries : LambdaField⟦X⟧) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  rw [this]; norm_num

theorem boardW_coeff_one : coeff 1 (boardW m (L0 m) jtSeries) = 0 := by
  unfold boardW wOf
  have h0 : coeff 0 (jtSeries : LambdaField⟦X⟧) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_mul, h0, unitU_coeff_zero, unitU_coeff_one hm,
    unitU'_coeff_zero hm, unitU'_coeff_one hm]

theorem rho_eq : rhoRow 1 (boardW m (L0 m) jtSeries) = ![0, 1] := by
  ext j
  fin_cases j
  · simp [rhoRow, boardW_coeff_one hm]
  · simp [rhoRow, boardW_coeff_zero hm]

theorem gram_eq : gram 1 (boardW m (L0 m) jtSeries) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Operators.gram, boardW_coeff_one hm, boardW_coeff_zero hm]

theorem valueV_coeff_zero : coeff 0 (valueV m (L0 m) jtSeries) = 1 := by
  unfold valueV
  have h0 : coeff 0 (jtSeries : LambdaField⟦X⟧) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, h0, unitU_coeff_zero, one_mul]

theorem headA_eq : headA m 1 (L0 m) jtSeries = 0 := by
  have := hm
  subst hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [headA, Operators.blk, Operators.ext, projOp_eq, Matrix.mul_apply, Fin.sum_univ_succ,
      mulMat, L0]

theorem headT_eq : headT m 1 2 (L0 m) jtSeries = !![1, 0; 0, 0] := by
  have h0 := inv_coeff_zero hm
  have h1 := inv_coeff_one hm
  have hv := valueV_coeff_zero hm
  subst hm
  ext i j
  unfold headT
  rw [projOp_eq]
  generalize unitU 3 (L0 3) jtSeries = U at *
  generalize valueV 3 (L0 3) jtSeries = V at *
  fin_cases i <;> fin_cases j <;>
    simp [Operators.blk, Operators.ext, Matrix.mul_apply, Fin.sum_univ_succ,
      mulMat, L0, h0, h1, hv]

end Concrete

/-! ### The end heads and the two-starts case -/

theorem gram_inv : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) LambdaField)⁻¹ = !![0, 1; 1, 0] :=
  Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem adj_diag01 {m : ℕ} (hm : m = 3) :
    adj (gram 1 (boardW m (L0 m) jtSeries)) !![0, 0; 0, 1] = !![1, 0; 0, 0] := by
  rw [adj, gram_eq hm, gram_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Matrix.vecMul, dotProduct]

theorem adj_diag10 {m : ℕ} (hm : m = 3) :
    adj (gram 1 (boardW m (L0 m) jtSeries)) !![1, 0; 0, 0] = !![0, 0; 0, 1] := by
  rw [adj, gram_eq hm, gram_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Matrix.vecMul, dotProduct]

theorem neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-- The end heads of the witness: `A_+ = 0`, `T_+ = diag(1, 0)`, `A_- = diag(0, 1)`, `T_- = 0`. -/
noncomputable def endP (m : ℕ) (hm : m = 3) :
    EndHeads LambdaField 1 (boardW m (L0 m) jtSeries) where
  A := fun σ => if σ = 1 then 0 else !![0, 0; 0, 1]
  T := fun σ => if σ = 1 then !![1, 0; 0, 0] else 0
  turn := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [adj_diag01 hm]
    · have : adj (gram 1 (boardW m (L0 m) jtSeries))
          (0 : Matrix (Fin 2) (Fin 2) LambdaField) = 0 := by
        simp [adj]
      simpa [neg_one_ne_one] using this.symm
  paired := fun x hx => by
    rw [rho_eq hm] at hx
    have h1 : x 1 = 0 := by simpa [dotProduct, Fin.sum_univ_succ] using hx
    refine ⟨-x 0, ?_⟩
    funext i
    fin_cases i <;> simp [neg_one_ne_one, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e0, h1]

theorem e0_eq : (e0 1 : Fin 2 → LambdaField) = ![1, 0] := by
  ext i; fin_cases i <;> simp [e0]

theorem endP_A_one (m : ℕ) (hm : m = 3) : (endP m hm).A 1 = 0 := by simp [endP]
theorem endP_T_one (m : ℕ) (hm : m = 3) : (endP m hm).T 1 = !![1, 0; 0, 0] := by simp [endP]

/-- The two-starts case holds for the end heads of the witness. -/
theorem endP_twoStarts (m : ℕ) (hm : m = 3) : TwoStartsCase (endP m hm) := by
  intro u hu
  rw [rho_eq hm] at hu
  have hu1 : u 1 = 0 := by simpa [dotProduct, Fin.sum_univ_succ] using hu
  refine ⟨{
    D := (0 : DerL)
    χ := 1
    ℓ := 0
    b := fun σ => if σ = 1 then 0 else ![0, 1]
    χ_ne := one_ne_zero
    fix_χ := by simp
    fix_u := fun i => by simp
    fix_A := fun σ i j => by simp
    fix_T := fun σ i j => by simp
    fix_ρ := fun i => by simp
    fix_G := fun i j => by simp
    dot_b := fun σ => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · funext i
        fin_cases i <;>
          simp [dv, EndHeads.Δ, endP, readRow, rowOf, gram_eq hm, neg_one_ne_one, e0_eq,
            Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu1]
      · funext i
        fin_cases i <;>
          simp [dv, EndHeads.Δ, endP, readRow, rowOf, gram_eq hm, neg_one_ne_one, e0_eq,
            Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu1]
    sum_AQ := fun x => by
      refine ⟨-x 0, ?_⟩
      rw [rho_eq hm]
      funext i
      fin_cases i <;>
        simp [EndHeads.Δ, endP, neg_one_ne_one, e0, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ]
    const := fun x _ => by
      have : ∀ v : Fin (1 + 1) → LambdaField, dv (0 : DerL) v = 0 :=
        fun v => by funext i; simp [dv]
      rw [this]
      exact inKe_zero }⟩

theorem wP_heights : heightB wP.cells 1 = 1 := by
  have hX : ∀ k : ℕ, wordX wP.cells k = if k = 3 ∨ k = 2 then 1 else 0 := by
    intro k
    rw [Prof.wordX_cells]
    have : (∃ i : Fin (1 + 1), wP.xi i = (k : ℤ)) ↔ (k = 3 ∨ k = 2) := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · left; have := wP_xi0; simp at hi; omega
        · right; have := wP_xi1; simp at hi; omega
      · rintro (h | h)
        · exact ⟨0, by rw [wP_xi0, h]; rfl⟩
        · exact ⟨1, by rw [wP_xi1, h]; rfl⟩
    simp only [this]
  have hY : ∀ k : ℕ, wordY wP.cells k = if k = 2 ∨ k = 0 then 1 else 0 := by
    intro k
    rw [Prof.wordY_cells]
    have : (∃ i : Fin (1 + 1), wP.zeta i = (k : ℤ)) ↔ (k = 2 ∨ k = 0) := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · left; have := wP_zeta0; simp at hi; omega
        · right; have := wP_zeta1; simp at hi; omega
      · rintro (h | h)
        · exact ⟨0, by rw [wP_zeta0, h]; rfl⟩
        · exact ⟨1, by rw [wP_zeta1, h]; rfl⟩
    simp only [this]
  unfold heightB wordHeight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hX, hY]
  norm_num

/-- The end heads for the proper padded inverse of `wP` (equal to `L0`). -/
noncomputable def endP' (L : Matrix (Fin (Prof.span wP + 1)) (Fin (Prof.span wP + 1)) LambdaField)
    (hL : L = L0 _) : EndHeads LambdaField 1 (boardW (Prof.span wP) L jtSeries) := by
  subst hL
  exact endP _ wP_span

theorem endP'_A (L : Matrix (Fin (Prof.span wP + 1)) (Fin (Prof.span wP + 1)) LambdaField)
    (hL : L = L0 _) : (endP' L hL).A 1 = headA (Prof.span wP) 1 L jtSeries := by
  subst hL
  rw [headA_eq wP_span]
  exact endP_A_one _ wP_span

theorem endP'_T (L : Matrix (Fin (Prof.span wP + 1)) (Fin (Prof.span wP + 1)) LambdaField)
    (hL : L = L0 _) : (endP' L hL).T 1 = headT (Prof.span wP) 1 2 L jtSeries := by
  subst hL
  rw [headT_eq wP_span]
  exact endP_T_one _ wP_span

theorem endP'_twoStarts (L : Matrix (Fin (Prof.span wP + 1)) (Fin (Prof.span wP + 1)) LambdaField)
    (hL : L = L0 _) : TwoStartsCase (endP' L hL) := by
  subst hL
  exact endP_twoStarts _ wP_span

/-- The terminal head of the witness is nonzero. -/
theorem wP_headT_ne_zero :
    headT (Prof.span wP) 1 2 (Prof.properPaddedInverse wP) jtSeries ≠ 0 := by
  rw [wP_inverse, headT_eq wP_span]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- **Non-vacuity of `admission_of_cases` with a nonzero head.**  The hypotheses hold for the
ribbon `wP.cells` of span `3`, pitch `2`, width `1`, whose terminal head `T_+ = diag(1, 0)` is
nonzero, with the two-starts case; the conclusion is the legal mark. -/
theorem admission_instance_nonzero : AdmitsLegalMark 2 1 wP.cells := by
  have h1 := wP_heights
  exact admission_of_cases wP (p := 2) (w := 1) (by norm_num) (by norm_num)
    wP.isConnectedSkew_cells wP_span h1 (by simpa using h1)
    (endP' _ wP_inverse) (endP'_A _ wP_inverse) (endP'_T _ wP_inverse)
    (Or.inr (Or.inl (endP'_twoStarts _ wP_inverse)))

end SkewRestorationClock.Cell
