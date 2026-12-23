/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Algebra
import SkewCoframeRigidity.Transfer.Cuts

/-!
# The signed-corner factorization across two height-one cuts

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`).

For a normalized diagram with height one at the cuts `l ≤ u` and nonsingular proper matrix,
the proper matrix is block triangular for the intervals `[0,l]`, `(l,u]`, `(u,M]` and the
Jacobi–Trudi determinant factors as
`s_D = (-1)^{r-1} det T_L det T_{D,m} det T_R · (h_M + outer - ρ_D)`, the terminal value being
`h_M` plus the outer term minus the transfer `ρ_D` of `sc:whole-terminal-transfer`.  The
quantities `T_L, T_R, f_L, f_R, a, c, R` use only flags outside `(l,u]`; the factorization
holds for arbitrary letters over a field.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

variable {L : Type*} {n : ℕ}

/-- The top row of the complete matrix on the proper columns: `(h_{M - y_j})`. -/
def topRowOf [Zero L] (h : ℕ → L) (D : BetaDiagram (n + 1)) : Fin n → L :=
  fun j => letterOf h (D.row 0 - D.col j.castSucc)

section Defs

variable [Field L] (l u : ℤ) (h : ℕ → L) (D : BetaDiagram (n + 1))

/-- The left diagonal block `T_L`, the proper rows and columns in `[0,l]`. -/
noncomputable def leftBlock :
    Matrix (BlockIdx (rowBlock l u D) 0) (BlockIdx (rowBlock l u D) 0) L :=
  cross (properMatrixOf h D) (rowBlock l u D) 0 0

/-- The middle diagonal block `T_{D,m}`, the proper rows and columns in `(l,u]`. -/
noncomputable def middleBlock :
    Matrix (BlockIdx (rowBlock l u D) 1) (BlockIdx (rowBlock l u D) 1) L :=
  cross (properMatrixOf h D) (rowBlock l u D) 1 1

/-- The right diagonal block `T_R`, the proper rows and columns in `(u,M]`. -/
noncomputable def rightBlock :
    Matrix (BlockIdx (rowBlock l u D) 2) (BlockIdx (rowBlock l u D) 2) L :=
  cross (properMatrixOf h D) (rowBlock l u D) 2 2

/-- The determinant `det T_{D,m}` of the middle block. -/
noncomputable def middleDet : L := (middleBlock l u h D).det

/-- The transfer `ρ_D` of `sc:whole-terminal-transfer`. -/
noncomputable def wholeTransfer : L :=
  transfer (properMatrixOf h D) (topVecOf h D) (topRowOf h D) (rowBlock l u D)

/-- The part `(a - c T_R⁻¹ R) u_L - c T_R⁻¹ f_R` of the normalized terminal value, independent of
the middle flags. -/
noncomputable def outerValue : L :=
  outerTerm (properMatrixOf h D) (topVecOf h D) (topRowOf h D) (rowBlock l u D)

end Defs

section Factorization

variable {l u : ℤ} {D : BetaDiagram (n + 1)}

/-- With square diagonal blocks, an entry of the proper matrix vanishes from a later row block
into an earlier column block. -/
theorem properMatrixOf_eq_zero_of_rowBlock_lt [Zero L] (h : ℕ → L)
    (hsq : rowBlock l u D = colBlock l u D) (i j : Fin n)
    (hij : rowBlock l u D i < rowBlock l u D j) : properMatrixOf h D i j = 0 := by
  have hj : colBlock l u D j = rowBlock l u D j := (congrFun hsq j).symm
  have : D.row i.succ < D.col j.castSucc := by
    apply lt_of_cutBlock_lt l u
    exact (show cutBlock l u (D.row i.succ) < cutBlock l u (D.col j.castSucc) from by
      have : colBlock l u D j = cutBlock l u (D.col j.castSucc) := rfl
      rw [← this, hj]; exact hij)
  simp only [properMatrixOf, Matrix.of_apply]
  exact letterOf_of_neg h (by omega)

variable [Field L] (h : ℕ → L)

/-- The pairing of the terminal row with the coframe coefficients, and the top quotient. -/
theorem topQuotientOf_eq_dotProduct (D : BetaDiagram (n + 1)) :
    topQuotientOf h D = h (span D) + topRowOf h D ⬝ᵥ coframeVecOf h D := by
  unfold topQuotientOf seriesOf
  rw [coframeOf_eq_uniPoly, coeff_span, ← letterOf_natCast h (span D), span_cast D]
  congr 1
  simp only [dotProduct, topRowOf, mul_comm]

include h in
/-- The signed proper corner is the signed product of the three diagonal blocks. -/
theorem cornerOf_eq_blocks (hD : D.Normalized) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1) (hu : boundaryHeight D u = 1) :
    cornerOf h D = (-1) ^ n * ((leftBlock l u h D).det * middleDet l u h D *
      (rightBlock l u h D).det) := by
  have hsq := rowBlock_eq_colBlock hD hl0 hlu huM hl hu
  have hzero := properMatrixOf_eq_zero_of_rowBlock_lt (D := D) h hsq
  rw [cornerOf, det_threeBlock (properMatrixOf h D) (rowBlock l u D) hzero]
  rfl

include h in
/-- The three diagonal blocks of a nonsingular proper matrix are nonsingular.

**Differs from the paper's route.**  The paper reads nonsingularity of each diagonal block off its
weakly feasible sorted diagonal.  Here the proper matrix is block triangular, so its determinant
is the product of the three block determinants; the hypothesis `det T ≠ 0` (supplied for
connected diagrams by the corner-polynomial nonvanishing) forces each factor nonzero. -/
theorem blocks_det_ne_zero (hD : D.Normalized) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1) (hu : boundaryHeight D u = 1)
    (hT : (properMatrixOf h D).det ≠ 0) :
    (leftBlock l u h D).det ≠ 0 ∧ middleDet l u h D ≠ 0 ∧ (rightBlock l u h D).det ≠ 0 := by
  have hsq := rowBlock_eq_colBlock hD hl0 hlu huM hl hu
  have hzero := properMatrixOf_eq_zero_of_rowBlock_lt (D := D) h hsq
  have hne := hT
  rw [det_threeBlock (properMatrixOf h D) (rowBlock l u D) hzero] at hne
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul
    (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩

include h in
/-- The normalized terminal row value `[HG]_M` is `h_M` plus the outer term minus the transfer
`ρ_D`: the display preceding `sc:whole-terminal-transfer`. -/
theorem topQuotientOf_eq_blocks (hD : D.Normalized) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1) (hu : boundaryHeight D u = 1)
    (hT : (properMatrixOf h D).det ≠ 0) :
    topQuotientOf h D = h (span D) + outerValue l u h D - wholeTransfer l u h D := by
  have hsq := rowBlock_eq_colBlock hD hl0 hlu huM hl hu
  have hzero := properMatrixOf_eq_zero_of_rowBlock_lt (D := D) h hsq
  obtain ⟨h0, h1, h2⟩ := blocks_det_ne_zero h hD hl0 hlu huM hl hu hT
  rw [topQuotientOf_eq_dotProduct, add_sub_assoc]
  congr 1
  exact dotProduct_solution (properMatrixOf h D) (topVecOf h D) (topRowOf h D) (rowBlock l u D)
    hzero h0 h1 h2 (coframeVecOf h D) (properMatrix_mulVec_coframeVecOf h D hT)

include h in
/-- **Signed-corner factorization.**  For a normalized diagram with height one at the cuts
`l ≤ u` and nonsingular proper matrix, `s_D = (-1)^{r-1} det T_L det T_{D,m} det T_R ·
(h_M + outer - ρ_D)`. -/
theorem schurOf_eq_blocks (hD : D.Normalized) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1) (hu : boundaryHeight D u = 1)
    (hT : (properMatrixOf h D).det ≠ 0) :
    schurOf h D = (-1) ^ n * ((leftBlock l u h D).det * middleDet l u h D *
        (rightBlock l u h D).det) * (h (span D) + outerValue l u h D - wholeTransfer l u h D) := by
  have hsq := rowBlock_eq_colBlock hD hl0 hlu huM hl hu
  have hzero := properMatrixOf_eq_zero_of_rowBlock_lt (D := D) h hsq
  have hdet := det_threeBlock (properMatrixOf h D) (rowBlock l u D) hzero
  have hne := hT
  rw [hdet] at hne
  have h2 := right_ne_zero_of_mul hne
  have h01 := left_ne_zero_of_mul hne
  have h1 := right_ne_zero_of_mul h01
  have h0 := left_ne_zero_of_mul h01
  have hsol := dotProduct_solution (properMatrixOf h D) (topVecOf h D) (topRowOf h D)
    (rowBlock l u D) hzero h0 h1 h2 (coframeVecOf h D)
    (properMatrix_mulVec_coframeVecOf h D hT)
  rw [schurOf_eq_cornerOf_mul_topQuotientOf h D hT, cornerOf, hdet, topQuotientOf_eq_dotProduct,
    hsol]
  unfold leftBlock middleDet middleBlock rightBlock outerValue wholeTransfer
  ring

end Factorization

end SkewCoframeRigidity.Transfer
