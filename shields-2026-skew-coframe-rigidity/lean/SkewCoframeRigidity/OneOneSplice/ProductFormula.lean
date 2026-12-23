/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Cap
import SkewCoframeRigidity.FixedCap.Reduction
import SkewCoframeRigidity.FixedCap.StageOne

/-!
# The product formula for the `11`-splice

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-observation`, `sc:11-product`).  For a literal right `11`-cap `K` at the span `a` of a
connected normalized `B`,
`s_{K ⋆ B} = (-1)^{n+k} det T_B det T_K [z^e] H W_K G_B`,
where `W_K` has coefficient one at exponent zero and the entries of `-(h_{e-y})_y T_K^{-1}` at
the exponents `e - x`.  The coefficients of `W_K` depend only on raw letters of index at most
`e - a`.

The cap enters through the normalized diagram `RightCap.diagram` (rows and columns translated by
`a - 1`), whose complete left coframe is `W_K`; the entries `h_{x-y}` are translation invariant.
The identity holds for letters in any field with `h 0` arbitrary (`schurOf_splice`), for the
coherent letters (`schurOf_splice_coh`, with the explicit sign form
`schurOf_splice_coh_sign`), and for the physical letters (`algebraMap_schur_splice_phys`).

Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial Matrix
open scoped Polynomial Matrix

variable {a k n : ℕ}

/-! ### The normalized diagram of a cap -/

/-- The cap as a normalized beta diagram: the flags `X_K`, `Y_K` translated by `a - 1`, with the
extra last column zero.  Only its proper data enter the left coframe, and these are translation
invariant. -/
def RightCap.diagram (K : RightCap a k) : BetaDiagram (k + 1) where
  row i := K.row i - ((a : ℤ) - 1)
  col i := if h : i.val < k then K.col ⟨i.val, h⟩ - ((a : ℤ) - 1) else 0
  row_strictAnti := fun i j hij => by
    have := K.row_strictAnti hij
    simp only
    omega
  col_strictAnti := fun i j hij => by
    have hij' : i.val < j.val := hij
    by_cases hj : j.val < k
    · have hi : i.val < k := by omega
      simp only [hi, hj, dite_true]
      have := K.col_strictAnti (show (⟨i.val, hi⟩ : Fin k) < ⟨j.val, hj⟩ from hij')
      omega
    · have hi : i.val < k := by omega
      simp only [hi, hj, dite_true, dite_false]
      have := K.col_ge ⟨i.val, hi⟩
      omega
  row_nonempty := fun i => by
    by_cases hi : i.val < k
    · simp only [hi, dite_true]
      have := K.col_lt_row ⟨i.val, hi⟩
      have e : (Fin.castSucc (⟨i.val, hi⟩ : Fin k)) = i := Fin.ext rfl
      rw [e] at this
      omega
    · simp only [hi, dite_false]
      have := K.row_gt i
      omega

namespace RightCap

variable (K : RightCap a k)

@[simp] theorem diagram_row (i : Fin (k + 1)) : K.diagram.row i = K.row i - ((a : ℤ) - 1) := rfl

theorem diagram_col_of_lt (j : Fin k) :
    K.diagram.col j.castSucc = K.col j - ((a : ℤ) - 1) := by
  change (if h : (j.castSucc).val < k then _ else _) = _
  simp [j.isLt]

theorem diagram_isNorm : IsNorm K.diagram := by
  change (if h : (Fin.last k).val < k then _ else _) = 0
  simp

theorem diagram_row_zero : K.diagram.row 0 = K.terminal - ((a : ℤ) - 1) := rfl

variable {L : Type*}

theorem properMatrixOf_diagram [Zero L] (h : ℕ → L) :
    properMatrixOf h K.diagram = Matrix.of fun i j => letterOf h (K.row i.succ - K.col j) := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, diagram_row, diagram_col_of_lt]
  congr 1
  ring_nf

theorem topRowOf_diagram [Zero L] (h : ℕ → L) (j : Fin k) :
    topRowOf h K.diagram j = letterOf h (K.row 0 - K.col j) := by
  simp only [topRowOf, diagram_row, diagram_col_of_lt]
  congr 1
  ring_nf

theorem leftExp_diagram (i : Fin k) : leftExp K.diagram i = (K.row 0 - K.row i.succ).toNat := by
  simp only [leftExp, diagram_row]
  congr 1
  ring_nf

theorem cornerBoard_diagram :
    K.diagram.cornerBoard = betaBoard (fun i : Fin k => K.row i.succ) K.col := by
  ext i j
  simp only [BetaDiagram.cornerBoard, betaBoard, Matrix.of_apply, diagram_row,
    diagram_col_of_lt]
  congr 2
  ring_nf

/-- The coherent proper matrix of the cap diagram is nonsingular: it is the physical `T_K`. -/
theorem properDet_diagram_ne_zero : (properMatrixOf cohLetters K.diagram).det ≠ 0 := by
  rw [properMatrix_cohLetters, ← RingHom.map_det]
  refine (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 ?_
  intro hz
  have := physSpec_properDet K.diagram
  rw [hz, map_zero, BetaDiagram.cornerPolynomial, cornerBoard_diagram] at this
  exact K.nonsingular (physInclude_injective (by rw [← this, map_zero]))

theorem cornerOf_diagram_ne_zero : cornerOf cohLetters K.diagram ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) K.properDet_diagram_ne_zero

/-- The paper's `W_K`: coefficient one at exponent zero and the entries of
`-(h_{e-y})_y T_K⁻¹` at the exponents `e - x`, `x ∈ X_K ∖ {e}`. -/
noncomputable def W : CohField[X] := leftCoframe K.diagram

theorem W_coeff_zero : K.W.coeff 0 = 1 := leftCoframe_coeff_zero K.diagram

/-- The coefficients of `W_K` use only raw letters of index at most `e - a`. -/
theorem W_coeff_mem (s : ℕ) : K.W.coeff s ∈ letterField (K.terminal - a + 1).toNat := by
  refine leftCoframe_coeff_mem K.diagram K.diagram_isNorm ?_ s
  have := K.terminal_gt
  rw [diagram_row_zero]
  omega

end RightCap


/-! ### The splice matrix -/

section Entries

variable {L : Type*} [Zero L] (h : ℕ → L) (K : RightCap a k) (B : BetaDiagram (n + 1))
  (hB : B.row 0 = a)

/-- The matrix of the `11`-splice. -/
noncomputable abbrev spliceMat : Matrix (Fin (k + n + 1)) (Fin (k + n + 1)) L :=
  fullMatrixOf h (splice K B hB)

variable {h K B hB}

theorem N_tl (i j : Fin (k + n + 1)) (i' : Fin (k + 1)) (j' : Fin k)
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    spliceMat h K B hB i j = letterOf h (K.row i' - K.col j') := by
  have e1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = i' := Fin.ext hi
  have e2 : (⟨j.val, by omega⟩ : Fin k) = j' := Fin.ext hj
  simp only [spliceMat, fullMatrixOf, Matrix.of_apply, splice]
  rw [spliceRow_top K B i (by omega), spliceCol_top K B j (by omega), e1, e2]

theorem N_tr (i j : Fin (k + n + 1)) (i' : Fin (k + 1)) (j' : Fin (n + 1))
    (hi : i.val = i'.val) (hj : j.val = k + j'.val) :
    spliceMat h K B hB i j = letterOf h (K.row i' - B.col j') := by
  have e1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = i' := Fin.ext hi
  have e2 : (⟨j.val - k, by omega⟩ : Fin (n + 1)) = j' := Fin.ext (by simp only; omega)
  simp only [spliceMat, fullMatrixOf, Matrix.of_apply, splice]
  rw [spliceRow_top K B i (by omega), spliceCol_bot K B j (by omega), e1, e2]

theorem N_bl (i j : Fin (k + n + 1)) (i' : Fin (n + 1)) (j' : Fin k)
    (hi : i.val = k + i'.val) (hi0 : 0 < i'.val) (hj : j.val = j'.val) :
    spliceMat h K B hB i j = 0 := by
  have e1 : (⟨i.val - k, by omega⟩ : Fin (n + 1)) = i' := Fin.ext (by simp only; omega)
  have e2 : (⟨j.val, by omega⟩ : Fin k) = j' := Fin.ext hj
  simp only [spliceMat, fullMatrixOf, Matrix.of_apply, splice]
  rw [spliceRow_bot K B i (by omega), spliceCol_top K B j (by omega), e1, e2]
  apply letterOf_neg_eq
  have h1 := row_lt_of_pos hB hi0
  have h2 := K.col_ge j'
  omega

theorem N_br (i j : Fin (k + n + 1)) (i' j' : Fin (n + 1))
    (hi : i.val = k + i'.val) (hi0 : 0 < i'.val) (hj : j.val = k + j'.val) :
    spliceMat h K B hB i j = letterOf h (B.row i' - B.col j') := by
  have e1 : (⟨i.val - k, by omega⟩ : Fin (n + 1)) = i' := Fin.ext (by simp only; omega)
  have e2 : (⟨j.val - k, by omega⟩ : Fin (n + 1)) = j' := Fin.ext (by simp only; omega)
  simp only [spliceMat, fullMatrixOf, Matrix.of_apply, splice]
  rw [spliceRow_bot K B i (by omega), spliceCol_bot K B j (by omega), e1, e2]

end Entries

section Sums

variable {L : Type*} [CommRing L] {h : ℕ → L} {K : RightCap a k} {B : BetaDiagram (n + 1)}
  {hB : B.row 0 = a}

/-- The combined top row, for a column in which the splice entries of the top block are
given by `f`. -/
theorem rowSum (w : Fin k → L) (x : Fin (k + n + 1)) (f : Fin (k + 1) → L)
    (hf : ∀ i : Fin (k + 1), spliceMat h K B hB (Fin.castLE (by omega) i) x = f i) :
    ∑ i, rowWeights w i * spliceMat h K B hB i x = f 0 + ∑ i : Fin k, w i * f i.succ := by
  rw [sum_split]
  have h2 : ∀ i : Fin n, rowWeights (b := n) w
      (⟨k + 1 + i.val, by have := i.isLt; omega⟩ : Fin (k + n + 1)) = 0 := by
    intro i
    unfold rowWeights
    exact dif_neg (by simp only [not_lt]; omega)
  simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  congr 1
  · have : rowWeights (b := n) w ⟨(0 : Fin (k + 1)).val, by omega⟩ = 1 := rowWeights_zero w
    rw [this, one_mul]
    exact hf 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : rowWeights (b := n) w ⟨(i.succ : Fin (k + 1)).val, by omega⟩ = w i := by
      simp only [rowWeights, Fin.val_succ]
      refine (dif_pos (by omega)).trans ?_
      exact Fin.cons_succ (α := fun _ => L) 1 w i
    rw [this]
    exact congrArg (w i * ·) (hf i.succ)

end Sums

/-- The entry of the cap block in the column of `B` indexed by `y`. -/
def capEntry {L : Type*} [Zero L] (h : ℕ → L) (K : RightCap a k) (B : BetaDiagram (n + 1))
    (i : Fin (k + 1)) (y : Fin (n + 1)) : L :=
  letterOf h (K.row i - B.col y)

section ProperDet

variable {L : Type*} [CommRing L] (h : ℕ → L) (K : RightCap a k) {B : BetaDiagram (n + 1)}
  (hB : B.row 0 = a)

/-- **The proper matrix of `K ⋆ B` is block triangular**: its determinant is
`det T_K · det T_B`. -/
theorem properDet_splice :
    (properMatrixOf h (splice K B hB)).det =
      (properMatrixOf h K.diagram).det * (properMatrixOf h B).det := by
  classical
  have hN : properMatrixOf h (splice K B hB) =
      (spliceMat h K B hB).submatrix Fin.succ Fin.castSucc := rfl
  rw [hN, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have : ((spliceMat h K B hB).submatrix Fin.succ Fin.castSucc).submatrix finSumFinEquiv
      finSumFinEquiv =
      Matrix.fromBlocks (properMatrixOf h K.diagram)
        (Matrix.of fun (i : Fin k) (j : Fin n) => capEntry h K B i.succ j.castSucc) 0
        (properMatrixOf h B) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · rw [K.properMatrixOf_diagram]
      exact N_tl _ _ i.succ j (by simp) (by simp)
    · exact N_tr _ _ i.succ j.castSucc (by simp) (by simp)
    · exact N_bl _ _ i.succ j (by simp; omega) (by simp) (by simp)
    · exact N_br _ _ i.succ j.castSucc (by simp; omega) (by simp) (by simp)
  rw [this, Matrix.det_fromBlocks_zero₂₁]

end ProperDet


/-! ### The product formula -/

section Main

variable {L : Type*} [Field L] {h : ℕ → L} {K : RightCap a k} {B : BetaDiagram (n + 1)}
  {hB : B.row 0 = a}

/-- The top row of the splice matrix after the left-coframe row operation, in the column of
`B` indexed by `y`. -/
def topCombo (h : ℕ → L) (K : RightCap a k) (B : BetaDiagram (n + 1)) (w : Fin k → L)
    (y : Fin (n + 1)) : L :=
  capEntry h K B 0 y + ∑ i : Fin k, w i * capEntry h K B i.succ y

/-- The splice determinant, with the top row eliminated by `w` and the last column by `g`. -/
theorem schurOf_splice_aux (w : Fin k → L) (g : Fin n → L)
    (hw : w ᵥ* properMatrixOf h K.diagram = -topRowOf h K.diagram)
    (hg : properMatrixOf h B *ᵥ g = -topVecOf h B)
    (hKu : IsUnit (properMatrixOf h K.diagram).det) :
    schurOf h (splice K B hB) = cornerOf h K.diagram * cornerOf h B *
      (topCombo h K B w (Fin.last n) + ∑ j : Fin n, topCombo h K B w j.castSucc * g j) := by
  classical
  set N := spliceMat h K B hB with hN
  let r : Fin k → L := fun i => ∑ j : Fin n, capEntry h K B i.succ j.castSucc * g j +
    capEntry h K B i.succ (Fin.last n)
  let tl : Fin k → L := -((properMatrixOf h K.diagram)⁻¹ *ᵥ r)
  have htl : properMatrixOf h K.diagram *ᵥ tl = -r := by
    simp only [tl, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hKu, one_mulVec]
  let t : Fin (k + n) → L := Fin.append tl g
  let M1 := N.updateRow 0 (∑ i, rowWeights (b := n) w i • N i)
  have hdet1 : M1.det = N.det := by
    have := Matrix.det_updateRow_sum N 0 (rowWeights (b := n) w)
    rw [rowWeights_zero, one_smul] at this
    exact this
  have hM1row : ∀ (i : Fin (k + n)) x, M1 i.succ x = N i.succ x := fun i x => by
    simp only [M1]
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
  have hM1top : ∀ x, M1 0 x = ∑ i, rowWeights (b := n) w i * N i x := fun x => by
    simp only [M1, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have left0 : ∀ jl : Fin k, M1 0 (Fin.castSucc (Fin.castAdd n jl)) = 0 := by
    intro jl
    rw [hM1top, rowSum w _ (fun i => letterOf h (K.row i - K.col jl))]
    · have := congrFun hw jl
      simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, K.topRowOf_diagram,
        K.properMatrixOf_diagram, Matrix.of_apply] at this ⊢
      rw [this]
      ring
    · intro i
      exact N_tl _ _ i jl (by simp) (by simp)
  have right0 : ∀ (y : Fin (n + 1)) (x : Fin (k + n + 1)), x.val = k + y.val →
      M1 0 x = topCombo h K B w y := by
    intro y x hx
    rw [hM1top, rowSum w x (fun i => capEntry h K B i y)]
    · rfl
    · intro i
      exact N_tr _ _ i y (by simp) hx
  have hcond : ∀ i : Fin (k + n), ∑ j, M1 i.succ j.castSucc * t j + M1 i.succ (Fin.last (k + n))
      = 0 := by
    intro i
    simp only [hM1row]
    rw [Fin.sum_univ_add]
    induction i using Fin.addCases with
    | left i' =>
      have e1 : ∀ jl : Fin k, N (Fin.castAdd n i').succ (Fin.castSucc (Fin.castAdd n jl)) =
          properMatrixOf h K.diagram i' jl := fun jl => by
        rw [K.properMatrixOf_diagram]
        exact N_tl _ _ i'.succ jl (by simp) (by simp)
      have e2 : ∀ jr : Fin n, N (Fin.castAdd n i').succ (Fin.castSucc (Fin.natAdd k jr)) =
          capEntry h K B i'.succ jr.castSucc := fun jr =>
        N_tr _ _ i'.succ jr.castSucc (by simp) (by simp)
      have e3 : N (Fin.castAdd n i').succ (Fin.last (k + n)) =
          capEntry h K B i'.succ (Fin.last n) :=
        N_tr _ _ i'.succ (Fin.last n) (by simp) (by simp)
      simp only [t, Fin.append_left, Fin.append_right, e1, e2, e3]
      have := congrFun htl i'
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, r] at this
      rw [this]
      ring
    | right i'' =>
      have e1 : ∀ jl : Fin k, N (Fin.natAdd k i'').succ (Fin.castSucc (Fin.castAdd n jl)) = 0 :=
        fun jl => N_bl _ _ i''.succ jl (by simp; omega) (by simp) (by simp)
      have e2 : ∀ jr : Fin n, N (Fin.natAdd k i'').succ (Fin.castSucc (Fin.natAdd k jr)) =
          properMatrixOf h B i'' jr := fun jr =>
        N_br _ _ i''.succ jr.castSucc (by simp; omega) (by simp) (by simp)
      have e3 : N (Fin.natAdd k i'').succ (Fin.last (k + n)) = topVecOf h B i'' :=
        N_br _ _ i''.succ (Fin.last n) (by simp; omega) (by simp) (by simp)
      simp only [t, Fin.append_left, Fin.append_right, e1, e2, e3, zero_mul,
        Finset.sum_const_zero, zero_add]
      have := congrFun hg i''
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at this
      rw [this]
      ring
  have hA := det_eq_of_eliminated_column M1 t hcond
  have hZ : (M1.submatrix Fin.succ Fin.castSucc) =
      N.submatrix Fin.succ Fin.castSucc := by
    ext i j
    simp only [Matrix.submatrix_apply]
    exact hM1row i _
  have hblock : (N.submatrix Fin.succ Fin.castSucc).det =
      (properMatrixOf h K.diagram).det * (properMatrixOf h B).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have : (N.submatrix Fin.succ Fin.castSucc).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (properMatrixOf h K.diagram)
          (Matrix.of fun (i : Fin k) (j : Fin n) => capEntry h K B i.succ j.castSucc) 0
          (properMatrixOf h B) := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · rw [K.properMatrixOf_diagram]
        exact N_tl _ _ i.succ j (by simp) (by simp)
      · exact N_tr _ _ i.succ j.castSucc (by simp) (by simp)
      · exact N_bl _ _ i.succ j (by simp; omega) (by simp) (by simp)
      · exact N_br _ _ i.succ j.castSucc (by simp; omega) (by simp) (by simp)
    rw [this, Matrix.det_fromBlocks_zero₂₁]
  have hE : M1 0 (Fin.last (k + n)) + ∑ j, M1 0 j.castSucc * t j =
      topCombo h K B w (Fin.last n) + ∑ j : Fin n, topCombo h K B w j.castSucc * g j := by
    rw [right0 (Fin.last n) _ (by simp), Fin.sum_univ_add]
    simp only [t, Fin.append_left, Fin.append_right, left0, zero_mul, Finset.sum_const_zero,
      zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [right0 j.castSucc _ (by simp)]
  have hS : schurOf h (splice K B hB) = N.det := rfl
  rw [hS, ← hdet1, hA, hZ, hblock, hE]
  simp only [cornerOf]
  rw [pow_add]
  ring


include hB in
/-- The top row after the row operation is the coefficient series of `H W`, read as letters. -/
theorem topCombo_eq (w : Fin k → L) (y : Fin (n + 1)) :
    topCombo h K B w y =
      letterOf (fun m => PowerSeries.coeff m (PowerSeries.mk h *
        (capPoly w (leftExp K.diagram) : PowerSeries L))) (K.terminal - B.col y) := by
  have hy := col_lt_span hB y
  have ht := K.terminal_gt
  have hn : 0 ≤ K.terminal - B.col y := by omega
  rw [letterOf_coeff _ hn, coeff_mk_mul_capPoly]
  unfold topCombo capEntry
  have e0 : letterOf h (K.row 0 - B.col y) = h (K.terminal - B.col y).toNat :=
    letterOf_nonneg_eq h hn
  rw [e0]
  have hnat : (((K.terminal - B.col y).toNat : ℕ) : ℤ) = K.terminal - B.col y :=
    Int.toNat_of_nonneg hn
  rw [hnat]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := K.row_strictAnti (show (0 : Fin (k + 1)) < i.succ from Fin.succ_pos i)
  have h2 : (((K.row 0 - K.row i.succ).toNat : ℕ) : ℤ) = K.row 0 - K.row i.succ :=
    Int.toNat_of_nonneg (by omega)
  rw [K.leftExp_diagram, h2]
  congr 2
  simp only [RightCap.terminal]
  ring

/-- **The product formula** (`sc:11-product`) for letters in any field, with `h 0` arbitrary:
`s_{K ⋆ B} = κ_K κ_B [z^e] H W G`, for any vectors `w`, `g` solving the left proper system of
`K` and the right proper system of `B`. -/
theorem schurOf_splice (hBn : IsNorm B) (w : Fin k → L) (g : Fin n → L)
    (hw : w ᵥ* properMatrixOf h K.diagram = -topRowOf h K.diagram)
    (hg : properMatrixOf h B *ᵥ g = -topVecOf h B)
    (hKu : IsUnit (properMatrixOf h K.diagram).det) :
    schurOf h (splice K B hB) = cornerOf h K.diagram * cornerOf h B *
      PowerSeries.coeff K.terminal.toNat (PowerSeries.mk h *
        ((capPoly w (leftExp K.diagram) * capPoly g (colPos B) : L[X]) : PowerSeries L)) := by
  rw [schurOf_splice_aux w g hw hg hKu]
  congr 1
  have ht := K.terminal_gt
  have hmul : PowerSeries.mk h * ((capPoly w (leftExp K.diagram) * capPoly g (colPos B) : L[X]) :
      PowerSeries L) = PowerSeries.mk (fun m => PowerSeries.coeff m (PowerSeries.mk h *
        (capPoly w (leftExp K.diagram) : PowerSeries L))) *
          (capPoly g (colPos B) : PowerSeries L) := by
    rw [Polynomial.coe_mul, ← mul_assoc]
    congr 1
    ext m
    simp
  rw [hmul, coeff_mk_mul_capPoly]
  have hN : (((K.terminal).toNat : ℕ) : ℤ) = K.terminal :=
    Int.toNat_of_nonneg (by omega)
  have h0 : B.col (Fin.last n) = 0 := hBn
  rw [topCombo_eq (hB := hB), h0, sub_zero,
    ← letterOf_coeff (PowerSeries.mk h * (capPoly w (leftExp K.diagram) : PowerSeries L))
      (show 0 ≤ K.terminal by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [topCombo_eq (hB := hB), mul_comm, hN, colPos_cast_of_norm hBn]

end Main

/-! ### The coherent and physical forms -/

section Coherent

variable {K : RightCap a k} {B : BetaDiagram (n + 1)}

/-- **The product formula for the coherent letters** (`sc:11-product`):
`s_{K ⋆ B} = κ_K κ_B [z^e] H W_K G_B`, in the raw field. -/
theorem schurOf_splice_coh (hB : B.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected) :
    schurOf cohLetters (splice K B hB) = cornerOf cohLetters K.diagram * cornerOf cohLetters B *
      PowerSeries.coeff K.terminal.toNat (letterSeries *
        ((K.W * coframe B : CohField[X]) : PowerSeries CohField)) := by
  have hKu : IsUnit (properMatrixOf cohLetters K.diagram).det :=
    isUnit_iff_ne_zero.2 K.properDet_diagram_ne_zero
  have hBt := properDet_cohLetters_ne_zero hBc
  rw [schurOf_splice (h := cohLetters) (hB := hB) hBn (leftVecOf cohLetters K.diagram)
    (coframeVecOf cohLetters B) (leftVecOf_vecMul cohLetters K.diagram hKu)
    (properMatrix_mulVec_coframeVecOf cohLetters B hBt) hKu]
  rfl

/-- The sign form of `sc:11-product`: `(-1)^{n+k} det T_B det T_K [z^e] H W_K G_B` over the
coherent letters.  It is the paper's display in its own right and has no consumer. -/
theorem schurOf_splice_coh_sign (hB : B.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected) :
    schurOf cohLetters (splice K B hB) = (-1) ^ (n + k) * (properMatrixOf cohLetters B).det *
      (properMatrixOf cohLetters K.diagram).det *
      PowerSeries.coeff K.terminal.toNat (letterSeries *
        ((K.W * coframe B : CohField[X]) : PowerSeries CohField)) := by
  rw [schurOf_splice_coh hB hBn hBc]
  simp only [cornerOf]
  rw [pow_add]
  ring

end Coherent

section Locality

variable {L : Type*} [Field L] (K : RightCap a k)

/-- **Locality of `W_K` for any letters** (`sc:11-observation`): if the letters `h_j`, `j < m`,
lie in a subfield `S` and `m ≥ e - a + 1`, every coefficient of `leftCoframeOf h K.diagram`
lies in `S`.  The matrix `T_K` uses indices below `e - a` and the top row indices at most
`e - a`, since every column of the cap is at least `a`. -/
theorem leftCoframeOf_diagram_coeff_mem (h : ℕ → L) (S : Subfield L) (m : ℕ)
    (hS : ∀ j, j < m → h j ∈ S) (hm : (K.terminal - a + 1).toNat ≤ m) (s : ℕ) :
    (leftCoframeOf h K.diagram).coeff s ∈ S := by
  have hlet : ∀ e : ℤ, e < m → letterOf h e ∈ S := by
    intro e he
    by_cases h0 : e < 0
    · rw [letterOf_neg_eq h h0]; exact S.zero_mem
    · rw [letterOf_nonneg_eq h (not_lt.1 h0)]; exact hS _ (by omega)
  have ht : K.terminal = K.row 0 := rfl
  have hta := K.terminal_gt
  have hT : ∀ i j, properMatrixOf h K.diagram i j ∈ S := by
    intro i j
    rw [K.properMatrixOf_diagram h]
    simp only [Matrix.of_apply]
    refine hlet _ ?_
    have h1 := K.row_strictAnti (Fin.succ_pos i)
    have h2 := K.col_ge j
    omega
  have hTop : ∀ j, topRowOf h K.diagram j ∈ S := by
    intro j
    rw [K.topRowOf_diagram]
    refine hlet _ ?_
    have h2 := K.col_ge j
    omega
  have hw : ∀ j, leftVecOf h K.diagram j ∈ S := by
    intro j
    simp only [leftVecOf, Pi.neg_apply, Matrix.vecMul, dotProduct]
    refine Subfield.neg_mem _ (Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ ?_)
    · exact hTop i
    · exact inv_entry_mem_subfield _ _ hT i j
  unfold leftCoframeOf capPoly
  rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff]
  refine Subfield.add_mem _ ?_ (Subfield.sum_mem _ fun j _ => ?_)
  · rw [Polynomial.coeff_one]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]; exact hw j
    · rw [mul_zero]; exact S.zero_mem

end Locality


section Physical

/-- The physical letters `h_j = complete j` in the fraction field of the physical ring, so
`h 0 = 1`. -/
noncomputable def physLetters : ℕ → FractionRing CompleteRing :=
  fun j => algebraMap CompleteRing (FractionRing CompleteRing) (complete (j : ℤ))

private noncomputable abbrev φ : CompleteRing →+* FractionRing CompleteRing :=
  algebraMap CompleteRing (FractionRing CompleteRing)

theorem letterOf_physLetters (m : ℤ) : letterOf physLetters m = φ (complete m) := by
  unfold letterOf physLetters
  by_cases hm : m < 0
  · simp [hm]
  · simp [hm, Int.toNat_of_nonneg (not_lt.1 hm)]

theorem fullMatrix_physLetters {m : ℕ} (D : BetaDiagram m) :
    fullMatrixOf physLetters D = φ.mapMatrix D.matrix := by
  ext i j
  simp [fullMatrixOf, BetaDiagram.matrix, letterOf_physLetters]

theorem properMatrix_physLetters (D : BetaDiagram (n + 1)) :
    properMatrixOf physLetters D = φ.mapMatrix D.cornerBoard := by
  ext i j
  simp [properMatrixOf, BetaDiagram.cornerBoard, betaBoard, letterOf_physLetters]

theorem schurOf_physLetters {m : ℕ} (D : BetaDiagram m) :
    schurOf physLetters D = φ D.schur := by
  unfold schurOf BetaDiagram.schur
  rw [fullMatrix_physLetters, RingHom.map_det]

theorem properDet_physLetters (D : BetaDiagram (n + 1)) :
    (properMatrixOf physLetters D).det = φ D.cornerPolynomial := by
  rw [properMatrix_physLetters, ← RingHom.map_det]
  rfl

theorem properDet_physLetters_ne_zero {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    (properMatrixOf physLetters D).det ≠ 0 := by
  rw [properDet_physLetters]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CompleteRing _)).2
    (D.cornerPolynomial_ne_zero hD)

theorem properDet_diagram_physLetters {K : RightCap a k} :
    (properMatrixOf physLetters K.diagram).det =
      φ (betaBoard (fun i : Fin k => K.row i.succ) K.col).det := by
  rw [properDet_physLetters, BetaDiagram.cornerPolynomial, K.cornerBoard_diagram]

theorem properDet_diagram_physLetters_ne_zero {K : RightCap a k} :
    (properMatrixOf physLetters K.diagram).det ≠ 0 := by
  rw [properDet_diagram_physLetters]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CompleteRing _)).2 K.nonsingular

variable {K : RightCap a k} {B : BetaDiagram (n + 1)}

/-- **`sc:11-observation`, literal form.**  Over the fraction field of the physical ring, with
`U_B` the right coframe of `B`, `W_K` the left cofactor polynomial of the cap and `H` the series
of the physical letters,
`s_{K ⋆ B} = (-1)^{n+k} det T_B det T_K [z^e] H W_K U_B`.  It is the paper's display in its
own right and has no consumer; the descent uses the coherent form `schurOf_splice_coh`. -/
theorem algebraMap_schur_splice_phys (hB : B.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected) :
    φ (splice K B hB).schur = (-1) ^ (n + k) * φ B.cornerPolynomial *
      φ (betaBoard (fun i : Fin k => K.row i.succ) K.col).det *
      PowerSeries.coeff K.terminal.toNat (PowerSeries.mk physLetters *
        ((leftCoframeOf physLetters K.diagram * coframeOf physLetters B : (FractionRing
          CompleteRing)[X]) : PowerSeries (FractionRing CompleteRing))) := by
  have hKu : IsUnit (properMatrixOf physLetters K.diagram).det :=
    isUnit_iff_ne_zero.2 properDet_diagram_physLetters_ne_zero
  have hBt := properDet_physLetters_ne_zero hBc
  have := schurOf_splice (h := physLetters) (hB := hB) hBn (leftVecOf physLetters K.diagram)
    (coframeVecOf physLetters B) (leftVecOf_vecMul physLetters K.diagram hKu)
    (properMatrix_mulVec_coframeVecOf physLetters B hBt) hKu
  rw [schurOf_physLetters] at this
  rw [this]
  simp only [cornerOf]
  rw [properDet_diagram_physLetters, properDet_physLetters B, pow_add]
  have e : (capPoly (leftVecOf physLetters K.diagram) (leftExp K.diagram) *
      capPoly (coframeVecOf physLetters B) (colPos B) : (FractionRing CompleteRing)[X]) =
      leftCoframeOf physLetters K.diagram * coframeOf physLetters B := rfl
  rw [e]
  ring

/-- **Locality of `W_K` in the physical letters** (`sc:11-observation`): the coefficients of the
physical `W_K = leftCoframeOf physLetters K.diagram` lie in the subfield generated by the raw
letters `h_j` with `j ≤ e - a`. -/
theorem physW_coeff_mem (K : RightCap a k) (s : ℕ) :
    (leftCoframeOf physLetters K.diagram).coeff s ∈
      Subfield.closure (physLetters '' Set.Iio (K.terminal - a + 1).toNat) :=
  leftCoframeOf_diagram_coeff_mem K physLetters
    (Subfield.closure (physLetters '' Set.Iio (K.terminal - a + 1).toNat))
    (K.terminal - a + 1).toNat
    (fun j hj => Subfield.subset_closure ⟨j, hj, rfl⟩) le_rfl s

end Physical

end SkewCoframeRigidity.OneOneSplice
