/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsIntrinsicInverse
import SkewRestorationBash.OrdinaryNoTailsGauge
import SkewRestorationBash.PrefixSquare
import SkewRestorationBash.Exit.TerminalBlockSolveUnique
import SkewRestorationBash.Exit.NativePrefixPowerCuts

/-!
# The terminal column of the intrinsic inverse is the coframe over the monic

The intrinsic inverse `Π_U = noTailIntrinsicInverse (cellProfile U).2` of a connected panel has, in
the column of the terminal row, the right coframe of the panel over its monic:
`Π_U(a, w) = Π_U(0, w) · [z^a] G_U`, with `Π_U(0, w) = -1 / monic U`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCoframeRigidity.Coframe
open SkewRibbonRecognition.Comparison (jtMatrix)

section Columns

variable {r w : ℕ}

theorem noTailFullRows_zero (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailFullRows P h 0 = Fin.last w :=
  Fin.ext (by
    change (P.xi 0).toNat = w
    rw [h]; simp)

theorem noTailFullRows_val (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i : Fin (r + 1)) :
    (noTailFullRows P h i).val = (P.xi i).toNat := rfl

theorem noTailFullCols_last (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailFullCols P h (Fin.last r) = 0 :=
  Fin.ext (by
    change (P.zeta (Fin.last r)).toNat = 0
    rw [P.zeta_last]; simp)

theorem intrinsic_last_col_apply (P : Profile r) (h : P.xi 0 = (w : ℤ)) (a : Fin (w + 1)) :
    noTailIntrinsicInverse P h a (Fin.last w) =
      -∑ c : Fin (r + 1), if noTailFullCols P h c = a then
        ((jtMatrix P 0).map completeIntoCohField)⁻¹ c 0 else 0 := by
  unfold noTailIntrinsicInverse
  rw [embedded_apply_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · rw [noTailFullRows_zero]
    by_cases hc : noTailFullCols P h c = a <;> simp [hc]
  · intro i _ hi
    have : noTailFullRows P h i ≠ Fin.last w := fun e => hi ((noTailFullRows P h).injective
      (e.trans (noTailFullRows_zero P h).symm))
    simp [this]
  · simp

theorem intrinsic_T_entry (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i j : Fin (r + 1)) :
    ((jtMatrix P 0).map completeIntoCohField) i j = letterOf physicalLetters (P.xi i - P.zeta j) := by
  have e := congrFun (congrFun (no_tail_full_raw P h) i) j
  rw [← e]
  simp only [Matrix.submatrix_apply]
  rw [physical_raw_matrix_apply]
  have h1 : (((noTailFullRows P h i).val : ℕ) : ℤ) = P.xi i := Int.toNat_of_nonneg (P.xi_pos i).le
  have h2 : (((noTailFullCols P h j).val : ℕ) : ℤ) = P.zeta j := Int.toNat_of_nonneg (P.zeta_nonneg j)
  rw [h1, h2]

theorem psi_letterOf (k : ℤ) :
    positiveRawEmbedding (letterOf physicalCoframeLetters k) = letterOf physicalLetters k := by
  rw [← letterOf_map positiveRawEmbedding (map_zero _)]
  congr 1
  funext j
  exact positive_map_letter j

/-- The proper matrix of the profile's beta diagram, mapped by the positive raw embedding, is the
block `A` of the intrinsic Jacobi--Trudi matrix. -/
theorem intrinsic_proper_map (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (properMatrixOf physicalCoframeLetters (profileBetaDiagram P)).map positiveRawEmbedding =
      ((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc := by
  ext i j
  rw [Matrix.map_apply, Matrix.submatrix_apply, intrinsic_T_entry P h]
  exact psi_letterOf _

theorem intrinsic_top_map (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (fun i => positiveRawEmbedding (topVecOf physicalCoframeLetters (profileBetaDiagram P) i)) =
      fun i : Fin r => ((jtMatrix P 0).map completeIntoCohField) i.succ (Fin.last r) := by
  funext i
  rw [intrinsic_T_entry P h]
  exact psi_letterOf _

/-- The coframe vector of the profile's diagram, mapped to the raw field, is minus the solve
`A⁻¹ b` of the intrinsic matrix. -/
theorem intrinsic_coframeVec_map (P : Profile r) (h : P.xi 0 = (w : ℤ))
    (hA : IsUnit (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc).det)
    (j : Fin r) :
    positiveRawEmbedding (coframeVecOf physicalCoframeLetters (profileBetaDiagram P) j) =
      -((((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc)⁻¹ *ᵥ
        (fun i : Fin r => ((jtMatrix P 0).map completeIntoCohField) i.succ (Fin.last r))) j := by
  set A := ((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc with hAdef
  set b : Fin r → CohField := fun i => ((jtMatrix P 0).map completeIntoCohField) i.succ (Fin.last r)
    with hb
  set A' := properMatrixOf physicalCoframeLetters (profileBetaDiagram P) with hA'
  set b' := topVecOf physicalCoframeLetters (profileBetaDiagram P) with hb'
  have hmapA : A'.map positiveRawEmbedding = A := intrinsic_proper_map P h
  have hmapb : (fun i => positiveRawEmbedding (b' i)) = b := intrinsic_top_map P h
  have hdet : positiveRawEmbedding A'.det = A.det := by
    rw [← hmapA]; exact RingHom.map_det positiveRawEmbedding A'
  have hA'u : IsUnit A'.det := by
    rw [isUnit_iff_ne_zero] at hA ⊢
    intro h0
    apply hA
    rw [← hdet, h0, map_zero]
  have hsolve : A' *ᵥ (A'⁻¹ *ᵥ b') = b' := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A' hA'u, Matrix.one_mulVec]
  have hmap : A *ᵥ (fun i => positiveRawEmbedding ((A'⁻¹ *ᵥ b') i)) = b := by
    have e : A *ᵥ (fun i => positiveRawEmbedding ((A'⁻¹ *ᵥ b') i)) =
        fun i => positiveRawEmbedding ((A' *ᵥ (A'⁻¹ *ᵥ b')) i) := by
      funext i
      rw [← hmapA]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [e, hsolve]
    exact hmapb
  have hu : (fun i => positiveRawEmbedding ((A'⁻¹ *ᵥ b') i)) = A⁻¹ *ᵥ b := by
    rw [← hmap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  have := congrFun hu j
  unfold coframeVecOf
  rw [Pi.neg_apply, map_neg]
  exact congrArg Neg.neg this

/-- **The terminal column of the intrinsic inverse is the coframe over the monic.** -/
theorem intrinsic_last_col (P : Profile r) (h : P.xi 0 = (w : ℤ))
    (hT : IsUnit ((jtMatrix P 0).map completeIntoCohField).det)
    (hA : IsUnit (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc).det)
    (a : Fin (w + 1)) :
    noTailIntrinsicInverse P h a (Fin.last w) =
      noTailIntrinsicInverse P h 0 (Fin.last w) *
        positiveRawEmbedding ((physicalCoframe (profileBetaDiagram P)).coeff a.val) := by
  set T := (jtMatrix P 0).map completeIntoCohField with hTdef
  set A := T.submatrix Fin.succ Fin.castSucc with hAdef
  set b : Fin r → CohField := fun i => T i.succ (Fin.last r) with hb
  obtain ⟨hχ, h1, h2⟩ := inv_col_zero T hT hA
  set χ := T 0 (Fin.last r) - (fun j : Fin r => T 0 j.castSucc) ⬝ᵥ (A⁻¹ *ᵥ b) with hχdef
  set u := A⁻¹ *ᵥ b with hu
  -- the sum over the columns of the panel
  have E1 : ∀ a : Fin (w + 1), noTailIntrinsicInverse P h a (Fin.last w) =
      -(1 / χ) * ((if a = 0 then 1 else 0) -
        ∑ j : Fin r, if noTailFullCols P h j.castSucc = a then u j else 0) := by
    intro a
    rw [intrinsic_last_col_apply, ← hTdef, Fin.sum_univ_castSucc, h1, noTailFullCols_last]
    simp only [h2]
    have e1 : (∑ j : Fin r, if noTailFullCols P h j.castSucc = a then -u j / χ else 0) =
        -(1 / χ) * (∑ j : Fin r, if noTailFullCols P h j.castSucc = a then u j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    by_cases ha : (0 : Fin (w + 1)) = a
    · subst ha; simp only [ite_true]
      rw [e1]; ring
    · have ha' : ¬ a = 0 := fun e => ha e.symm
      simp only [ha, ha', ite_false]
      rw [e1]; ring
  have E2 : ∀ a : Fin (w + 1), positiveRawEmbedding ((physicalCoframe (profileBetaDiagram P)).coeff a.val) =
      (if a = 0 then 1 else 0) -
        ∑ j : Fin r, if noTailFullCols P h j.castSucc = a then u j else 0 := by
    intro a
    unfold physicalCoframe coframeOf
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_one, map_add,
      map_sum]
    have e0 : positiveRawEmbedding (if a.val = 0 then (1 : PhysicalCoframeField) else 0) =
        if a = 0 then 1 else 0 := by
      by_cases ha : a = 0
      · subst ha; simp
      · have : ¬ a.val = 0 := fun e => ha (Fin.ext e)
        simp [ha, this]
    rw [e0]
    have hmapu : ∀ j : Fin r, positiveRawEmbedding (coframeVecOf physicalCoframeLetters
        (profileBetaDiagram P) j) = -u j := fun j => intrinsic_coframeVec_map P h hA j
    have e1 : ∀ j : Fin r, positiveRawEmbedding
        ((Polynomial.C (coframeVecOf physicalCoframeLetters (profileBetaDiagram P) j) *
          Polynomial.X ^ colPos (profileBetaDiagram P) j).coeff a.val) =
        if noTailFullCols P h j.castSucc = a then -u j else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hc : colPos (profileBetaDiagram P) j = (noTailFullCols P h j.castSucc).val := by
        change (P.zeta j.castSucc - P.zeta (Fin.last r)).toNat = (P.zeta j.castSucc).toNat
        rw [P.zeta_last, sub_zero]
      rw [hc]
      by_cases e : noTailFullCols P h j.castSucc = a
      · have : a.val = (noTailFullCols P h j.castSucc).val := by rw [e]
        simp only [this, ite_true, e, mul_one]
        exact hmapu j
      · have : ¬ a.val = (noTailFullCols P h j.castSucc).val := fun e' => e (Fin.ext e'.symm)
        simp [this, e]
    simp only [e1]
    have : (∑ j : Fin r, if noTailFullCols P h j.castSucc = a then -u j else 0) =
        -∑ j : Fin r, if noTailFullCols P h j.castSucc = a then u j else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [this]
    ring
  have E0 := E1 0
  have hcoef0 : positiveRawEmbedding ((physicalCoframe (profileBetaDiagram P)).coeff
      (0 : Fin (w + 1)).val) = 1 := by
    have : (0 : Fin (w + 1)).val = 0 := rfl
    rw [this, physicalCoframe_coeff_zero, map_one]
  rw [E1 a, E0, ← E2 a]
  have := E2 0
  rw [hcoef0] at this
  rw [← this] at *
  ring

/-! ### The initial row -/

section Rows

open SkewRibbonPeriod.Response (iota srcMat srcW srcV srcL)

theorem psi_iota_hh (m : ℤ) : positiveRawEmbedding (iota (hh m)) = letterOf physicalLetters m := by
  rw [← letterOf_physical_eq]; exact psi_letterOf m

theorem intrinsic_srcMat_map (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (srcMat (wholeProperRowFlags P) (wholeProperColFlags P)).map positiveRawEmbedding =
      ((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc := by
  ext i j
  rw [Matrix.map_apply, Matrix.submatrix_apply, intrinsic_T_entry P h]
  simp only [srcMat, Matrix.map_apply, SkewGluing.jtMatrix, Matrix.of_apply, wholeProperRowFlags,
    wholeProperColFlags, Function.comp_apply]
  exact psi_iota_hh _

theorem intrinsic_srcW_map (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (fun j => positiveRawEmbedding (srcW (wholeProperColFlags P) (P.xi 0) j)) =
      fun j : Fin r => ((jtMatrix P 0).map completeIntoCohField) 0 j.castSucc := by
  funext j
  rw [intrinsic_T_entry P h]
  simp only [srcW, wholeProperColFlags, Function.comp_apply]
  exact psi_iota_hh _

theorem intrinsic_srcV_map (P : Profile r) (h : P.xi 0 = (w : ℤ))
    (hA : IsUnit (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc).det)
    (i : Fin r) :
    positiveRawEmbedding (srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) i) =
      ((fun j : Fin r => ((jtMatrix P 0).map completeIntoCohField) 0 j.castSucc) ᵥ*
        (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc)⁻¹) i := by
  set A := ((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc with hAdef
  set M := srcMat (wholeProperRowFlags P) (wholeProperColFlags P) with hM
  set v : Fin r → CohField := fun j => ((jtMatrix P 0).map completeIntoCohField) 0 j.castSucc with hv
  have hmapM : M.map positiveRawEmbedding = A := intrinsic_srcMat_map P h
  have hdet : positiveRawEmbedding M.det = A.det := by
    rw [← hmapM]; exact RingHom.map_det positiveRawEmbedding M
  have hMu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero] at hA ⊢
    intro h0
    apply hA
    rw [← hdet, h0, map_zero]
  have hsolve : (srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0)) ᵥ* M =
      srcW (wholeProperColFlags P) (P.xi 0) := by
    unfold srcV
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hMu, Matrix.vecMul_one]
  have hmap : (fun i => positiveRawEmbedding (srcV (wholeProperRowFlags P) (wholeProperColFlags P)
      (P.xi 0) i)) ᵥ* A = v := by
    have e : (fun i => positiveRawEmbedding (srcV (wholeProperRowFlags P) (wholeProperColFlags P)
        (P.xi 0) i)) ᵥ* A = fun j => positiveRawEmbedding
          (((srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0)) ᵥ* M) j) := by
      funext j
      rw [← hmapM]
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [e, hsolve]
    exact intrinsic_srcW_map P h
  have hu : (fun i => positiveRawEmbedding (srcV (wholeProperRowFlags P) (wholeProperColFlags P)
      (P.xi 0) i)) = v ᵥ* A⁻¹ := by
    rw [← hmap, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA, Matrix.vecMul_one]
  exact congrFun hu i

theorem intrinsic_first_row_apply (P : Profile r) (h : P.xi 0 = (w : ℤ)) (y : Fin (w + 1)) :
    noTailIntrinsicInverse P h 0 y =
      -∑ i : Fin (r + 1), if noTailFullRows P h i = y then
        ((jtMatrix P 0).map completeIntoCohField)⁻¹ (Fin.last r) i else 0 := by
  unfold noTailIntrinsicInverse
  rw [embedded_apply_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [noTailFullCols_last]
    by_cases hi : noTailFullRows P h i = y <;> simp [hi]
  · intro c _ hc
    have : noTailFullCols P h c ≠ 0 := fun e => hc ((noTailFullCols P h).injective
      (e.trans (noTailFullCols_last P h).symm))
    simp [this]
  · simp

/-- **The initial row of the intrinsic inverse is the reflected coframe over the monic.** -/
theorem intrinsic_first_row (P : Profile r) (h : P.xi 0 = (w : ℤ))
    (hT : IsUnit ((jtMatrix P 0).map completeIntoCohField).det)
    (hA : IsUnit (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc).det)
    (y : Fin (w + 1)) :
    noTailIntrinsicInverse P h 0 y =
      noTailIntrinsicInverse P h 0 (Fin.last w) *
        positiveRawEmbedding ((profileReflectedCoframe P).coeff (w - y.val)) := by
  set T := (jtMatrix P 0).map completeIntoCohField with hTdef
  set A := T.submatrix Fin.succ Fin.castSucc with hAdef
  set b : Fin r → CohField := fun i => T i.succ (Fin.last r) with hb
  obtain ⟨hχ, h1, h2⟩ := inv_row_last T hT hA
  set χ := T 0 (Fin.last r) - (fun j : Fin r => T 0 j.castSucc) ⬝ᵥ (A⁻¹ *ᵥ b) with hχdef
  set v : Fin r → CohField := fun j => T 0 j.castSucc with hv
  set s : Fin r → CohField := fun i => positiveRawEmbedding
    (srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) i) with hs
  have hsv : ∀ i, s i = (v ᵥ* A⁻¹) i := fun i => intrinsic_srcV_map P h hA i
  have hrows_succ : ∀ i : Fin r, noTailFullRows P h i.succ ≠ Fin.last w := by
    intro i e
    have := (noTailFullRows P h).injective (e.trans (noTailFullRows_zero P h).symm)
    exact Fin.succ_ne_zero i this
  have E1 : ∀ y : Fin (w + 1), noTailIntrinsicInverse P h 0 y =
      -(1 / χ) * ((if y = Fin.last w then 1 else 0) -
        ∑ i : Fin r, if noTailFullRows P h i.succ = y then s i else 0) := by
    intro y
    rw [intrinsic_first_row_apply, ← hTdef, Fin.sum_univ_succ, h1, noTailFullRows_zero]
    simp only [h2, hsv]
    have e1 : (∑ i : Fin r, if noTailFullRows P h i.succ = y then -(v ᵥ* A⁻¹) i / χ else 0) =
        -(1 / χ) * (∑ i : Fin r, if noTailFullRows P h i.succ = y then (v ᵥ* A⁻¹) i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    by_cases hy : Fin.last w = y
    · subst hy; simp only [ite_true]
      rw [e1]; ring
    · have hy' : ¬ y = Fin.last w := fun e => hy e.symm
      simp only [hy, hy', ite_false]
      rw [e1]; ring
  have E2 : ∀ y : Fin (w + 1), positiveRawEmbedding ((profileReflectedCoframe P).coeff (w - y.val)) =
      (if y = Fin.last w then 1 else 0) -
        ∑ i : Fin r, if noTailFullRows P h i.succ = y then s i else 0 := by
    intro y
    rw [profile_reflected_coframe_eq]
    unfold srcL
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one, map_sub, map_sum]
    have e0 : positiveRawEmbedding (if w - y.val = 0 then (1 : PhysicalCoframeField) else 0) =
        if y = Fin.last w then 1 else 0 := by
      by_cases hy : y = Fin.last w
      · subst hy; simp
      · have hlt : y.val < w := by
          have := y.isLt
          have : y.val ≠ w := fun e => hy (Fin.ext (by simpa using e))
          omega
        have : ¬ (w - y.val = 0) := by omega
        simp [hy, this]
    rw [e0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hI : P.xi i.succ < w := by
      rw [← h]; exact P.xi_strictAnti (Fin.succ_pos i)
    have hI0 : 0 < P.xi i.succ := P.xi_pos i.succ
    have hyw : y.val ≤ w := Nat.lt_succ_iff.mp y.isLt
    by_cases e : noTailFullRows P h i.succ = y
    · have hv : (P.xi i.succ).toNat = y.val := by
        have := congrArg Fin.val e
        rwa [noTailFullRows_val] at this
      have : (w - y.val : ℕ) = ((P.xi 0) - wholeProperRowFlags P i).toNat := by
        simp only [wholeProperRowFlags, Function.comp_apply, h]
        omega
      rw [this, ite_eq_left rfl, e]
      simp [hs, mul_one]
    · have hv : ¬ (P.xi i.succ).toNat = y.val := by
        intro hv
        apply e
        exact Fin.ext (by rw [noTailFullRows_val]; exact hv)
      have : ¬ (w - y.val : ℕ) = ((P.xi 0) - wholeProperRowFlags P i).toNat := by
        simp only [wholeProperRowFlags, Function.comp_apply, h]
        omega
      rw [ite_eq_right this]
      simp [e]
  have hlast : noTailIntrinsicInverse P h 0 (Fin.last w) = -(1 / χ) := by
    rw [E1, ite_eq_left rfl]
    have : (∑ i : Fin r, if noTailFullRows P h i.succ = Fin.last w then s i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hrows_succ i)]
    rw [this]; ring
  rw [E1 y, hlast, ← E2 y]

end Rows

/-! ### The two determinants are nonzero -/

open SkewRibbonRecognition.Comparison (dh cornerIdx kappa_ne_zero det_jtMatrix_zero)

theorem intrinsic_det_T (P : Profile r) :
    ((jtMatrix P 0).map completeIntoCohField).det = completeIntoCohField P.schur := by
  rw [← det_jtMatrix_zero P]
  exact (completeIntoCohField.map_det (jtMatrix P 0)).symm

theorem intrinsic_units (P : Profile r) :
    IsUnit ((jtMatrix P 0).map completeIntoCohField).det ∧
    IsUnit (((jtMatrix P 0).map completeIntoCohField).submatrix Fin.succ Fin.castSucc).det := by
  have hinj := ordinary_native_complete_eval_injective
  have hk : dh (cornerIdx P) P.schur ≠ 0 := kappa_ne_zero P
  have hs : P.schur ≠ 0 := by
    intro h0; apply hk; rw [h0, map_zero]
  refine ⟨?_, ?_⟩
  · rw [intrinsic_det_T, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ hinj).mpr hs
  · set T := (jtMatrix P 0).map completeIntoCohField with hT
    have hAdj : (jtMatrix P 0).adjugate (Fin.last r) 0 = dh (cornerIdx P) P.schur := by
      rw [← det_jtMatrix_zero P, SkewRibbonRecognition.Comparison.derivation_det_eq_trace,
        SkewRibbonRecognition.Comparison.jtMatrix_map_dh, Matrix.trace_mul_single]
      simp
    have hAdjMap : T.adjugate (Fin.last r) 0 = completeIntoCohField (dh (cornerIdx P) P.schur) := by
      rw [hT]
      change (completeIntoCohField.mapMatrix (jtMatrix P 0)).adjugate (Fin.last r) 0 = _
      rw [← completeIntoCohField.map_adjugate (jtMatrix P 0)]
      change completeIntoCohField ((jtMatrix P 0).adjugate (Fin.last r) 0) = _
      rw [hAdj]
    have hform := Matrix.adjugate_fin_succ_eq_det_submatrix T (Fin.last r) 0
    have hsub : T.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last r)) =
        T.submatrix Fin.succ Fin.castSucc := by
      rw [Fin.succAbove_last]; rfl
    rw [hsub, hAdjMap] at hform
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hform
    exact (map_ne_zero_iff _ hinj).mpr hk hform

/-- **The terminal column, unconditionally.** -/
theorem intrinsic_last_col' (P : Profile r) (h : P.xi 0 = (w : ℤ)) (a : Fin (w + 1)) :
    noTailIntrinsicInverse P h a (Fin.last w) =
      noTailIntrinsicInverse P h 0 (Fin.last w) *
        positiveRawEmbedding ((physicalCoframe (profileBetaDiagram P)).coeff a.val) :=
  intrinsic_last_col P h (intrinsic_units P).1 (intrinsic_units P).2 a

/-- **The initial row, unconditionally.** -/
theorem intrinsic_first_row' (P : Profile r) (h : P.xi 0 = (w : ℤ)) (y : Fin (w + 1)) :
    noTailIntrinsicInverse P h 0 y =
      noTailIntrinsicInverse P h 0 (Fin.last w) *
        positiveRawEmbedding ((profileReflectedCoframe P).coeff (w - y.val)) :=
  intrinsic_first_row P h (intrinsic_units P).1 (intrinsic_units P).2 y

end Columns

end SkewRestorationBash
