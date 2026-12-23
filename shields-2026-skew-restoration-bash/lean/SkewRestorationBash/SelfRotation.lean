/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.Conormal.CapCut
import SkewRibbonPeriod.Contacts.Leading.Desc
import SkewRibbonPeriod.Empty.ExitOne
import SkewCoframeRigidity.Coframe.Coherent
import SkewRestorationBash.ActualWeakCap
import SkewRestorationBash.NativePower

/-!
# Whole self-rotation and the native square

The monic whole and its two complete cap coframes come from the original
connected profile. Schur equality gives the paired product at the full span;
a whole half-turn identifies the two coframes of the source. This is the
observation used by `a24cap:self-rotation-singleton`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod.Response MvPolynomial
open SkewCoframeRigidity.Coframe (CohField CohRing letterOf letterOf_of_neg
  letterOf_of_nonneg physInclude physInclude_injective)

variable {r s n : ℕ}

/-- The full lower proper row flags, excluding the greatest row only. -/
def wholeProperRowFlags (P : Profile r) : Fin r → ℤ := P.xi ∘ Fin.succ

/-- The full proper column flags, excluding the least column at zero only. -/
def wholeProperColFlags (P : Profile r) : Fin r → ℤ := P.zeta ∘ Fin.castSucc

private theorem proper_row_pos (P : Profile r) (i : Fin r) : 0 < wholeProperRowFlags P i :=
  P.xi_pos _

private theorem proper_col_pos (P : Profile r) (i : Fin r) : 0 < wholeProperColFlags P i := by
  change 0 < P.zeta i.castSucc
  have h : P.zeta (Fin.last r) < P.zeta i.castSucc :=
    P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rwa [P.zeta_last] at h

private theorem proper_row_lt_top (P : Profile r) (i : Fin r) :
    wholeProperRowFlags P i < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)

private theorem proper_col_lt_top (P : Profile r) (i : Fin r) :
    wholeProperColFlags P i < P.xi 0 :=
  (P.zeta_le_xi_succ i).trans_lt (proper_row_lt_top P i)

/-- The monic normalized whole is the Schur complement of the complete proper matrix. -/
noncomputable def profileMonicWhole (P : Profile r) : LamK :=
  srcF (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0)

/-- The forward creation coframe of the entire proper weak cap. -/
noncomputable def profileForwardCoframe (P : Profile r) : Polynomial LamK :=
  srcR (wholeProperRowFlags P) (wholeProperColFlags P)

/-- The opposite creation coframe is the forward one of the actual whole rotation. -/
noncomputable def profileReflectedCoframe (P : Profile r) : Polynomial LamK :=
  profileForwardCoframe P.rotate

/-- The two analytic endpoint formulas read the forward and genuinely reflected caps. -/
theorem profile_reflected_coframe_eq (P : Profile r) :
    profileReflectedCoframe P = srcL (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) := by
  rw [SkewRibbonPeriod.srcL_eq_srcR_rev]
  unfold profileReflectedCoframe profileForwardCoframe
  congr 1
  · funext i
    simp only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply,
      P.xi_rotate, Fin.rev_succ]
  · funext i
    simp only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply,
      P.zeta_rotate, Fin.rev_castSucc]

/-- The normalized extreme label is unchanged by the actual half-turn. -/
theorem profile_rotate_top (P : Profile r) : P.rotate.xi 0 = P.xi 0 := by
  rw [P.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]

/-- The signed proper cofactor is the nonzero top derivative of the whole. -/
theorem profile_top_derivative_ne_zero (P : Profile r) (N : ℕ+)
    (hN : ((N : ℕ) : ℤ) = P.xi 0) : iota (pderiv N P.schur) ≠ 0 := by
  have h := SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
  rw [h]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (SkewRibbonPeriod.kappa_ne_zero_profile P))

/-- The Schur-complement whole is exactly the whole divided by its top derivative. -/
theorem profile_monic_whole_eq_div (P : Profile r) (N : ℕ+)
    (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    profileMonicWhole P = iota P.schur / iota (pderiv N P.schur) := by
  have htop : pderiv N P.schur = (-1 : Lambda) ^ r *
      (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det :=
    SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
  apply (eq_div_iff (profile_top_derivative_ne_zero P N hN)).mpr
  rw [mul_comm, htop, schur_eq_det_jtMatrix]
  exact (iota_det_eq P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)
    (SkewRibbonPeriod.kappa_ne_zero_profile P)).symm

/-- The complete physical gradient, including inverse motion, reads the paired cap. -/
theorem profile_monic_gradient (P : Profile r) (m : ℕ+)
    (hm : ((m : ℕ) : ℤ) ≤ P.xi 0) :
    gradK m (profileMonicWhole P) =
      (profileForwardCoframe P * profileReflectedCoframe P).coeff (P.xi 0 - (m : ℕ)).toNat := by
  rw [profile_reflected_coframe_eq]
  exact gradient_product _ _ _ (SkewRibbonPeriod.kappa_ne_zero_profile P)
    (fun i => (proper_col_pos P i).le) (fun i => (proper_row_lt_top P i).le) m hm

/-- Whole Schur equality fixes the paired cap product in every degree strictly below
its actual top label, without differentiating any localized or reduced observation. -/
theorem profile_paired_product_coeff_eq (A : Profile r) (B : Profile s) (N : ℕ+)
    (hA : ((N : ℕ) : ℤ) = A.xi 0) (hB : ((N : ℕ) : ℤ) = B.xi 0)
    (h : A.schur = B.schur) (k : Fin (N : ℕ)) :
    (profileForwardCoframe A * profileReflectedCoframe A).coeff k.val =
      (profileForwardCoframe B * profileReflectedCoframe B).coeff k.val := by
  have he : profileMonicWhole A = profileMonicWhole B := by
    rw [profile_monic_whole_eq_div A N hA, profile_monic_whole_eq_div B N hB, h]
  let m : ℕ+ := ⟨(N : ℕ) - k.val, Nat.sub_pos_of_lt k.isLt⟩
  have hm : (m : ℕ) = (N : ℕ) - k.val := rfl
  have htop : ((m : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) := by rw [hm]; exact_mod_cast Nat.sub_le _ _
  have hk : (((N : ℕ) : ℤ) - (m : ℕ)).toNat = k.val := by
    have := k.isLt
    omega
  have ha := profile_monic_gradient A m (htop.trans_eq hA)
  have hb := profile_monic_gradient B m (htop.trans_eq hB)
  rw [← hA, hk] at ha
  rw [← hB, hk] at hb
  exact ha.symm.trans ((congrArg (gradK m) he).trans hb)

private theorem cell_profile_top {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).2.xi 0 = (span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hs : span D = span (cellProfile D).2.cells :=
    (congrArg span hv).trans (span_translate v)
  exact (Profile.span_cells (cellProfile D).2).symm.trans (congrArg (fun k : ℕ => (k : ℤ)) hs.symm)

private theorem cell_profile_self_rotate {A : Diagram} (hA : IsConnectedSkew A)
    (hself : ∃ v, rotate A = translate v A) : (cellProfile A).2.rotate = (cellProfile A).2 := by
  have h := (cellProfile_eq_iff hA (isConnectedSkew_rotate hA)).mpr hself
  rw [cellProfile_rotate hA] at h
  have h' : (⟨(cellProfile A).1, (cellProfile A).2⟩ : AnyProfile) =
      ⟨(cellProfile A).1, (cellProfile A).2.rotate⟩ := h
  exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2).symm

/-- Schur equality with an actual self-turned whole supplies the exact native square
observation in the original physical fraction field, at every degree below the common span. -/
theorem self_rotation_paired_product {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hself : ∃ v, rotate A = translate v A)
    (hSchur : cellSchur A = cellSchur B) (k : Fin (span A)) :
    (profileForwardCoframe (cellProfile B).2 * profileReflectedCoframe (cellProfile B).2).coeff
      k.val = (profileForwardCoframe (cellProfile A).2 ^ 2).coeff k.val := by
  have hspan : 0 < span A := by
    have h := (cellProfile A).2.xi_pos 0
    rw [cell_profile_top hA] at h
    exact_mod_cast h
  let N : ℕ+ := ⟨span A, hspan⟩
  have hNA : ((N : ℕ) : ℤ) = (cellProfile A).2.xi 0 := (cell_profile_top hA).symm
  have hNB : ((N : ℕ) : ℤ) = (cellProfile B).2.xi 0 := by
    change (span A : ℤ) = _
    rw [cell_profile_top hB, span_eq_of_cellSchur_eq hA hB hSchur]
  have hs : (cellProfile A).2.schur = (cellProfile B).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hA, cellSchur_of_isConnectedSkew hB] using hSchur
  have hp := profile_paired_product_coeff_eq (cellProfile A).2 (cellProfile B).2 N hNA hNB hs k
  have hr :
      profileReflectedCoframe (cellProfile A).2 = profileForwardCoframe (cellProfile A).2 := by
    unfold profileReflectedCoframe
    rw [cell_profile_self_rotate hA hself]
  rw [hr, ← pow_two] at hp
  exact hp.symm

/-- Include the original fraction field by renaming positive letters only.
The fixed unit remains `1`, not the additional coherent variable at zero. -/
noncomputable def positiveRawEmbedding : LamK →+* CohField :=
  IsFractionRing.lift (g := (algebraMap CohRing CohField).comp physInclude.toRingHom)
    ((IsFractionRing.injective CohRing CohField).comp physInclude_injective)

private theorem positive_raw_embedding_hh (m : ℤ) :
    positiveRawEmbedding (iota (hh m)) = letterOf physicalLetters m := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [hh_of_neg h, map_zero, map_zero, letterOf_of_neg _ h]
  · simp [hh_zero, letterOf, physicalLetters]
  · let k : ℕ+ := ⟨m.toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = m := Int.toNat_of_nonneg h.le
    rw [← hk, hh_pnat, letterOf_of_nonneg _ (by positivity), Int.toNat_natCast]
    unfold positiveRawEmbedding
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap CohRing CohField (physInclude (MvPolynomial.X k)) = physicalLetters k
    rw [show physInclude (MvPolynomial.X k) = MvPolynomial.X (k : ℕ) from
      MvPolynomial.rename_X _ _, physicalLetters, ite_eq_right (Nat.ne_of_gt k.pos)]
    rfl

local notation "Top" => ((n + 1 : ℕ) : ℤ)

private def boundedFlags (f : Fin r → ℤ) (hf : Function.Injective f)
    (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i < Top) : Fin r ↪ Fin (n + 1) where
  toFun i := ⟨(f i).toNat, by have := h₀ i; have := h₁ i; omega⟩
  inj' := by
    intro i j e
    apply hf
    have h := congrArg Fin.val e
    change (f i).toNat = (f j).toNat at h
    have hi := h₀ i
    have hj := h₀ j
    omega

/-- The output of deleting just the greatest row of the normalized whole. -/
def wholeProperRows (P : Profile r) (h : P.xi 0 = Top) : Fin r ↪ Fin (n + 1) :=
  boundedFlags (wholeProperRowFlags P) P.minor_strictAnti.1.injective
    (fun i => (proper_row_pos P i).le) (fun i => (proper_row_lt_top P i).trans_eq h)

/-- The output of deleting just the least column of the normalized whole. -/
def wholeProperCols (P : Profile r) (h : P.xi 0 = Top) : Fin r ↪ Fin (n + 1) :=
  boundedFlags (wholeProperColFlags P) P.minor_strictAnti.2.injective
    (fun i => (proper_col_pos P i).le) (fun i => (proper_col_lt_top P i).trans_eq h)

@[simp] theorem whole_proper_row_int (P : Profile r) (h : P.xi 0 = Top) (i : Fin r) :
    ((wholeProperRows P h i).val : ℤ) = wholeProperRowFlags P i :=
  Int.toNat_of_nonneg (proper_row_pos P i).le

@[simp] theorem whole_proper_col_int (P : Profile r) (h : P.xi 0 = Top) (i : Fin r) :
    ((wholeProperCols P h i).val : ℤ) = wholeProperColFlags P i :=
  Int.toNat_of_nonneg (proper_col_pos P i).le

theorem whole_proper_rows_ne_zero (P : Profile r) (h : P.xi 0 = Top) (i : Fin r) :
    wholeProperRows P h i ≠ 0 := by
  intro e
  have he := whole_proper_row_int P h i
  rw [e] at he
  have hp := proper_row_pos P i
  simp at he
  omega

theorem whole_proper_cols_ne_zero (P : Profile r) (h : P.xi 0 = Top) (i : Fin r) :
    wholeProperCols P h i ≠ 0 := by
  intro e
  have he := whole_proper_col_int P h i
  rw [e] at he
  have hp := proper_col_pos P i
  simp at he
  omega

/-- The actual inverse of the complete proper Jacobi–Trudi matrix in the physical field. -/
noncomputable def wholeProperInverse (P : Profile r) : Matrix (Fin r) (Fin r) CohField :=
  (srcMat (wholeProperRowFlags P) (wholeProperColFlags P))⁻¹ |>.map positiveRawEmbedding

private theorem whole_proper_matrix_map (P : Profile r) (h : P.xi 0 = Top) :
    (srcMat (wholeProperRowFlags P) (wholeProperColFlags P)).map positiveRawEmbedding =
      (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P h) (wholeProperCols P h) := by
  ext i j
  change positiveRawEmbedding (iota (hh (wholeProperRowFlags P i - wholeProperColFlags P j))) =
    physicalRawMatrix (n + 1) (wholeProperRows P h i) (wholeProperCols P h j)
  rw [physical_raw_matrix_apply, whole_proper_row_int, whole_proper_col_int,
    positive_raw_embedding_hh]

/-- Both inverse laws hold on the physical submatrix of the actual flags. -/
theorem whole_proper_inverse_laws (P : Profile r) (h : P.xi 0 = Top) :
    let M := (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P h) (wholeProperCols P h)
    M * wholeProperInverse P = 1 ∧ wholeProperInverse P * M = 1 := by
  let M := srcMat (wholeProperRowFlags P) (wholeProperColFlags P)
  have hunit : IsUnit M.det := srcMat_unit _ _ (SkewRibbonPeriod.kappa_ne_zero_profile P)
  dsimp only
  rw [← whole_proper_matrix_map P h]
  change positiveRawEmbedding.mapMatrix M * positiveRawEmbedding.mapMatrix M⁻¹ = 1 ∧
    positiveRawEmbedding.mapMatrix M⁻¹ * positiveRawEmbedding.mapMatrix M = 1
  constructor
  · rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
  · rw [← map_mul, Matrix.nonsing_inv_mul _ hunit, map_one]

/-- The finite coefficient sequence of the actual complete embedded solve. -/
noncomputable def wholeCreationCoefficients (P : Profile r) (h : P.xi 0 = Top) : ℕ → CohField :=
  columnCoefficients (creationColumn
    (embeddedNegativeInverse (wholeProperRows P h) (wholeProperCols P h) (wholeProperInverse P))
    (physicalRawMatrix (n + 1)) (Pi.single 0 1))

private theorem embedded_solve_apply {ι I C K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    [Fintype C] [Field K] (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    (v : ι → K) (i : ι) :
    (embeddedNegativeInverse rows cols B *ᵥ v) i =
      -∑ j : C, if i = cols j then (B *ᵥ (v ∘ rows)) j else 0 := by
  let S := (1 : Matrix ι ι K).submatrix rows id
  let E := ((1 : Matrix ι ι K).submatrix cols id).transpose
  have hs : S *ᵥ v = v ∘ rows := by
    funext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (rows k)]
    · change (1 : Matrix ι ι K) (rows k) (rows k) * v (rows k) = v (rows k)
      rw [Matrix.one_apply_eq, one_mul]
    · intro a _ ha
      change (1 : Matrix ι ι K) (rows k) a * v a = 0
      rw [Matrix.one_apply_ne' ha, zero_mul]
    · simp
  change ((-(E * B * S)) *ᵥ v) i = _
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (1 : Matrix ι ι K) (cols j) i * (B *ᵥ (v ∘ rows)) j =
    if i = cols j then (B *ᵥ (v ∘ rows)) j else 0
  by_cases he : i = cols j
  · subst i
    rw [Matrix.one_apply_eq, one_mul, ite_eq_left rfl]
  · rw [ite_eq_right he, Matrix.one_apply_ne' he, zero_mul]

/-- The actual forward-cap solve equals the analytic coframe read from the monic whole,
coefficient by coefficient at the full native precision. -/
theorem whole_creation_coefficients_eq (P : Profile r) (h : P.xi 0 = Top) (k : Fin (n + 1)) :
    wholeCreationCoefficients P h k.val =
      ((profileForwardCoframe P).map positiveRawEmbedding).coeff k.val := by
  let H := physicalRawMatrix (n + 1)
  let e : Fin (n + 1) → CohField := Pi.single 0 1
  let I := wholeProperRowFlags P
  let C := wholeProperColFlags P
  let rows := wholeProperRows P h
  let cols := wholeProperCols P h
  have hb : (H *ᵥ e) ∘ rows = positiveRawEmbedding ∘ srcB I := by
    funext i
    change (H *ᵥ Pi.single 0 1) (rows i) = positiveRawEmbedding (iota (hh (I i)))
    rw [Matrix.mulVec_single_one]
    change physicalRawMatrix (n + 1) (rows i) 0 = _
    rw [physical_raw_matrix_apply, whole_proper_row_int]
    simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using
      (positive_raw_embedding_hh (I i)).symm
  have hsol (j : Fin r) :
      (wholeProperInverse P *ᵥ ((H *ᵥ e) ∘ rows)) j = positiveRawEmbedding (srcU I C j) := by
    rw [hb]
    exact (positiveRawEmbedding.map_mulVec ((srcMat I C)⁻¹) (srcB I) j).symm
  have he : e k = if k.val = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k; simp [e]
    · have hval : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
      simp [e, Pi.single_eq_of_ne hk, hval]
  have hc (j : Fin r) : k = cols j ↔ k.val = (C j).toNat := by
    change k = cols j ↔ k.val = (cols j).val
    exact ⟨congrArg Fin.val, fun hv => Fin.ext hv⟩
  unfold wholeCreationCoefficients columnCoefficients
  rw [dite_eq_left k.isLt]
  change e k + (embeddedNegativeInverse rows cols (wholeProperInverse P) *ᵥ (H *ᵥ e)) k = _
  rw [embedded_solve_apply, he, ← sub_eq_add_neg, Polynomial.coeff_map, profileForwardCoframe,
    srcR, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, map_sub, map_sum]
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [hsol, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = cols j
    · rw [ite_eq_left hk, ite_eq_left ((hc j).mp hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun hval => hk ((hc j).mpr hval)), map_zero]

private theorem convCoeff_eq_product_coeff (a b : ℕ → CohField) (R L : Polynomial CohField)
    (ha : ∀ k : Fin (n + 1), a k.val = R.coeff k.val)
    (hb : ∀ k : Fin (n + 1), b k.val = L.coeff k.val) (k : Fin (n + 1)) :
    Shields.convCoeff a b k.val = (R * L).coeff k.val := by
  rw [mul_comm R L, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Shields.convCoeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n + 1 := by have := Finset.mem_range.mp hj; have := k.isLt; omega
  have hd : k.val - j < n + 1 := (Nat.sub_le _ _).trans_lt k.isLt
  rw [ha ⟨k.val - j, hd⟩, hb ⟨j, hj'⟩, mul_comm]

/-- The square observed from the unchanged whole equality is the convolution of the
three actual physical embedded solves, including the cap of the whole-turned mate. -/
theorem self_rotation_creation_square {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hself : ∃ v, rotate A = translate v A)
    (hSchur : cellSchur A = cellSchur B)
    (hNA : (cellProfile A).2.xi 0 = Top) (hNB : (cellProfile B).2.xi 0 = Top)
    (k : Fin (n + 1)) :
    Shields.convCoeff (wholeCreationCoefficients (cellProfile B).2 hNB)
        (wholeCreationCoefficients (cellProfile B).2.rotate
          ((profile_rotate_top (cellProfile B).2).trans hNB)) k.val =
      Shields.convCoeff (wholeCreationCoefficients (cellProfile A).2 hNA)
        (wholeCreationCoefficients (cellProfile A).2 hNA) k.val := by
  have hspan : span A = n + 1 := by
    have he := (cell_profile_top hA).symm.trans hNA
    exact_mod_cast he
  let j : Fin (span A) := ⟨k.val, by rw [hspan]; exact k.isLt⟩
  have hp := congrArg positiveRawEmbedding (self_rotation_paired_product hA hB hself hSchur j)
  change positiveRawEmbedding
      ((profileForwardCoframe (cellProfile B).2 * profileReflectedCoframe (cellProfile B).2).coeff
        k.val) =
    positiveRawEmbedding ((profileForwardCoframe (cellProfile A).2 ^ 2).coeff k.val) at hp
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow,
    pow_two] at hp
  rw [convCoeff_eq_product_coeff _ _ _ _ (whole_creation_coefficients_eq _ _)
    (whole_creation_coefficients_eq _ _) k,
    convCoeff_eq_product_coeff _ _ _ _ (whole_creation_coefficients_eq _ _)
      (whole_creation_coefficients_eq _ _) k]
  exact hp

private theorem ordered_lists_eq_of_range {f g : Fin r → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : Set.range f = Set.range g) : f = g := by
  let S := Finset.univ.image f
  have hc : S.card = r := by
    rw [show S = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin]
  have hm (i : Fin r) : g i ∈ S := by
    obtain ⟨j, hj⟩ : g i ∈ Set.range f := h.symm ▸ Set.mem_range_self i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  exact (SkewRibbonPeriod.Contacts.desc_unique hc hf
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
      (SkewRibbonPeriod.Contacts.desc_unique hc hg hm).symm

private theorem proper_rows_range_int (P : Profile r) (h : P.xi 0 = Top) :
    Set.range (wholeProperRowFlags P) =
      (fun k : Fin (n + 1) => (k.val : ℤ)) '' Set.range (wholeProperRows P h) := by
  rw [← Set.range_comp]
  congr 1
  exact funext (fun i => (whole_proper_row_int P h i).symm)

private theorem proper_cols_range_int (P : Profile r) (h : P.xi 0 = Top) :
    Set.range (wholeProperColFlags P) =
      (fun k : Fin (n + 1) => (k.val : ℤ)) '' Set.range (wholeProperCols P h) := by
  rw [← Set.range_comp]
  congr 1
  exact funext (fun i => (whole_proper_col_int P h i).symm)

/-- Adjoining the common greatest row and least column to the recovered complete
proper flag sets recovers the normalized profile, even across the two row counts. -/
theorem profile_eq_of_proper_flag_ranges (P : Profile r) (Q : Profile s)
    (hP : P.xi 0 = Top) (hQ : Q.xi 0 = Top)
    (hr : Set.range (wholeProperRows P hP) = Set.range (wholeProperRows Q hQ))
    (hc : Set.range (wholeProperCols P hP) = Set.range (wholeProperCols Q hQ)) :
    (⟨r, P⟩ : AnyProfile) = ⟨s, Q⟩ := by
  have hrow : Set.range (wholeProperRowFlags P) = Set.range (wholeProperRowFlags Q) := by
    rw [proper_rows_range_int P hP, proper_rows_range_int Q hQ, hr]
  have hcol : Set.range (wholeProperColFlags P) = Set.range (wholeProperColFlags Q) := by
    rw [proper_cols_range_int P hP, proper_cols_range_int Q hQ, hc]
  have hs : Finset.univ.image (wholeProperRowFlags P) =
      Finset.univ.image (wholeProperRowFlags Q) := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using
      Set.ext_iff.mp hrow x
  have hcount : r = s := by
    have e := congrArg Finset.card hs
    have hP_inj : Function.Injective (wholeProperRowFlags P) := P.minor_strictAnti.1.injective
    have hQ_inj : Function.Injective (wholeProperRowFlags Q) := Q.minor_strictAnti.1.injective
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_image_of_injective _ hQ_inj] at e
    simpa only [Finset.card_univ, Fintype.card_fin] using e
  subst s
  have hr' := ordered_lists_eq_of_range P.minor_strictAnti.1 Q.minor_strictAnti.1 hrow
  have hc' := ordered_lists_eq_of_range P.minor_strictAnti.2 Q.minor_strictAnti.2 hcol
  apply congrArg (fun X : Profile r => (⟨r, X⟩ : AnyProfile))
  apply Profile.eq_of_beta_eq
  · funext i
    exact Fin.cases (hP.trans hQ.symm) (fun j => congrFun hr' j) i
  · funext i
    exact Fin.lastCases (P.zeta_last.trans Q.zeta_last.symm) (fun j => congrFun hc' j) i

/-- Equality of the returned complete proper flag sets at common precision identifies the
original connected cell diagrams up to translation. -/
theorem translate_of_proper_flag_ranges {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hNA : (cellProfile A).2.xi 0 = Top)
    (hNB : (cellProfile B).2.xi 0 = Top)
    (hr : Set.range (wholeProperRows (cellProfile A).2 hNA) =
      Set.range (wholeProperRows (cellProfile B).2 hNB))
    (hc : Set.range (wholeProperCols (cellProfile A).2 hNA) =
      Set.range (wholeProperCols (cellProfile B).2 hNB)) :
    ∃ v, B = translate v A :=
  exists_translate_of_cellProfile_eq hA hB
    (profile_eq_of_proper_flag_ranges (cellProfile A).2 (cellProfile B).2 hNA hNB hr hc)

/-- The exact instance of `a24cap:square` used for whole self-rotation. Only the actual
forward caps of the source and mate and the cap of the actual whole-turned mate occur. -/
def WholeNativeSquareAt (n : ℕ) : Prop :=
  ∀ {r s : ℕ} (P : Profile r) (Q : Profile s)
    (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (hQ : Q.xi 0 = ((n + 1 : ℕ) : ℤ)),
    (∀ k : Fin (n + 1),
      Shields.convCoeff (wholeCreationCoefficients Q hQ)
          (wholeCreationCoefficients Q.rotate ((profile_rotate_top Q).trans hQ)) k.val =
        Shields.convCoeff (wholeCreationCoefficients P hP)
          (wholeCreationCoefficients P hP) k.val) →
    Set.range (wholeProperRows P hP) = Set.range (wholeProperRows Q hQ) ∧
      Set.range (wholeProperCols P hP) = Set.range (wholeProperCols Q hQ)

/-- `a24cap:self-rotation-singleton`, conditional only on the native square at the
common physical precision. The actual product observation and the return from literal
flags to the whole diagram are proved here. -/
theorem self_rotation_singleton_of_square {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hself : ∃ v, rotate A = translate v A)
    (hSchur : cellSchur A = cellSchur B) (hsquare : WholeNativeSquareAt (span A - 1)) :
    ∃ v, B = translate v A := by
  have hpos : 0 < span A := by
    have h := (cellProfile A).2.xi_pos 0
    rw [cell_profile_top hA] at h
    exact_mod_cast h
  have hspan : span A = span A - 1 + 1 := by omega
  have hNA : (cellProfile A).2.xi 0 = ((span A - 1 + 1 : ℕ) : ℤ) :=
    (cell_profile_top hA).trans (congrArg (fun d : ℕ => (d : ℤ)) hspan)
  have hNB : (cellProfile B).2.xi 0 = ((span A - 1 + 1 : ℕ) : ℤ) := by
    exact (cell_profile_top hB).trans (congrArg (fun d : ℕ => (d : ℤ))
      ((span_eq_of_cellSchur_eq hA hB hSchur).symm.trans hspan))
  obtain ⟨hr, hc⟩ := hsquare _ _ hNA hNB
    (self_rotation_creation_square hA hB hself hSchur hNA hNB)
  exact translate_of_proper_flag_ranges hA hB hNA hNB hr hc

/-- The whole's actual proper flags and actual inverse in the native-square interface. -/
noncomputable def wholePhysicalCoframeCap (P : Profile r) (h : P.xi 0 = Top) :
    PhysicalCoframeCap n :=
  physicalCoframeCapOfEmbeddings (wholeProperRows P h) (wholeProperCols P h)
    (wholeProperInverse P)
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P h i hi)
    (fun ⟨j, hj⟩ => whole_proper_cols_ne_zero P h j hj)
    (whole_proper_inverse_laws P h).1 (whole_proper_inverse_laws P h).2

private theorem whole_physical_cap_preserves (P : Profile r) (h : P.xi 0 = Top) :
    let cap := wholePhysicalCoframeCap P h
    Set.range cap.rowEmbedding = Set.range (wholeProperRows P h) ∧
      Set.range cap.colEmbedding = Set.range (wholeProperCols P h) ∧
      cap.negativeInverse =
        embeddedNegativeInverse (wholeProperRows P h) (wholeProperCols P h)
          (wholeProperInverse P) :=
  physical_coframe_cap_of_embeddings_preserves (wholeProperRows P h) (wholeProperCols P h)
    (wholeProperInverse P)
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P h i hi)
    (fun ⟨j, hj⟩ => whole_proper_cols_ne_zero P h j hj)
    (whole_proper_inverse_laws P h).1 (whole_proper_inverse_laws P h).2

/-- The multiplier's retained first column is the actual creation solve, padded by zero. -/
theorem retained_coefficients_eq_creation (P : Profile r) (h : P.xi 0 = Top) :
    truncatedCoefficient (coframeCoefficients (wholePhysicalCoframeCap P h).gauge) =
      wholeCreationCoefficients P h := by
  let B := wholePhysicalCoframeCap P h
  have he : B.coefficients = wholeCreationCoefficients P h := by
    unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
    rw [(whole_physical_cap_preserves P h).2.2]
  funext j
  by_cases hj : j < n + 1
  · rw [truncatedCoefficient, dite_eq_left hj]
    change (Shields.toeplitzLower B.coefficients (n + 1) *ᵥ Pi.single 0 1)
      (⟨j, hj⟩ : Fin (n + 1)) = _
    rw [toeplitz_lower_mulVec_first]
    exact congrFun he j
  · rw [truncatedCoefficient, dite_eq_right hj, wholeCreationCoefficients, columnCoefficients,
      dite_eq_right hj]

/-- Specialize the actual native square theorem to the two complete proper caps
of a whole and the forward cap of their reference whole. -/
theorem whole_native_square (n : ℕ) : WholeNativeSquareAt n := by
  intro r s P Q hP hQ hobs
  let hL := (profile_rotate_top Q).trans hQ
  let U := wholePhysicalCoframeCap Q hQ
  let V := wholePhysicalCoframeCap Q.rotate hL
  let G := wholePhysicalCoframeCap P hP
  have hprod : truncatedMul (coframeCoefficients U.gauge) (coframeCoefficients V.gauge) =
      truncatedMul (coframeCoefficients G.gauge) (coframeCoefficients G.gauge) := by
    funext k
    simpa only [truncatedMul, U, V, G, retained_coefficients_eq_creation] using hobs k
  have hflags := (native_square U V G hprod).2.1
  have hr : Set.range G.rowEmbedding = Set.range U.rowEmbedding := by
    rw [G.range_rowEmbedding, U.range_rowEmbedding, hflags.1]
  have hc : Set.range G.colEmbedding = Set.range U.colEmbedding := by
    rw [G.range_colEmbedding, U.range_colEmbedding, hflags.2]
  have hG := whole_physical_cap_preserves P hP
  have hU := whole_physical_cap_preserves Q hQ
  exact ⟨hG.1.symm.trans (hr.trans hU.1), hG.2.1.symm.trans (hc.trans hU.2.1)⟩

/-- An actual connected self-turned whole has a singleton connected Schur class
up to translation (`a24cap:self-rotation-singleton`). -/
theorem self_rotation_singleton {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hself : ∃ v, rotate A = translate v A)
    (hSchur : cellSchur A = cellSchur B) : ∃ v, B = translate v A :=
  self_rotation_singleton_of_square hA hB hself hSchur (whole_native_square _)

end SkewRestorationBash
