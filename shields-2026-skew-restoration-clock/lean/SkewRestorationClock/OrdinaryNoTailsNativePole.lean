/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTailsPanelRead

/-!
# The monic of the actual connected marked panel

The connected diagram read from the literal window has the same retained
flags as the original window. Match the two inverse matrices over the fixed
physical alphabet before computing the adjugate corner. Both conjugating
factors are the actual complete creation gauge of that whole reading.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing
open SkewAreaInduction (profileBetaDiagram native_beta_words)
open SkewRibbonPeriod (betaX betaY)
open SkewRibbonRecognition.Comparison (jtMatrix jtMatrix_map_dh derivation_det_eq_trace
  det_jtMatrix_zero dh cornerIdx kappa_ne_zero schur_not_dvd_kappa)
open SkewCoframeRigidity.Coframe (CohRing CohField physSpec physInclude physSpec_letterOf
  letterOf_map letterOf rowPos colPos rowPos_cast colPos_cast)

section Native

variable {w r : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) CohField

private def noTailFullLabel (f : Fin (r + 1) → ℤ) (hi : Function.Injective f)
    (hlo : ∀ i, 0 ≤ f i) (hhi : ∀ i, f i ≤ (w : ℤ)) : Fin (r + 1) ↪ Fin (w + 1) :=
  ⟨fun i => ⟨(f i).toNat, by have := hlo i; have := hhi i; omega⟩,
    fun i j h => hi (by
      have he := congrArg Fin.val h
      change (f i).toNat = (f j).toNat at he
      have := hlo i
      have := hlo j
      omega)⟩

/-- The complete connected panel's rows, including its true terminal row. -/
def noTailFullRows (P : Profile r) (h : P.xi 0 = (w : ℤ)) : Fin (r + 1) ↪ Fin (w + 1) :=
  noTailFullLabel P.xi P.xi_strictAnti.injective (fun i => (P.xi_pos i).le)
    fun i => (P.xi_strictAnti.antitone (Fin.zero_le i)).trans_eq h

/-- The complete connected panel's columns, including its true initial column. -/
def noTailFullCols (P : Profile r) (h : P.xi 0 = (w : ℤ)) : Fin (r + 1) ↪ Fin (w + 1) :=
  noTailFullLabel P.zeta P.zeta_strictAnti.injective P.zeta_nonneg (fun i => by
    have hx := P.xi_strictAnti.antitone (Fin.zero_le i)
    have hr := P.r_pos i
    have hs := P.xi_sub_zeta i
    omega)

private theorem no_tail_full_row_int (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i : Fin (r + 1)) :
    ((noTailFullRows P h i).val : ℤ) = P.xi i := Int.toNat_of_nonneg (P.xi_pos i).le

private theorem no_tail_full_col_int (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i : Fin (r + 1)) :
    ((noTailFullCols P h i).val : ℤ) = P.zeta i := Int.toNat_of_nonneg (P.zeta_nonneg i)

private theorem no_tail_eval_letter (k : ℤ) :
    completeIntoCohField (SkewGluing.hh k) = letterOf physicalLetters k := by
  have hletters : (fun j : ℕ => algebraMap CohRing CohField (physSpec (MvPolynomial.X j))) =
      physicalLetters := by
    funext j
    by_cases hj : j = 0 <;>
      simp [physSpec, physicalLetters, SkewCoframeRigidity.Coframe.cohLetters, hj]
  rw [← SkewRibbonRecognition.Endpoints.complete_eq_hh]
  change algebraMap CohRing CohField (physInclude (SkewCofactorIndependence.complete k)) = _
  rw [← physSpec_letterOf, ← letterOf_map physSpec (map_zero physSpec),
    ← letterOf_map (algebraMap CohRing CohField) (map_zero _), hletters]

/-- The full fixed-unit matrix in the intrinsic indexing of the recovered panel. -/
theorem no_tail_full_raw (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (physicalRawMatrix (w + 1)).submatrix (noTailFullRows P h) (noTailFullCols P h) =
      (jtMatrix P 0).map completeIntoCohField := by
  apply Matrix.ext
  intro i j
  change physicalRawMatrix (w + 1) (noTailFullRows P h i) (noTailFullCols P h j) =
    completeIntoCohField (SkewGluing.hh (0 + P.xi i - P.zeta j))
  rw [physical_raw_matrix_apply, no_tail_full_row_int, no_tail_full_col_int, zero_add,
    no_tail_eval_letter]

/-- The intrinsic monic in the actual fixed physical field. -/
noncomputable def noTailPanelMonic (P : Profile r) : CohField :=
  completeIntoCohField P.schur / completeIntoCohField (dh (cornerIdx P) P.schur)

/-- The full retained panel in the intrinsic indexing. The extra row and
column are read at the actual extremal flags of the connected profile. -/
noncomputable def noTailIntrinsicInverse (P : Profile r) (h : P.xi 0 = (w : ℤ)) : Mat :=
  embeddedNegativeInverse (noTailFullRows P h) (noTailFullCols P h)
    (((jtMatrix P 0).map completeIntoCohField)⁻¹)

private theorem no_tail_entry_at_flags {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Fin (w + 1)) (cols : J ↪ Fin (w + 1))
    (B : Matrix J I CohField) (j : J) (i : I) :
    embeddedNegativeInverse rows cols B (cols j) (rows i) = -B j i := by
  classical
  let E : Mat := 1
  change (-((E.submatrix cols id).transpose * B * E.submatrix rows id)) (cols j) (rows i) = _
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · change -(E (cols j) (cols j) * B j i * E (rows i) (rows i)) = -B j i
      rw [show E (cols j) (cols j) = 1 from Matrix.one_apply_eq (cols j),
        show E (rows i) (rows i) = 1 from Matrix.one_apply_eq (rows i), one_mul, mul_one]
    · intro k _ hk
      change E (cols k) (cols j) * B k i = 0
      rw [show E (cols k) (cols j) = 0 from Matrix.one_apply_ne (fun e => hk (cols.injective e)),
        zero_mul]
    · simp
  · intro k _ hk
    change (((E.submatrix cols id).transpose * B) (cols j) k) * E (rows k) (rows i) = 0
    rw [show E (rows k) (rows i) = 0 from Matrix.one_apply_ne (fun e => hk (rows.injective e)),
      mul_zero]
  · simp

/-- The upper entry of a complete connected panel is the negative reciprocal
of its actual Schur/cofactor quotient. Both determinants use the same unit. -/
theorem no_tail_intrinsic_top (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailIntrinsicInverse P h 0 (Fin.last w) = -(noTailPanelMonic P)⁻¹ := by
  let T := jtMatrix P 0
  let e := completeIntoCohField
  let A := T.map e
  have hRow : noTailFullRows P h 0 = Fin.last w :=
    Fin.ext (by exact_mod_cast (no_tail_full_row_int P h 0).trans h)
  have hCol : noTailFullCols P h (Fin.last r) = 0 := by
    apply Fin.ext
    change (noTailFullCols P h (Fin.last r)).val = 0
    exact Int.ofNat_inj.mp ((no_tail_full_col_int P h (Fin.last r)).trans P.zeta_last)
  have hAdj : T.adjugate (Fin.last r) 0 = dh (cornerIdx P) P.schur := by
    change (jtMatrix P 0).adjugate (Fin.last r) 0 = _
    rw [← det_jtMatrix_zero P, derivation_det_eq_trace, jtMatrix_map_dh, Matrix.trace_mul_single]
    simp
  have hDet : A.det = e P.schur := by
    rw [← det_jtMatrix_zero P]
    exact (e.map_det T).symm
  have hAdjMap : A.adjugate (Fin.last r) 0 = e (dh (cornerIdx P) P.schur) := by
    change (e.mapMatrix T).adjugate (Fin.last r) 0 = _
    rw [← e.map_adjugate T]
    change e (T.adjugate (Fin.last r) 0) = e (dh (cornerIdx P) P.schur)
    exact congrArg e hAdj
  change embeddedNegativeInverse (noTailFullRows P h) (noTailFullCols P h) A⁻¹
    0 (Fin.last w) = -(e P.schur / e (dh (cornerIdx P) P.schur))⁻¹
  rw [← hRow, ← hCol, no_tail_entry_at_flags, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_apply, smul_eq_mul, hDet, hAdjMap, inv_div, div_eq_mul_inv]
  ring

end Native

section Placement

variable {n a w : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem no_tail_proper_ranges_word (D : NoTailRead n) (hD : IsConnectedSkew D.diagram)
    (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔ Xw D.diagram x.val = 1) ∧
      (x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        Yw D.diagram x.val = 1) := by
  let P := (cellProfile D.diagram).2
  have hspan : (span D.diagram : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hxN : (x.val : ℤ) < span D.diagram := by rw [hspan]; exact_mod_cast x.isLt
  have hx₀ : (0 : ℤ) < x.val := by exact_mod_cast hx
  have h := native_beta_words hD hx₀.le hxN.le
  have hr : x ∈ Set.range (wholeProperRows P D.top) ↔ (x.val : ℤ) ∈ betaX D.diagram := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (whole_proper_row_int P D.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        change P.xi 0 = (x.val : ℤ) at hi
        rw [D.top] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_row_int P D.top j).trans hj)⟩
  have hc : x ∈ Set.range (wholeProperCols P D.top) ↔ (x.val : ℤ) ∈ betaY D.diagram := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _,
        (whole_proper_col_int P D.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        change P.zeta (Fin.last _) = (x.val : ℤ) at hi
        rw [P.zeta_last] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_col_int P D.top j).trans hj)⟩
  exact ⟨hr.trans h.1, hc.trans h.2⟩

/-- Read the full actual inverse of the marked panel in its own gauge.
The diagram `U` is matched by its entire literal word, including both ends;
`ordinary_no_tail_read_live_panel` supplies it at a nonzero actual corner. -/
theorem ordinary_no_tail_actual_panel_inverse (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hU' : (cellProfile U).2.xi 0 = (w : ℤ))
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    let P := (cellProfile D.diagram).2
    let g := wholeCreationCoefficients P D.top
    let hg : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
      (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
    D.Q.submatrix (strideWindow h) (strideWindow h) =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
        (noTailIntrinsicInverse (cellProfile U).2 hU') := by
  intro P g hg
  let R := wholeProperRows P D.top
  let C := wholeProperCols P D.top
  let B := wholeProperInverse P
  let E := profileBetaDiagram P
  let W := strideWindow h
  let Q := (cellProfile U).2
  let rows := noTailFullRows Q hU'
  let cols := noTailFullCols Q hU'
  have hcut {c : ℕ} (hc : HasPhysicalSquareCutBefore D.diagram c) :
      HasSquareCutBefore (fun i => (R i).val) (fun i => (C i).val) c := by
    intro i
    have hr := rowPos_cast E i
    have hs := colPos_cast E i
    change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
    change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hs
    rw [P.zeta_last, sub_zero] at hr hs
    have hR : (R i).val = rowPos E i := by
      exact_mod_cast (whole_proper_row_int P D.top i).trans hr.symm
    have hC : (C i).val = colPos E i := by
      exact_mod_cast (whole_proper_col_int P D.top i).trans hs.symm
    change (R i).val < c ↔ (C i).val < c
    rw [hR, hC]
    exact hc i
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P D.top
  obtain ⟨s, rr, cc, b, _, iBA, hR, hC, hi⟩ :=
    empty_window_native h R C B hAB hBA (hcut c₀) (hcut c₁)
  have hr (i : Fin (w + 1)) : i ∈ Set.range rows ↔ (i.val : ℤ) ∈ betaX U := by
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (no_tail_full_row_int Q hU' j).symm⟩
    · intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, Fin.ext (by exact_mod_cast (no_tail_full_row_int Q hU' j).trans hj)⟩
  have hc (i : Fin (w + 1)) : i ∈ Set.range cols ↔ (i.val : ℤ) ∈ betaY U := by
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (no_tail_full_col_int Q hU' j).symm⟩
    · intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, Fin.ext (by exact_mod_cast (no_tail_full_col_int Q hU' j).trans hj)⟩
  have hflags (i : Fin (w + 1)) :
      (i ∈ Set.range rr ↔ i ∈ Set.range rows) ∧ (i ∈ Set.range cc ↔ i ∈ Set.range cols) := by
    have ik : i.val ≤ w := Nat.lt_succ_iff.mp i.isLt
    have ikZ : (i.val : ℤ) ≤ span U := by rw [hspan]; exact_mod_cast ik
    obtain ⟨huR, huC⟩ := native_beta_words hU (by positivity) ikZ
    obtain ⟨hdR, hdC⟩ := no_tail_proper_ranges_word D hD (W i)
      (by change 0 < a + i.val; omega)
    obtain ⟨hx, hy⟩ := hword i.val ik
    have ex : Xw D.diagram ((W i).val : ℤ) = Xw U (i.val : ℤ) := hx
    have ey : Yw D.diagram ((W i).val : ℤ) = Yw U (i.val : ℤ) := hy
    exact ⟨(hR i).trans (hdR.trans ((congrArg (· = (1 : ℤ)) ex).to_iff.trans
        (huR.symm.trans (hr i).symm))),
      (hC i).trans (hdC.trans ((congrArg (· = (1 : ℤ)) ey).to_iff.trans
        (huC.symm.trans (hc i).symm)))⟩
  let A := (jtMatrix Q 0).map completeIntoCohField
  have hA : (physicalRawMatrix (w + 1)).submatrix rows cols = A := no_tail_full_raw Q hU'
  have hdet : A.det = completeIntoCohField Q.schur := by
    rw [← det_jtMatrix_zero Q]
    exact (completeIntoCohField.map_det _).symm
  have hiA : (physicalRawMatrix (w + 1)).submatrix rows cols * A⁻¹ = 1 := by
    rw [hA]
    apply Matrix.mul_nonsing_inv
    rw [hdet, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff completeIntoCohField ordinary_native_complete_eval_injective).mpr
      (barekatIrreducibility _ Q).ne_zero
  have hReturn := embedded_inverse_eq_of_flag_ranges rr cc rows cols (physicalRawMatrix (w + 1))
    b A⁻¹ iBA hiA (Set.ext fun i => (hflags i).1) (Set.ext fun i => (hflags i).2)
  let Praw := embeddedNegativeInverse R C B
  change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg) Praw).submatrix W W = _
  rw [ordinary_normalized_window Praw h g hg
    (ordinary_raw_cut_of_square_flags R C B hBA _ (hcut c₀))
    (ordinary_raw_cut_of_square_flags R C B hBA _ (hcut c₁))]
  exact congrArg (normalizedInverse (toeplitzGaugeUnit (w + 1) hg)) (hi.trans hReturn)

private theorem no_tail_normalized_upper_corner (c : ℕ → CohField) (hc : c 0 = 1)
    (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) hc) M 0 (Fin.last w) = M 0 (Fin.last w) := by
  let A := Shields.toeplitzLower (Shields.recipCoeff c) (w + 1)
  let B := Shields.toeplitzLower c (w + 1)
  have ha : (A * M) 0 (Fin.last w) = M 0 (Fin.last w) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [A]
    · intro i _ hi
      have hv : ¬ i.val ≤ 0 := fun he => hi (Fin.ext (Nat.le_zero.mp he))
      change Shields.toeplitzLower (Shields.recipCoeff c) (w + 1) 0 i * M i (Fin.last w) = 0
      rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_right hv, zero_mul]
    · simp
  change (A * M * B) 0 (Fin.last w) = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · simpa only [B, Shields.toeplitzLower_apply, le_refl, ite_true, Nat.sub_self, hc, mul_one]
      using ha
  · intro i _ hi
    have hv : ¬ w ≤ i.val := by
      intro he
      have := i.isLt
      apply hi
      exact Fin.ext (by change i.val = w; omega)
    change (A * M) 0 i * Shields.toeplitzLower c (w + 1) i (Fin.last w) = 0
    rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_right hv, mul_zero]
  · simp

/-- The original physical top corner is the intrinsic monic of the panel
read from its flags. This equality is in the original raw field and is
independent of the individual true cap allocation. -/
theorem ordinary_no_tail_actual_panel_monic (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
      -(noTailPanelMonic (cellProfile U).2)⁻¹ := by
  have hU' : (cellProfile U).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  have he := ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hU' hword
  have hh := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => M 0 (Fin.last w)) he
  let P := (cellProfile D.diagram).2
  let g := wholeCreationCoefficients P D.top
  have hg : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
    (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
  calc
    _ = normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
        (noTailIntrinsicInverse (cellProfile U).2 hU') 0 (Fin.last w) := hh
    _ = noTailIntrinsicInverse (cellProfile U).2 hU' 0 (Fin.last w) :=
      no_tail_normalized_upper_corner g hg _
    _ = _ := no_tail_intrinsic_top (cellProfile U).2 hU'

end Placement

end SkewRestorationClock
