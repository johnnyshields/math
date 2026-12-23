/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsAffine
import SkewRestorationBash.OrdinaryNoTailsMoving

/-!
# The exact affine panel on the original proper coordinates

Use the intrinsic flag indexing only after the two literal flag lists have
been matched to the actual window. The proper minor uses the real extremal
row/column deletions. Its lower-field inverse is obtained by fixed-unit
coefficient comparison, and the cap unit is the original one.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohRing CohField physInclude)
open SkewRibbonRecognition.Comparison (jtMatrix det_jtMatrix_zero)

section PhysicalLabels

variable {w r : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Panel" => Matrix (Fin (w + 1)) (Fin (w + 1))

private def optionPanelEquiv (I : Type*) : I ⊕ Unit ≃ Option I where
  toFun := Sum.elim some (fun _ => none)
  invFun := fun
    | none => Sum.inr ()
    | some i => Sum.inl i
  left_inv x := by cases x with | inl x => rfl | inr x => cases x; rfl
  right_inv x := by cases x <;> rfl

private def panelRowOrder (r : ℕ) : Fin r ⊕ Unit ≃ Fin (r + 1) :=
  (optionPanelEquiv _).trans (finSuccEquiv r).symm

private def panelColOrder (r : ℕ) : Fin r ⊕ Unit ≃ Fin (r + 1) :=
  (optionPanelEquiv _).trans finSuccEquivLast.symm

/-- The literal full panel row list with the terminal row distinguished. -/
def noTailPanelRows (P : Profile r) (h : P.xi 0 = (w : ℤ)) : Fin r ⊕ Unit ↪ Fin (w + 1) :=
  (panelRowOrder r).toEmbedding.trans (noTailFullRows P h)

/-- The literal full panel column list with the initial column distinguished. -/
def noTailPanelCols (P : Profile r) (h : P.xi 0 = (w : ℤ)) : Fin r ⊕ Unit ↪ Fin (w + 1) :=
  (panelColOrder r).toEmbedding.trans (noTailFullCols P h)

private theorem no_tail_panel_row_inl (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i : Fin r) :
    noTailPanelRows P h (Sum.inl i) = noTailFullRows P h i.succ := by
  change noTailFullRows P h ((finSuccEquiv r).symm (some i)) = _
  rw [finSuccEquiv_symm_some]

private theorem no_tail_panel_col_inl (P : Profile r) (h : P.xi 0 = (w : ℤ)) (i : Fin r) :
    noTailPanelCols P h (Sum.inl i) = noTailFullCols P h i.castSucc := by
  change noTailFullCols P h (finSuccEquivLast.symm (some i)) = _
  rw [finSuccEquivLast_symm_some]

private theorem no_tail_panel_last (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailPanelRows P h (Sum.inr ()) = Fin.last w := by
  change noTailFullRows P h ((finSuccEquiv r).symm none) = _
  rw [finSuccEquiv_symm_none]
  apply Fin.ext
  change (P.xi 0).toNat = w
  rw [h, Int.toNat_natCast]

private theorem no_tail_panel_first (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailPanelCols P h (Sum.inr ()) = 0 := by
  change noTailFullCols P h (finSuccEquivLast.symm none) = _
  rw [finSuccEquivLast_symm_none]
  apply Fin.ext
  change (P.zeta (Fin.last r)).toNat = 0
  rw [P.zeta_last]
  rfl

/-- Include the true selected top raw in the original derivative field. -/
noncomputable def noTailTopEval (w : ℕ) : (markedCapLowerField w)[X] →+* CohField :=
  positiveRawEmbedding.comp (markedCapRawEval w)

private theorem no_tail_top_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) :=
  positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem no_tail_top_eval_const (w : ℕ) :
    (noTailTopEval w).comp Polynomial.C = noTailLowerEmbedding w := by
  ext c
  change positiveRawEmbedding (markedCapRawEval w (Polynomial.C c)) =
    positiveRawEmbedding ((algebraMap (markedCapLowerField w) PhysicalCoframeField) c)
  exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) c)

private theorem no_tail_positive_letter (k : ℕ) :
    positiveRawEmbedding (physicalCoframeLetters k) = physicalLetters k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [physicalLetters]
  · let j : ℕ+ := ⟨k, hk⟩
    unfold physicalCoframeLetters positiveRawEmbedding
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap CohRing CohField (physInclude (SkewGluing.hPos k)) = physicalLetters k
    rw [show SkewGluing.hPos k = MvPolynomial.X j from SkewGluing.hPos_pnat j,
      show physInclude (MvPolynomial.X j) = MvPolynomial.X (j : ℕ) from MvPolynomial.rename_X _ _,
      physicalLetters, ite_eq_right hk.ne']
    rfl

/-- Evaluating the full affine marked matrix gives the original fixed-unit
raw window, at every entry including the actual top raw. -/
theorem no_tail_full_eval (w : ℕ) :
    (affineHeadRaw w (livePhysicalLowerLetters w)).map (noTailTopEval w) =
      physicalRawMatrix (w + 1) := by
  let A := affineHeadRaw w (livePhysicalLowerLetters w)
  calc
    A.map (noTailTopEval w) = (A.map (markedCapRawEval w)).map positiveRawEmbedding := rfl
    _ = (Shields.toeplitzLower physicalCoframeLetters (w + 1)).map positiveRawEmbedding :=
      congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField =>
        M.map positiveRawEmbedding)
        (affine_head_raw_maps_to_physical w)
    _ = physicalRawMatrix (w + 1) := by
      ext i j
      simp only [Matrix.map_apply, physicalRawMatrix, Shields.toeplitzLower_apply]
      by_cases h : j.val ≤ i.val
      · rw [ite_eq_left h, ite_eq_left h, no_tail_positive_letter]
      · rw [ite_eq_right h, ite_eq_right h, map_zero]

/-- The proper native matrix over the lower physical field, with the two
actual extreme flags deleted. -/
noncomputable def noTailProperLower (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    Matrix (Fin r) (Fin r) Low :=
  (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
    (noTailPanelRows P h ∘ Sum.inl) (noTailPanelCols P h ∘ Sum.inl)

private theorem no_tail_proper_lower_map (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    (noTailProperLower P h).map (noTailLowerEmbedding w) =
      (physicalRawMatrix (w + 1)).submatrix
        (noTailPanelRows P h ∘ Sum.inl) (noTailPanelCols P h ∘ Sum.inl) := by
  let c : Low →+* Low[X] := Polynomial.C
  let H := Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)
  let rows := noTailPanelRows P h
  let cols := noTailPanelCols P h
  have hp := physical_anchor_replace_top_raw w
    (fun k => c (livePhysicalLowerLetters w k)) (X : Low[X]) rows cols
    (no_tail_panel_last P h) (no_tail_panel_first P h)
  have hm : Shields.toeplitzLower (fun k => c (livePhysicalLowerLetters w k)) (w + 1) =
      H.map c := by
    ext i j
    simp only [H, Matrix.map_apply, Shields.toeplitzLower_apply]
    by_cases hb : j.val ≤ i.val <;> simp [hb]
  rw [← no_tail_full_eval w]
  apply Matrix.ext
  intro i j
  have hs := congrArg (fun A : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) Low[X] =>
    A (Sum.inl i) (Sum.inl j)) hp
  change affineHeadRaw w (livePhysicalLowerLetters w) (rows (Sum.inl i)) (cols (Sum.inl j)) =
    (Shields.toeplitzLower (fun k => c (livePhysicalLowerLetters w k)) (w + 1))
      (rows (Sum.inl i)) (cols (Sum.inl j)) at hs
  rw [hm] at hs
  change noTailLowerEmbedding w (H (rows (Sum.inl i)) (cols (Sum.inl j))) =
    noTailTopEval w (affineHeadRaw w (livePhysicalLowerLetters w)
      (rows (Sum.inl i)) (cols (Sum.inl j)))
  rw [hs]
  exact congrArg (fun f : Low →+* CohField => f (H (rows (Sum.inl i)) (cols (Sum.inl j))))
    (no_tail_top_eval_const w).symm

/-- The genuine proper deletion of a connected panel is invertible over the
lower physical field, without a cap or a residue choice. -/
theorem no_tail_proper_lower_unit (P : Profile r) (h : P.xi 0 = (w : ℤ)) (hw : 0 < w) :
    IsUnit (noTailProperLower P h).det := by
  let n := w - 1
  have hn : n + 1 = w := by dsimp [n]; omega
  have hP : P.xi 0 = ((n + 1 : ℕ) : ℤ) := by rw [hn]; exact h
  have he : (physicalRawMatrix (w + 1)).submatrix
        (noTailPanelRows P h ∘ Sum.inl) (noTailPanelCols P h ∘ Sum.inl) =
      (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hP) (wholeProperCols P hP) := by
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, physical_raw_matrix_apply,
      no_tail_panel_row_inl, no_tail_panel_col_inl, whole_proper_row_int, whole_proper_col_int]
    have hr : ((noTailFullRows P h i.succ).val : ℤ) = P.xi i.succ :=
      Int.toNat_of_nonneg (P.xi_pos _).le
    have hc : ((noTailFullCols P h j.castSucc).val : ℤ) = P.zeta j.castSucc :=
      Int.toNat_of_nonneg (P.zeta_nonneg _)
    rw [hr, hc]
    rfl
  have hi := Matrix.isUnit_det_of_left_inverse (whole_proper_inverse_laws P hP).2
  rw [isUnit_iff_ne_zero]
  intro hz
  apply (isUnit_iff_ne_zero.mp hi)
  rw [← he, ← no_tail_proper_lower_map P h, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, hz, map_zero]

/-- The two actual extremal deletions give the intrinsic monic before any
cap gauge is chosen. The accompanying physical inverse identifies the
bordered indexing with the same literal connected panel. -/
theorem ordinary_no_tail_intrinsic_anchor (Q : Profile r)
    (hQ : Q.xi 0 = (w : ℤ)) (hw : 0 < w) :
    let a₀ := livePhysicalLowerLetters w
    let rows := noTailPanelRows Q hQ
    let cols := noTailPanelCols Q hQ
    let B := (noTailProperLower Q hQ)⁻¹
    let e := noTailTopEval w
    let J := (affineHeadRaw w a₀).submatrix rows cols
    let α := liveSchurRoot a₀ rows cols B
    embeddedNegativeInverse rows cols (J.map e)⁻¹ = noTailIntrinsicInverse Q hQ ∧
      e (X - Polynomial.C α) = noTailPanelMonic Q := by
  intro a₀ rows cols B e J α
  let A := (jtMatrix Q 0).map completeIntoCohField
  have He := no_tail_top_eval_injective hw
  have hb : (Shields.toeplitzLower a₀ (w + 1)).submatrix (rows ∘ Sum.inl)
      (cols ∘ Sum.inl) * B = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hQ hw)
  have hr := no_tail_panel_last Q hQ
  have hc := no_tail_panel_first Q hQ
  have hJ : (physicalRawMatrix (w + 1)).submatrix rows cols = J.map e := by
    apply Matrix.ext
    intro i j
    exact (congrFun (congrFun (no_tail_full_eval w) (rows i)) (cols j)).symm
  have hA : (physicalRawMatrix (w + 1)).submatrix (noTailFullRows Q hQ) (noTailFullCols Q hQ) = A :=
    no_tail_full_raw Q hQ
  have hAunit : IsUnit A.det := by
    change IsUnit ((completeIntoCohField.mapMatrix (jtMatrix Q 0)).det)
    rw [← RingHom.map_det, det_jtMatrix_zero Q, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ ordinary_native_complete_eval_injective).mpr
      (barekatIrreducibility _ Q).ne_zero
  have hJunit : IsUnit (J.map e).det := by
    have hRe : J.map e = A.submatrix (panelRowOrder _) (panelColOrder _) := by
      rw [← hJ, ← hA]
      rfl
    rw [hRe]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_submatrix_equiv _ _).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hAunit))
  have hR : Set.range rows = Set.range (noTailFullRows Q hQ) := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => ⟨panelRowOrder _ j, hj⟩,
      fun ⟨j, hj⟩ => ⟨(panelRowOrder _).symm j, by simpa [rows, noTailPanelRows] using hj⟩⟩
  have hC : Set.range cols = Set.range (noTailFullCols Q hQ) := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => ⟨panelColOrder _ j, hj⟩,
      fun ⟨j, hj⟩ => ⟨(panelColOrder _).symm j, by simpa [cols, noTailPanelCols] using hj⟩⟩
  have hRaw : embeddedNegativeInverse rows cols (J.map e)⁻¹ = noTailIntrinsicInverse Q hQ := by
    apply embedded_inverse_eq_of_flag_ranges rows cols (noTailFullRows Q hQ) (noTailFullCols Q hQ)
      (physicalRawMatrix (w + 1)) _ _ _ _ hR hC
    · rw [hJ, Matrix.nonsing_inv_mul _ hJunit]
    · rw [hA]
      exact Matrix.mul_nonsing_inv _ hAunit
  have htop := spanning_live_corner (w := w) e He (1 : (PowerSeries Low[X])ˣ)
    (by simp) a₀ rows cols hr hc B hb
  have htop' : embeddedNegativeInverse rows cols (J.map e)⁻¹ 0 (Fin.last w) =
      -(e (X - Polynomial.C α))⁻¹ := by
    simpa only [liveGauge, map_one, normalizedInverse, inv_one, Units.val_one,
      one_mul, mul_one] using htop
  refine ⟨hRaw, ?_⟩
  have hh := htop'.symm.trans ((congrArg (fun A : Panel CohField => A 0 (Fin.last w)) hRaw).trans
    (no_tail_intrinsic_top Q hQ))
  exact inv_injective (neg_injective hh)

/-- Exact affine form of the actual normalized panel. The lower proper
matrix and the border tensor are generated from its literal connected
profile. The passed absolute words identify the original retained matrix
before any coefficient is specialized. -/
theorem ordinary_no_tail_actual_panel_affine {n a : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1) (h₀ : HasPhysicalSquareCutBefore D.diagram a)
    (h₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    ∃ P V : Panel Low, D.Q.submatrix (strideWindow h) (strideWindow h) =
      P.map (noTailLowerEmbedding w) - (noTailPanelMonic (cellProfile U).2)⁻¹ •
        V.map (noTailLowerEmbedding w) := by
  let Q := (cellProfile U).2
  have hQ : Q.xi 0 = (w : ℤ) := by
    change (cellProfile U).2.xi 0 = _
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  let a₀ := livePhysicalLowerLetters w
  let rows := noTailPanelRows Q hQ
  let cols := noTailPanelCols Q hQ
  let B := (noTailProperLower Q hQ)⁻¹
  let e := noTailTopEval w
  let J := (affineHeadRaw w a₀).submatrix rows cols
  let α := liveSchurRoot a₀ rows cols B
  obtain ⟨hRaw, hχ⟩ := ordinary_no_tail_intrinsic_anchor Q hQ hw
  change embeddedNegativeInverse rows cols (J.map e)⁻¹ = noTailIntrinsicInverse Q hQ at hRaw
  change e (X - Polynomial.C α) = noTailPanelMonic Q at hχ
  have He := no_tail_top_eval_injective hw
  have hb : (Shields.toeplitzLower a₀ (w + 1)).submatrix (rows ∘ Sum.inl)
      (cols ∘ Sum.inl) * B = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hQ hw)
  have hr := no_tail_panel_last Q hQ
  have hc := no_tail_panel_first Q hQ
  have hUpper := ordinary_no_tail_actual_panel_inverse D hD ha h h₀ h₁ hU hspan hQ hword
  obtain ⟨hg, hGauge⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac (0 : Low)
  let G := toeplitzGaugeUnit (w + 1) hg
  have he := ordinary_no_tail_affine_border e He a₀ rows cols hr hc B G hb
  dsimp only at hUpper hGauge he
  have hm := no_tail_top_eval_const w
  change e.comp Polynomial.C = noTailLowerEmbedding w at hm
  rw [hm] at he
  rw [hRaw, hχ] at he
  let P₀ := (cellProfile D.diagram).2
  let g := wholeCreationCoefficients P₀ D.top
  have hg₀ : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P₀ D.top)
    (wholeProperCols P₀ D.top) (wholeProperInverse P₀) (whole_proper_cols_ne_zero P₀ D.top)
  have hG₀ : toeplitzGaugeUnit (w + 1) hg₀ =
      Units.map (noTailLowerEmbedding w).mapMatrix.toMonoidHom G := hGauge
  let Parts := noTailBorderParts a₀ rows cols B G
  refine ⟨Parts.1, Parts.2, hUpper.trans ?_⟩
  calc
    _ = normalizedInverse (Units.map (noTailLowerEmbedding w).mapMatrix.toMonoidHom G)
        (noTailIntrinsicInverse Q hQ) :=
      congrArg (fun G : (Panel CohField)ˣ => normalizedInverse G (noTailIntrinsicInverse Q hQ)) hG₀
    _ = _ := he

end PhysicalLabels

end SkewRestorationBash
