/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/ActualWeakCap.lean (private `complete_into_coh_field_letter`)
import SkewRestorationBash.Exit.StraightHeadChildWindow
import SkewRestorationBash.CentralPlacedGeometry

/-!
# A placed child window is the physical image of its Schur function

The window `[c, c + S + 1)` of a placed positive component with beta diagram `E` has the
determinant `completeIntoCohField E.schur`.  It therefore depends only on the Schur function of the
child, not on the diagram in which the child sits.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram betaBoard complete)
open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters letterOf letterOf_map physInclude
  physSpec physSpec_letterOf)

theorem complete_into_coh_field_letter' (k : ℤ) :
    completeIntoCohField (complete k) = letterOf physicalLetters k := by
  let e : CohRing →+* CohField := algebraMap CohRing CohField
  have hletters : (fun j : ℕ => e (physSpec (MvPolynomial.X j))) = physicalLetters := by
    funext j
    by_cases hj : j = 0 <;> simp [e, physSpec, physicalLetters, cohLetters, hj]
  change e (physInclude (complete k)) = _
  rw [← physSpec_letterOf, ← letterOf_map physSpec (map_zero physSpec),
    ← letterOf_map e (map_zero e), hletters]

section Beta

variable {m N : ℕ} (E : BetaDiagram (m + 1))

theorem beta_col_nonneg (en : SkewCoframeRigidity.IsNorm E) (i : Fin (m + 1)) : 0 ≤ E.col i := by
  have hl : E.col (Fin.last m) = 0 := en
  have := E.col_strictAnti.antitone (Fin.le_last i)
  omega

/-- The row flags of a beta diagram as positions in `Fin N`. -/
def betaRowEmb (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) : Fin (m + 1) → Fin N :=
  fun i => ⟨(E.row i).toNat, by
    have := beta_col_nonneg E en i
    have := E.row_nonempty i
    have := hN i
    omega⟩

def betaColEmb (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) : Fin (m + 1) → Fin N :=
  fun i => ⟨(E.col i).toNat, by
    have := beta_col_nonneg E en i
    have := E.row_nonempty i
    have := hN i
    omega⟩

theorem betaRowEmb_val (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) (i) :
    ((betaRowEmb E en hN i).val : ℤ) = E.row i := by
  have := beta_col_nonneg E en i
  have := E.row_nonempty i
  simp only [betaRowEmb]
  omega

theorem betaColEmb_val (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) (i) :
    ((betaColEmb E en hN i).val : ℤ) = E.col i := by
  have := beta_col_nonneg E en i
  simp only [betaColEmb]
  omega

theorem betaRowEmb_anti (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) :
    StrictAnti (betaRowEmb E en hN) := by
  intro i j hij
  have h := E.row_strictAnti hij
  have h1 := betaRowEmb_val E en hN i
  have h2 := betaRowEmb_val E en hN j
  change (betaRowEmb E en hN j).val < (betaRowEmb E en hN i).val
  omega

theorem betaColEmb_anti (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) :
    StrictAnti (betaColEmb E en hN) := by
  intro i j hij
  have h := E.col_strictAnti hij
  have h1 := betaColEmb_val E en hN i
  have h2 := betaColEmb_val E en hN j
  change (betaColEmb E en hN j).val < (betaColEmb E en hN i).val
  omega

/-- The physical square on the beta flags is the image of the Jacobi–Trudi board. -/
theorem physical_beta_square (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) :
    (physicalRawMatrix N).submatrix (betaRowEmb E en hN) (betaColEmb E en hN) =
      E.matrix.map completeIntoCohField := by
  ext i j
  rw [Matrix.submatrix_apply, physical_raw_matrix_apply, betaRowEmb_val E en hN,
    betaColEmb_val E en hN]
  exact (complete_into_coh_field_letter' (E.row i - E.col j)).symm

/-- The sorted flag-set determinant on the flags of a beta diagram is the image of its Schur
function. -/
theorem setDetK_beta (en : SkewCoframeRigidity.IsNorm E) (hN : ∀ i, E.row i < N) :
    ∃ (hR : (Finset.univ.image (betaRowEmb E en hN)).card = m + 1)
      (hC : (Finset.univ.image (betaColEmb E en hN)).card = m + 1),
      setDetK (Finset.univ.image (betaRowEmb E en hN)) (Finset.univ.image (betaColEmb E en hN))
        (m + 1) hR hC = completeIntoCohField E.schur := by
  have hrinj := (betaRowEmb_anti E en hN).injective
  have hcinj := (betaColEmb_anti E en hN).injective
  have hR : (Finset.univ.image (betaRowEmb E en hN)).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hrinj]; simp
  have hC : (Finset.univ.image (betaColEmb E en hN)).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hcinj]; simp
  refine ⟨hR, hC, ?_⟩
  have eR : (fun a : Fin (m + 1) => betaRowEmb E en hN (Fin.rev a)) =
      (Finset.univ.image (betaRowEmb E en hN)).orderEmbOfFin hR := by
    apply Finset.orderEmbOfFin_unique hR
    · intro x; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro a b hab
      exact betaRowEmb_anti E en hN (Fin.rev_lt_rev.mpr hab)
  have eC : (fun a : Fin (m + 1) => betaColEmb E en hN (Fin.rev a)) =
      (Finset.univ.image (betaColEmb E en hN)).orderEmbOfFin hC := by
    apply Finset.orderEmbOfFin_unique hC
    · intro x; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro a b hab
      exact betaColEmb_anti E en hN (Fin.rev_lt_rev.mpr hab)
  unfold setDetK
  rw [← eR, ← eC]
  have h1 : (physicalRawMatrix N).submatrix (fun a => betaRowEmb E en hN (Fin.rev a))
      (fun a => betaColEmb E en hN (Fin.rev a)) =
      ((physicalRawMatrix N).submatrix (betaRowEmb E en hN) (betaColEmb E en hN)).submatrix
        Fin.revPerm Fin.revPerm := rfl
  rw [h1, Matrix.det_submatrix_equiv_self, physical_beta_square E en hN]
  unfold BetaDiagram.schur
  exact (RingHom.map_det completeIntoCohField E.matrix).symm

end Beta

open scoped Classical in
/-- The window of a placed child is the physical image of the Schur function of an interior
component of the diagram. -/
theorem placed_window_det_eq_schur {H : Diagram} (hH : IsConnectedSkew H) {n c S : ℕ}
    (hspan : span H = n + 1) (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), span Y = S ∧
      (properWindowRows (cellProfile H).2 hT c (c + (S + 1))).card = (cellProfile Y).1 + 1 ∧
      properWindowDet (cellProfile H).2 hT c (c + (S + 1)) = completeIntoCohField (cellSchur Y) := by
  have hend := placed_end_lt hH hspan hP
  have hbal := fun i => placed_window_balanced (hT := hT) hP i
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  obtain ⟨Y, hY, hprof, hspY, hYs, -⟩ := central_actual_component_of_full_placement hH E he en rfl
    h1 (by
      have h2' : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos (chartBeta H))
        (SkewCoframeRigidity.Coframe.colPos (chartBeta H))
        (c + (SkewCoframeRigidity.Coframe.span E + 1)) := by
        rw [← Nat.add_assoc]; exact h2
      exact h2') e hr hc
  refine ⟨Y, hY, hspY, ?_⟩
  suffices hh : (properWindowRows (cellProfile H).2 hT c (c + (SkewCoframeRigidity.Coframe.span E + 1))).card = (cellProfile Y).1 + 1 ∧ properWindowDet (cellProfile H).2 hT c (c + (SkewCoframeRigidity.Coframe.span E + 1)) = completeIntoCohField (cellSchur Y) from hh
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hN : ∀ i, E.row i < ((SkewCoframeRigidity.Coframe.span E + 1 : ℕ) : ℤ) := by
    intro i
    have := E.row_strictAnti.antitone (Fin.zero_le i)
    push_cast
    omega

  have hfl := cells_placed_flags E h1 h2 e hr hc
  obtain ⟨k, hRk, hCk, hcard, hdet⟩ := properWindowDet_eq_setDetK_shift (D := H) (hT := hT)
    (a := c) (m := SkewCoframeRigidity.Coframe.span E + 1) (by omega)
    (Finset.univ.image (betaRowEmb E en hN)) (Finset.univ.image (betaColEmb E en hN))
    (fun i => by
      have hi := (hfl i.val (by have := i.isLt; omega)).1
      rw [hi]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        have := betaRowEmb_val E en hN j
        rw [hj] at this
        exact this.symm
      · rintro ⟨j, hj⟩
        refine ⟨j, Fin.ext ?_⟩
        have := betaRowEmb_val E en hN j
        omega)
    (fun i => by
      have hi := (hfl i.val (by have := i.isLt; omega)).2
      rw [hi]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        have := betaColEmb_val E en hN j
        rw [hj] at this
        exact this.symm
      · rintro ⟨j, hj⟩
        refine ⟨j, Fin.ext ?_⟩
        have := betaColEmb_val E en hN j
        omega) hbal
  obtain ⟨hR', hC', hset⟩ := setDetK_beta E en hN
  have hrk : (cellProfile Y).1 = m := congrArg Sigma.fst hprof
  have hRcard : (Finset.univ.image (betaRowEmb E en hN)).card = m + 1 := hR'
  refine ⟨?_, ?_⟩
  · rw [hcard, hrk, ← hRcard]
    exact hRk.symm.trans (by rw [hRk])
  · rw [hdet, setDetK_congr _ _ hRk hCk hR' hC', hset, hYs]

/-- Every placed child window of a diagram with the source's Schur function is the physical image
of `cellSchur η.E`: the constant `f`, the same for the source and every mate. -/
theorem placed_child_window_const {η : MarkedInner} (hη : η.IsLegal) {C H : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) {n c : ℕ}
    (hspan : span H = n + 1) (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hP : PlacedPositiveComponent (chartBeta H) c (c + (η.period.toNat + η.width))) :
    properWindowDet (cellProfile H).2 hT c (c + (η.period.toNat + η.width + 1)) =
      completeIntoCohField (cellSchur η.E) := by
  obtain ⟨Y, hY, hspY, -, hdet⟩ := placed_window_det_eq_schur hH hspan hT hP
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYs : cellSchur Y = cellSchur η.E :=
    (pure_cell_high_whole_iff hη hC hC₂ hd hH hwhole hY).mp (by omega)
  rw [hYs] at hdet
  exact hdet

/-- Every placed child window of a diagram with the source's Schur function has the same number of
rows: that of the native inner, plus one. -/
theorem placed_child_window_rank_const {η : MarkedInner} (hη : η.IsLegal) {C H : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) {n c : ℕ}
    (hspan : span H = n + 1) (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hP : PlacedPositiveComponent (chartBeta H) c (c + (η.period.toNat + η.width))) :
    (properWindowRows (cellProfile H).2 hT c (c + (η.period.toNat + η.width + 1))).card =
      (cellProfile η.E).1 + 1 := by
  obtain ⟨Y, hY, hspY, hrk, -⟩ := placed_window_det_eq_schur hH hspan hT hP
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYs : cellSchur Y = cellSchur η.E :=
    (pure_cell_high_whole_iff hη hC hC₂ hd hH hwhole hY).mp (by omega)
  have hyc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have h1 := (properCap_detA_eq_of_cellSchur_eq hyc hη.1.1 hYs).1
  rw [hrk, h1]

end SkewRestorationBash
