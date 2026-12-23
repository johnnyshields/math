/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MateLargeComponent.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CompSchurDvd
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationClock.Grid.FlagsMinor
import SkewRestorationClock.Cell.Pair20
import SkewRestorationClock.Domino.Common
import SkewRestorationClock.Domino.ThinBranchA

/-!
# Every large child of the source corner is a positive component of every mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 235-236): "each such factor of the corner on the source is the function of
`D_i ∘_ω E` for a component `D_i` of `D^-`, once per occurrence ... The same multiset of large
functions occurs on `H` by `lem:paired`."

`mate_posComp_of_child`: for a legal mark `ω`, a connected outer `D` with at least two cells, a
profile `P₁` whose cells are a translate of `ω ∘ D`, a profile `P₂` with the same proper
Jacobi--Trudi determinant, and a component `C` of the interior of `D`, the flags of `P₂` have a
positive component `[A, B]` whose Schur function is associated to the function of `ω ∘ C`, and
`B - A = N_C p + w`.  The source half is corner transport
(`CornerGluing.IsLegal.child_dvd_cofactor`: the child divides the corner, which is the proper minor
of `P₁`); the mate half is the factorization
of the proper minor along the positive components of its flags (`Grid.exists_comp_of_dvd`) with the
irreducibility of the function of a connected diagram.

`mate_largeComponent_of_not_ribbon`: if the interior of `D` is nonempty (`D` is not a ribbon) every
mate has a positive component of span at least `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid

set_option maxHeartbeats 1600000 in
/-- **A child of the source corner is a positive component of every mate with the same proper
determinant.** -/
theorem mate_posComp_of_child {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card) {m n₂ : ℕ}
    {P₁ : Profile (m + 1)} {P₂ : Profile n₂} {v : ℤ × ℤ}
    (hcells : P₁.cells = SkewGluing.translate v (ω.compose D))
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {C : SkewGluing.Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    ∃ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B),
      Associated (compProfile h0).schur (SkewGluing.cellSchur (ω.compose C)) ∧
        ((B - A : ℕ) : ℤ) = (CornerGluing.span C : ℤ) * (toCornerMarked ω).period +
          (toCornerMarked ω).width := by
  classical
  have hω' := (isLegal_toCorner ω).mpr hω
  have hD' : CornerGluing.IsConnectedSkew D := hD
  have hCc : CornerGluing.IsConnectedSkew C :=
    CornerGluing.isConnectedSkew_component hD'.1.interior hC
  have hCs : SkewGluing.IsConnectedSkew (ω.compose C) :=
    SkewGluing.MarkedInner.IsLegal.isConnectedSkew_compose hω hCc
  -- the function of the child
  have e : CornerGluing.cellSchur ((toCornerMarked ω).compose C)
      (hω'.connected_compose hCc).1 = SkewGluing.cellSchur (ω.compose C) := by
    rw [← cellSchur_bridge (D := ω.compose C) hCs]
    exact CornerGluing.cellSchur_congr (toCornerMarked_compose' ω C) _ _
  generalize SkewGluing.cellSchur (ω.compose C) = f at e ⊢
  have hir : Irreducible f := by
    rw [← e]; exact hω'.irreducible_child hD' hC
  -- the child divides the corner, the corner is the proper minor of the source
  have hdvd : f ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior
      ((toCornerMarked ω).compose D)) (hω'.connected_compose hD').1.interior := by
    rw [← e]; exact hω'.child_dvd_cofactor hD' hcard hC
  have hcorner : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior
        ((toCornerMarked ω).compose D)) (hω'.connected_compose hD').1.interior := by
    rw [corner_det_eq_interior P₁]
    have e2 : CornerGluing.diagramInterior P₁.cells =
        CornerGluing.translate v (CornerGluing.diagramInterior ((toCornerMarked ω).compose D)) := by
      rw [hcells]
      change CornerGluing.diagramInterior (CornerGluing.translate v _) = _
      rw [CornerGluing.interior_translate, toCornerMarked_compose']
    rw [CornerGluing.cellSchur_congr e2 _
      (CornerGluing.isSkew_translate v (hω'.connected_compose hD').1.interior)]
    exact CornerGluing.cellSchur_translate _ _ _
  -- divisibility of the proper minor of the mate
  have hd2 : f ∣ bd Windows.toep (profRows P₂) (profCols P₂) := by
    rw [bd_profile_proper, ← hP, hcorner]; exact hdvd
  obtain ⟨A, B, h0, hdv⟩ := exists_comp_of_dvd hir.prime _ (profRows P₂) (profCols P₂) rfl
    (validFlags_profile P₂) hd2
  rw [← compProfile_schur h0] at hdv
  have hass : Associated f (compProfile h0).schur :=
    hir.associated_of_dvd (compSchur_irreducible h0) hdv
  refine ⟨A, B, h0, hass.symm, ?_⟩
  have hsp1 : SkewCornerDescent.Matrix.polynomialSpan (compProfile h0).schur = B - A :=
    compSchur_span h0
  have hne : f ≠ 0 := hir.ne_zero
  have h1 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd (compSchur_irreducible h0).ne_zero
    hass.dvd
  have h2 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hne hass.symm.dvd
  have h3 := CornerGluing.polynomialSpan_cellSchur (hω'.connected_compose hCc)
  have h4 := CornerGluing.MarkedInner.span_compose hCc hω'
  have h5 : (SkewCornerDescent.Matrix.polynomialSpan f : ℤ) =
      (CornerGluing.span C : ℤ) * (toCornerMarked ω).period + (toCornerMarked ω).width := by
    rw [← h4, ← h3, ← e]
  rw [← h5]
  have : SkewCornerDescent.Matrix.polynomialSpan f = B - A := by
    rw [← hsp1]; exact le_antisymm h1 h2
  rw [this]

/-- **The proper determinants of two profiles with equal Schur function agree.** -/
theorem properDet_eq_of_schur {r : ℕ} {P Q : Profile (r + 1)} (hS : P.schur = Q.schur) :
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det := by
  have hsp : SkewGluing.span P.cells = SkewGluing.span Q.cells :=
    span_eq_of_cellSchur_eq P.isConnectedSkew_cells Q.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have h1 := Prof.span_cells (P := P)
  have h2 := Prof.span_cells (P := Q)
  have hP0 := P.xi_pos 0
  have hQ0 := Q.xi_pos 0
  refine Cell.properDet_eq_of_schur_eq hS ?_
  omega

/-- **Every child of the source corner is a positive component of every connected Schur mate of a
chart source** (tex l. 235-236): the mate has a positive component of the Schur function of
`ω ∘ C` and span `N_C p + w`, at least `p`. -/
theorem chart_mate_posComp {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    {P₁ P₂ : Profile (r + 1)} {v : ℤ × ℤ} (hF : P₁.cells = translate v χ.parent)
    (hS : P₁.schur = P₂.schur) {C : Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D)) :
    ∃ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B),
      Associated (compProfile h0).schur (SkewGluing.cellSchur (χ.ω.compose C)) ∧
        B - A = CornerGluing.span C * p + χ.ω.width ∧ p ≤ B - A := by
  obtain ⟨⟨hD, hcD, -, hω⟩, hper⟩ := hχ
  obtain ⟨A, B, h0, hass, hspan⟩ := mate_posComp_of_child hω hD hcD hF (properDet_eq_of_schur hS) hC
  have hper' : ((toCornerMarked χ.ω).period : ℤ) = p := by
    change χ.ω.period = (p : ℤ)
    rw [← hper]; rfl
  have hwid : (toCornerMarked χ.ω).width = χ.ω.width := rfl
  have hspC : 1 ≤ CornerGluing.span C := by
    have hD' : CornerGluing.IsConnectedSkew χ.D := hD
    have hc := CornerGluing.isConnectedSkew_component hD'.1.interior hC
    exact Finset.card_pos.mpr (hc.2.1.image content)
  rw [hper', hwid] at hspan
  have h1 : B - A = CornerGluing.span C * p + χ.ω.width := by exact_mod_cast hspan
  refine ⟨A, B, h0, hass, h1, ?_⟩
  rw [h1]
  nlinarith

/-- **Non-vacuity**: at the chart `(rowFive, thinOuter)` the interior of the outer has a component,
and every Schur mate `PH` of the composite has a positive component of the corresponding span. -/
theorem thinParent_mate_posComp {PH : Profile 3} (hS : thinParentProfile.schur = PH.schur) :
    ∃ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior thinOuter),
      ∃ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B),
        Associated (compProfile h0).schur (SkewGluing.cellSchur (rowFive.compose C)) ∧
          B - A = CornerGluing.span C * 4 + 1 ∧ 4 ≤ B - A := by
  have hne : (CornerGluing.edgeComponents (CornerGluing.diagramInterior thinOuter)).Nonempty := by
    decide +kernel
  obtain ⟨C, hC⟩ := hne
  refine ⟨C, hC, ?_⟩
  have hχ : IsProperLegalOfPitch (Chart.mk thinOuter rowFive) 4 :=
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
  have hF : thinParentProfile.cells = translate (0, 12) (Chart.mk thinOuter rowFive).parent :=
    Windows.eq_translate_symm thinParent_eq
  exact chart_mate_posComp hχ hF hS hC

end SkewRestorationClock.Domino
