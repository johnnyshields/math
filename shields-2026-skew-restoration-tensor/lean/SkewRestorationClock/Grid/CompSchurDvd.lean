/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CompSchurDvd.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Windows.BordersCuts
import SkewRestorationClock.Windows.BordersWinSchur
import SkewRestorationClock.Windows.BordersTop
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.AssemblyConcrete
import CornerGluing.TransportFactors

/-!
# The Schur function of a positive component divides the proper minor

Formalizes the factorization behind `shields-2026-skew-restoration-clock.tex`, «Calibration on the
pitch grid» (large components): the proper Jacobi--Trudi minor of a profile is the product of the
minors of the pieces cut at balanced positions.  For a positive component `[A, B]` of the flags of
`P` the weak height vanishes at `A` and `B + 1`, so the two cuts are balanced and the minor splits
into the three parts below `A`, on `[A, B]` and from `B + 1` on (`Windows.bd_cut3`); the middle part
is `(compProfile h).schur`.

* `compProfile_schur_dvd`: `(compProfile h).schur ∣ bd toep (profRows P) (profCols P)`, the proper
  minor of `P`.
* `compProfile_schur_dvd_properMinor`: the same for `det (jtMatrix …)`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

variable {n : ℕ} (P : Profile n)

/-- The balance of the rows and columns of a profile before a position of vanishing weak height. -/
theorem bal_of_hAt {t : ℕ} (ht : hAt (profRows P, profCols P) t = 0) :
    Bal (profRows P) (profCols P) t := by
  rw [hAt_eq_card] at ht
  dsimp only at ht
  unfold Bal below
  omega

/-- **The Schur function of a positive component divides the proper minor of the profile.** -/
theorem compProfile_schur_dvd {A B : ℕ} (h : IsPosComp (profRows P, profCols P) A B) :
    (compProfile h).schur ∣ bd toep (profRows P) (profCols P) := by
  have h3 := bd_cut3 toep (fun ρ c hlt => toep_lower ρ c hlt) (profRows P) (profCols P)
    (t₁ := A) (t₂ := B + 1) (by have := h.1; omega)
    ((profRows_card P).trans (profCols_card P).symm) (bal_of_hAt P h.2.1)
    (bal_of_hAt P h.2.2.2)
  rw [h3, compProfile_schur h]
  exact ⟨bd toep (below (profRows P) A) (below (profCols P) A) *
    bd toep (above (profRows P) (B + 1)) (above (profCols P) (B + 1)), by ring⟩

/-- The same for the proper Jacobi--Trudi determinant. -/
theorem compProfile_schur_dvd_properMinor {A B : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) :
    (compProfile h).schur ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  rw [← bd_profile_proper P]
  exact compProfile_schur_dvd P h

theorem toCornerMarked_compose' (ω : SkewGluing.MarkedInner) (D : SkewGluing.Diagram) :
    (toCornerMarked ω).compose D = ω.compose D := by
  rcases ω with ⟨E, W, v, k⟩
  cases k <;> rfl

/-- **A large positive component of the mate is a child of the source corner.**  If the proper
minor of `P` is the corner `cellSchur (diagramInterior (ω.compose D))` of a connected diagram `D`
(the chart identification, a hypothesis; for a profile `P₁` whose cells are `ω.compose D` it is
`Operators.corner_det_eq_interior` together with the equality of the proper minors), then the Schur
function of every positive component of span at least the period is associated to the function of
`ω ∘ C` for an actual child `C` of the interior of `D` (`IsLegal.highSpan_factor_is_child`). -/
theorem largeComponent_is_child {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcorner : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        ((isLegal_toCorner ω).mpr hω |>.connected_compose (isConnectedSkew_iff.mpr hD)).1.interior)
    {A B : ℕ} (h : IsPosComp (profRows P, profCols P) A B) (hspan : (toCornerMarked ω).period ≤ ((B - A : ℕ) : ℤ)) :
    ∃ C : {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)},
      Associated (compProfile h).schur (SkewGluing.cellSchur (ω.compose C.1)) ∧
        ((B - A : ℕ) : ℤ) = (CornerGluing.span C.1 : ℤ) * (toCornerMarked ω).period +
          (toCornerMarked ω).width := by
  have hω' := (isLegal_toCorner ω).mpr hω
  have hD' : CornerGluing.IsConnectedSkew D := hD
  set Q := compProfile h with hQ
  have hQc : CornerGluing.IsConnectedSkew (toCornerProfile Q).cells :=
    isConnectedSkew_iff.mpr Q.isConnectedSkew_cells
  have hsch : Q.schur = CornerGluing.cellSchur (toCornerProfile Q).cells hQc.1 :=
    (CornerGluing.cellSchur_cells (toCornerProfile Q)).symm
  have hir : Irreducible Q.schur := by
    rw [hsch]; exact CornerGluing.irreducible_cellSchur hQc
  have hps : (SkewCornerDescent.Matrix.polynomialSpan Q.schur : ℤ) = ((B - A : ℕ) : ℤ) := by
    rw [hsch, CornerGluing.polynomialSpan_cellSchur hQc]
    have h1 : CornerGluing.span (toCornerProfile Q).cells = (Q.xi 0).toNat := Prof.span_cells (P := Q)
    have h2 := span_compProfile h
    unfold Prof.span at h2
    rw [h1, ← hQ] at *
    exact_mod_cast h2
  have hd : Q.schur ∣ CornerGluing.cellSchur
      (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
      (hω'.connected_compose hD').1.interior := by
    rw [← hcorner]
    exact compProfile_schur_dvd_properMinor P h
  obtain ⟨C, hC⟩ := hω'.highSpan_factor_is_child hD' hcard hir
    (by rw [hps]; exact hspan) hd
  have hCc : CornerGluing.IsConnectedSkew C.1 :=
    CornerGluing.isConnectedSkew_component hD'.1.interior C.2
  refine ⟨C, ?_, ?_⟩
  swap
  · -- the phase: associated functions have the same span
    have hne : Q.schur ≠ 0 := hir.ne_zero
    have hne' : CornerGluing.cellSchur ((toCornerMarked ω).compose C.1)
        (hω'.connected_compose hCc).1 ≠ 0 := (hC.ne_zero_iff.mp hne)
    have h1 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hne' hC.dvd
    have h2 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hne hC.symm.dvd
    have h3 := CornerGluing.polynomialSpan_cellSchur (hω'.connected_compose hCc)
    have h4 := CornerGluing.MarkedInner.span_compose hCc hω'
    have : (SkewCornerDescent.Matrix.polynomialSpan Q.schur : ℤ) =
        (CornerGluing.span C.1 : ℤ) * (toCornerMarked ω).period + (toCornerMarked ω).width := by
      rw [← h4, ← h3]
      exact_mod_cast le_antisymm h1 h2
    rw [← this, hps]
  have e : CornerGluing.cellSchur ((toCornerMarked ω).compose C.1)
      (hω'.connected_compose hCc).1 = SkewGluing.cellSchur (ω.compose C.1) := by
    rw [← cellSchur_bridge (D := ω.compose C.1)
      (SkewGluing.MarkedInner.IsLegal.isConnectedSkew_compose hω hCc)]
    exact CornerGluing.cellSchur_congr (toCornerMarked_compose' ω C.1) _ _
  rw [← e]
  exact hC

/-- **The large positive components of the mate of a `Setting` are children of the source corner.**
If the source profile `P₁` has the cells of `ω ∘ D` (the chart identification, a hypothesis), the
proper minors of `P₁` and `P₂` agree (`Setting.hP`) and the proper minor of `P₁` is the corner
(`Operators.corner_det_eq_interior`). -/
theorem largeComponent_is_child_of_setting {n₁ n₂ p w s : ℕ} {f : Lambda} {m : ℕ}
    {P₁ : Profile (m + 1)} {P₂ : Profile n₂} (S : Windows.Setting p w s f P₁ P₂)
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card) (hcells : P₁.cells = ω.compose D)
    {A B : ℕ} (h : IsPosComp (profRows P₂, profCols P₂) A B)
    (hspan : (toCornerMarked ω).period ≤ ((B - A : ℕ) : ℤ)) :
    ∃ C : {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)},
      Associated (compProfile h).schur (SkewGluing.cellSchur (ω.compose C.1)) ∧
        ((B - A : ℕ) : ℤ) = (CornerGluing.span C.1 : ℤ) * (toCornerMarked ω).period +
          (toCornerMarked ω).width := by
  refine largeComponent_is_child P₂ hω hD hcard ?_ h hspan
  rw [← S.hP, corner_det_eq_interior P₁]
  refine CornerGluing.cellSchur_congr ?_ _ _
  rw [hcells, toCornerMarked_compose']

end SkewRestorationClock.Grid
