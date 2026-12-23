-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NoncellEndWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NoncellEndWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NoncellEndWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.EndWindows
import SkewRibbonPeriod.Aligned.Lift.RowProbeWindows

/-!
# The end windows of a noncell parent

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`), the
identification of the first and last `q` windows of the whole parent `F` with those of every
occurrence of a high component prime `s_{Z ∘_η U}`, for a noncell component `Z` of the interior of
`C`, `F` connected with the function of `C ∘_η U`.

`noncell_end_windows_of_comparison` assembles `ChainCtx` from `chain_links_flat_all`, the singleton
cuts of the parent and the span of the composite, and applies `noncell_end_windows`.  The
independence of the row probes' two-cap products is `rowProbeCapIndep`, and a noncell component
has span at least two, so its occurrences are native by `occurrenceData_of_two_le`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

/-- **The end windows of the parent are those of every occurrence.**  For a legal fine mark `η` of
period at least two, a connected `C` with at least two cells, a connected `F` with
`s_F = s_{C ∘_η U}`, and a noncell component `Z` of the interior of `C`, the ordered occurrences
of `s_{Z ∘_η U}` in the proper matrix of `F` all carry the window caps of `F`. -/
theorem noncell_end_windows_of_comparison {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C F Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hF : IsConnectedSkew F) (hFC : cellSchur F = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) {J : ℕ} (hJ : span C + 1 ≤ J)
    (hZn : 2 ≤ Z.card) :
    ∃ L : List (ℕ × ℕ), L ≠ [] ∧ BlockList (cellProfile F).2 L ∧
      ∃ (r s : ℕ) (cFp : WeakCap r) (cFm : WeakCap s),
        srcR cFp.X cFp.Y = upW (cellProfile F).2 η.period.toNat ∧
        srcR cFm.X cFm.Y = lowW (cellProfile F).2 η.period.toNat ∧
        ∀ x ∈ L,
          (∃ (r' s' : ℕ) (cVp : WeakCap r') (cVm : WeakCap s'),
            srcR cVp.X cVp.Y = occUp (cellProfile F).2 x η.period.toNat ∧
              srcR cVm.X cVm.Y = occLow (cellProfile F).2 x η.period.toNat) ∧
          ∀ (r' s' : ℕ) (cVp : WeakCap r') (cVm : WeakCap s'),
            srcR cVp.X cVp.Y = occUp (cellProfile F).2 x η.period.toNat →
            srcR cVm.X cVm.Y = occLow (cellProfile F).2 x η.period.toNat →
            (∃ h : r = r', ∀ i : Fin r,
                cVp.X (Fin.cast h i) = cFp.X i ∧ cVp.Y (Fin.cast h i) = cFp.Y i) ∧
              ∃ h : s = s', ∀ i : Fin s,
                cVm.X (Fin.cast h i) = cFm.X i ∧ cVm.Y (Fin.cast h i) = cFm.Y i := by
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hZsp := span_component_lt hC hC2 hZ
  have hZ1 : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  have hC3 : 2 ≤ span C := by omega
  obtain ⟨L, hL, hdisj, hord, hne, hQL, hcomp, hflat⟩ :=
    chain_links_flat_all hη hC hC2 hF hFC hZ hJ
  have hZ2 : 2 ≤ span Z := by
    by_contra h
    obtain ⟨c, hc⟩ := SkewGluing.MarkedInner.eq_singleton_of_span_one hZc (by omega)
    rw [hc] at hZn
    simp at hZn
  have hocc' : OccurrenceData η Z := occurrenceData_of_two_le hη hq hZc hZ2
  obtain ⟨c1, c2⟩ := whole_parent_cuts' hη hq hC hC3 hF hFC
  have hGc := hη.isConnectedSkew_compose hC
  have hspF : span F = span (η.compose C) := span_eq_of_cellSchur_eq hF hGc hFC
  have htop : (cellProfile F).2.xi 0 = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
    have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg (by omega)
    rw [← span_eq_xi_zero hF, hspF, MarkedInner.span_compose hC hη]
    push_cast; rw [hd]
  have ctx : ChainCtx η Z (cellProfile F).2 J (span C) L :=
    { legal := hη, period2 := hq, conn := hZc, occ := hocc', cut1 := c1, cut2 := c2, top := htop
      topJ := by omega, topK := by omega, blocks := hL, disj := hdisj, ord := hord
      div := hQL, comp := hcomp, flat := hflat }
  exact ⟨L, hne, hL, noncell_end_windows ctx (rowProbeCapIndep hη hq) hne⟩

end SkewRibbonPeriod
