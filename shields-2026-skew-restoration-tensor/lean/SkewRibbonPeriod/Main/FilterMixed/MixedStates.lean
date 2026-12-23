-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStates.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStates.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStates.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedCol

/-!
# The mixed-state windows

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `tab:cap-signs` and the mixed-state paragraph after it) and section "Endpoint
poles and outward boundary defects" (`sec:poles`, `thm:end-filter`).

When the competing chart is mixed, the filter holds in state `10` on the row windows of `CapFilter`
(`RowWindows`) or in state `01` on the column windows (`ColWindows`).  `RowStateData` is the data of
state `10`: an actual cap template of the mixed kind, with the response equation of its frame and
of its complement dual.  `ColStateData` is the data of state `01`, a frame that is the complement
dual of a mixed one and so is not a template of any of the three kinds: its two upper frames
`T.rowTop σ` and `T.reflectT.colTop (c - τ)`, each with the response equation of the pair and of
its dual.  `colFrame_of_lists` produces the frame pair from the cap lists of the source.

`MixedStateWindows` states the two window filters from that data, and `mixedStateWindows` proves it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response CapTemplate

/-- The frame pair of a state-`01` frame, from the cap lists of the source. -/
theorem colFrame_of_lists {S : Diagram} {r : ℕ} {p : ℤ} (hr0 : 0 < r) {T : CapTemplate}
    (hc : T.c = r) {σ τ : ℤ}
    (e1 : T.refRows = refRowsOf S p r) (e2 : T.refCols = refColsOf S p r)
    (e3 : T.lowRefRows = lowRowsOf S p r) (e4 : T.lowRefCols = lowColsOf S p r)
    (h1 : Ucap S r = insert σ (refRowsOf S p r)) (h2 : Cplus S r = refColsOf S p r)
    (h3 : Iminus S r = (lowRowsOf S p r).erase τ) (h4 : Vcap S r = lowColsOf S p r)
    (hσrow : σ ∉ refRowsOf S p r) (hσ0 : 0 ≤ σ) (hσc : σ ≤ r)
    (hτrow : τ ∈ lowRowsOf S p r) (hτ0 : 0 ≤ τ)
    (hU : ∀ u : ℤ, 0 ≤ u → u < r →
      1 ≤ (((Ucap S r).filter fun i => u < i).card : ℤ) - ((Cplus S r).filter fun j => u < j).card)
    (hL : ∀ u : ℤ, 0 ≤ u → u < r →
      1 ≤ (((Vcap S r).filter fun j => j ≤ u).card : ℤ) -
        ((Iminus S r).filter fun i => i ≤ u).card) :
    Frame2 (T.rowTop σ) (T.reflectT.colTop (T.c - τ)) := by
  have hc0 : 0 < T.c := by rw [hc]; exact_mod_cast hr0
  have hcr : (T.c : ℤ) = r := hc
  refine Frame2.ofRowColumn T hc0 (by rw [e1]; exact hσrow) hσ0 (by rw [hcr]; exact hσc)
    (by rw [e3]; exact hτrow) hτ0 ?_ ?_
  · intro u h0 h1'
    unfold upperHeight
    rw [rowTop_capRows, rowTop_capCols, e1, e2, ← h1, ← h2]
    exact hU u h0 (by rw [← hcr]; exact h1')
  · intro u h0 h1'
    have hr : (T.reflectT.colTop (T.c - τ)).capRows = (Vcap S r).map (ProjSetup.refl T.c) := by
      ext x
      rw [colTop_capRows, mem_reflectT_refRows, ProjSetup.mem_map_refl, e4, h4]
    have hcl : (T.reflectT.colTop (T.c - τ)).capCols = (Iminus S r).map (ProjSetup.refl T.c) := by
      ext x
      rw [colTop_capCols, Finset.mem_erase, mem_reflectT_refCols, ProjSetup.mem_map_refl, h3,
        Finset.mem_erase, e3]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨fun hh => h (by change x = T.c - τ; omega), h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨fun hh => h (by change x = T.c - τ at hh; omega), h'⟩
    unfold upperHeight
    rw [hr, hcl, card_gt_map_refl, card_gt_map_refl]
    have := hL (T.c - u - 1) (by change u < T.c at h1'; omega) (by change 0 ≤ u at h0; omega)
    exact this

/-- The data of state `10`: an actual cap template of the mixed kind, the identification of its
lists with the cap and `p`-reference lists of `S`, and the response equation of its frame and of its
complement dual. -/
structure RowStateData (S : Diagram) (g r L A B : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
  hr0 : 0 < r
  hA : T.Active
  hc : T.c = r
  h1 : T.capRows = Ucap S r
  h2 : T.capCols = Cplus S r
  h3 : T.lowCapRows = Iminus S r
  h4 : T.lowCapCols = Vcap S r
  hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u
  hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u
  hcap : T.c ∈ T.capRows
  hcols : ∀ y ∈ T.capCols, y < T.c
  e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r
  e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r
  e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r
  e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r
  hσ : T.σ = σ
  hτ : T.τ = τ
  hσc : σ ≤ r
  hτ0 : 0 ≤ τ
  hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r
  hresp : FrameResp (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0))
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
  dresp : FrameResp (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)).dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- The data of state `01`: the cap lists of a row frame above and a column frame below, over the
`p`-reference lists, the frame pair they determine, and the response equation of the pair and of its
complement dual. -/
structure ColStateData (S : Diagram) (g r L A B : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
  hr0 : 0 < r
  hc : T.c = r
  e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r
  e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r
  e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r
  e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r
  h1 : Ucap S r = insert σ (refRowsOf S ((A * g : ℕ) : ℤ) r)
  h2 : Cplus S r = refColsOf S ((A * g : ℕ) : ℤ) r
  h3 : Iminus S r = (lowRowsOf S ((A * g : ℕ) : ℤ) r).erase τ
  h4 : Vcap S r = lowColsOf S ((A * g : ℕ) : ℤ) r
  hσrow : σ ∉ refRowsOf S ((A * g : ℕ) : ℤ) r
  hσ0 : 0 ≤ σ
  hσc : σ ≤ r
  hτrow : τ ∈ lowRowsOf S ((A * g : ℕ) : ℤ) r
  hτ0 : 0 ≤ τ
  hU : ∀ u : ℤ, 0 ≤ u → u < r →
    1 ≤ (((Ucap S r).filter fun i => u < i).card : ℤ) - ((Cplus S r).filter fun j => u < j).card
  hL : ∀ u : ℤ, 0 ≤ u → u < r →
    1 ≤ (((Vcap S r).filter fun j => j ≤ u).card : ℤ) - ((Iminus S r).filter fun i => i ≤ u).card
  hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r
  hresp : FrameResp (colFrame_of_lists hr0 hc e1 e2 e3 e4 h1 h2 h3 h4 hσrow hσ0 hσc hτrow hτ0 hU hL)
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
  dresp : FrameResp
      (colFrame_of_lists hr0 hc e1 e2 e3 e4 h1 h2 h3 h4 hσrow hσ0 hσc hτrow hτ0 hU hL).dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- **The mixed-state windows.**  In state `10` the row windows hold, in state `01` the column
windows, on a connected skew source with the periodic heights at the smaller period. -/
def MixedStateWindows : Prop :=
  ∀ {S : Diagram}, IsConnectedSkew S → ∀ {g r L A B : ℕ}, HasPHeights S g r →
    span S = L * g + r → 0 < r → r < g → B < A → 2 * A ≤ L → 1 ≤ B → ∀ {σ τ : ℤ},
    (∃ T, RowStateData S g r L A B σ τ T) ∨ (∃ T, ColStateData S g r L A B σ τ T) →
    RowWindows S (B * g) r σ τ ∨ ColWindows S (B * g) r σ τ

/-- **The mixed-state windows.** -/
theorem mixedStateWindows : MixedStateWindows := by
  intro S hS g r L A B hP hspan hr0 hrg hBA hAL hB σ τ h
  rcases h with ⟨T, d⟩ | ⟨T, d⟩
  · exact Or.inl (rowWindows_of_template hS hP hspan hr0 hrg hBA hAL hB d.hA d.hc d.h1 d.h2 d.h3
      d.h4 d.hU d.hL d.hcap d.hcols d.e1 d.e2 d.e3 d.e4 d.hσ d.hτ d.hσc d.hτ0 d.hτs d.hresp
      d.dresp)
  · exact Or.inr (colWindows_of_frame hS hP hspan hr0 hrg hBA hAL hB d.hc d.e1 d.e2 d.e3 d.e4
      (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0 d.hσc
        d.hτrow d.hτ0 d.hU d.hL) d.h2 d.h4 d.hσs d.hresp d.dresp)

end SkewRibbonPeriod
