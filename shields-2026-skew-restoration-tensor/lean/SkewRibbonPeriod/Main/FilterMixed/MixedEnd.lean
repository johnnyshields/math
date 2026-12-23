-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEnd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEnd.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.FrameFilter

/-!
# The end filters of a frame pair and of its complement dual

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`, and the mixed-state paragraph after `tab:cap-signs`) and
section "Type and clock compatibility" (`prop:clocks`: the antitransposed frame).

`mixed_filters` runs the end filter on a frame pair `(Tu, Tv)` and on its complement dual, each with
its own complementary-response equation (`FrameResp`), and returns the four unit filters.  On the
return pairs of a template and its reflection, the filter of the dual gives the inclusion that the
filter of the frame cannot: every upper cap row above `σ` is an upper return row
(`dual_claim_of_filter`), while the filter of the frame gives the lower return rows above `τ`
(`lowerClaim`).

`Frame2.ofTemplate` is the frame pair `(T, T.reflectT)` of an actual cap template, and
`rowWindows_of_template` the state-`10` window filter `RowWindows` of `CapFilter` on a source `S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response CapTemplate

/-- The four unit filters of a frame pair and of its complement dual, from the two response
equations, on return pairs `(Ru, Cu)` of `Tu` and `(Rv, Cv)` of `Tv` inside `[0, c]`. -/
theorem mixed_filters {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) {Ru Cu Rv Cv : Finset ℤ}
    (hRu : ∀ x ∈ Ru, 0 ≤ x ∧ x ≤ Tu.c) (hCu : ∀ x ∈ Cu, 0 ≤ x ∧ x ≤ Tu.c)
    (hRv : ∀ x ∈ Rv, 0 ≤ x ∧ x ≤ Tv.c) (hCv : ∀ x ∈ Cv, 0 ≤ x ∧ x ≤ Tv.c)
    (s1 : Ru \ Cu = Tu.I₀) (s2 : Cu \ Ru = Tu.C₀) (s3 : Rv \ Cv = Tv.I₀) (s4 : Cv \ Rv = Tv.C₀)
    (resp : FrameResp F (Ru ∩ Cu) (Rv ∩ Cv))
    (dresp : FrameResp F.dual (dualUnits Tu.c Ru Cu) (dualUnits Tv.c Rv Cv)) :
    UnitFilter Tu (Ru ∩ Cu) ∧ UnitFilter Tv (Rv ∩ Cv) ∧
      UnitFilter Tu.dualUpper (dualUnits Tu.c Ru Cu) ∧
      UnitFilter Tv.dualUpper (dualUnits Tv.c Rv Cv) := by
  obtain ⟨hIu, hCu'⟩ := inter_disjoint_strict (X := Ru) (Y := Cu) ⟨s1, s2⟩
  obtain ⟨hIv, hCv'⟩ := inter_disjoint_strict (X := Rv) (Y := Cv) ⟨s3, s4⟩
  obtain ⟨dIu, dCu⟩ := dualUnits_disjoint (T := Tu) s1 s2
  obtain ⟨dIv, dCv⟩ := dualUnits_disjoint (T := Tv) s3 s4
  obtain ⟨a, b⟩ := F.filter hIu hCu' hIv hCv'
    (fun z hz => (hRu z (Finset.mem_inter.mp hz).1).2)
    (fun z hz => (hRv z (Finset.mem_inter.mp hz).1).2) resp
  obtain ⟨c', d⟩ := F.dual.filter dIu dCu dIv dCv
    (fun z hz => (mem_dualUnits.mp hz).1.2) (fun z hz => (mem_dualUnits.mp hz).1.2) dresp
  exact ⟨a, b, c', d⟩

/-- The frame pair `(T, T.reflectT)` of an actual cap template: the upper cap and the reflection of
the lower cap. -/
theorem Frame2.ofTemplate (T : CapTemplate) (hA : T.Active) (hc0 : 0 < T.c)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ ≤ T.c) (hτ0 : 0 ≤ T.τ) :
    Frame2 T T.reflectT := by
  have hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
    rw [T.reflectT_upperHeight]
    exact hL _ (by change u < T.c at h2; omega) (by change 0 ≤ u at h1; omega)
  obtain ⟨hcap', hcols'⟩ := T.reflectT.top_of_heights (T.reflectT_activeUp hA) hc0 hU'
  exact ⟨hA.up, T.reflectT_activeUp hA, hU, hU', hcap, hcols, hcap', hcols', hσc,
    by change T.c - T.τ ≤ T.c; omega⟩

/-- The filter on the units of the reflected frame, read on the lower return rows. -/
theorem lowerFilter_of_reflect (T : CapTemplate) {Z : Finset ℤ}
    (hf : UnitFilter T.reflectT (Z.map (ProjSetup.refl T.c))) :
    ∃ bL : ℤ, bL ≤ T.c - T.τ ∧ ∀ z ∈ Z, z ∈ T.lowCapRows ∨ T.c - z ≤ bL := by
  obtain ⟨b, hb, hf⟩ := hf
  refine ⟨b, hb, fun z hz => ?_⟩
  have := hf _ (Finset.mem_map_of_mem _ hz)
  rw [reflectT_capCols, ProjSetup.mem_map_refl] at this
  rcases this with h | h
  · left; simpa [ProjSetup.refl_apply] using h
  · right; simpa [ProjSetup.refl_apply] using h

/-- The reflection of a return pair, as a pair of upper frames: its rows are the old columns. -/
theorem reflect_strict {T : CapTemplate} {Rl Cl : Finset ℤ} (s3 : Rl \ Cl = T.I₀)
    (s4 : Cl \ Rl = T.C₀) :
    Cl.map (ProjSetup.refl T.c) \ Rl.map (ProjSetup.refl T.c) = T.reflectT.I₀ ∧
    Rl.map (ProjSetup.refl T.c) \ Cl.map (ProjSetup.refl T.c) = T.reflectT.C₀ := by
  constructor
  · rw [← Finset.map_sdiff, s4]; rfl
  · rw [← Finset.map_sdiff, s3]; rfl

/-- **The state-`10` windows of an actual cap template.**  A mixed frame has the cap lists of a row
frame below `τ` and a column frame at `σ`; the added lower return rows lie above `τ` by the filter of
the frame (when `τ` is not itself an added row), and every upper cap row above `σ` is an upper return
row by the filter of its complement dual. -/
theorem rowWindows_of_template {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hA : T.Active) (hc : T.c = r)
    (h1 : T.capRows = Ucap S r) (h2 : T.capCols = Cplus S r)
    (h3 : T.lowCapRows = Iminus S r) (h4 : T.lowCapCols = Vcap S r)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u)
    (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r)
    {σ τ : ℤ} (hσ : T.σ = σ) (hτ : T.τ = τ) (hσc : σ ≤ r) (hτ0 : 0 ≤ τ)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)
    (hresp : FrameResp (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0))
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))
    (dresp : FrameResp (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)).dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))) :
    RowWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB hc e1 e2 e3 e4
  have hr1 : ∀ x ∈ refRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refRowsOf_range hx
  have hr2 : ∀ x ∈ refColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refColsOf_range hx
  have hr3 : ∀ x ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowRowsOf_range hx
  have hr4 : ∀ x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowColsOf_range hx
  have refl_range : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x ≤ T.c) →
      ∀ x ∈ X.map (ProjSetup.refl T.c), 0 ≤ x ∧ x ≤ T.reflectT.c := fun X hX x hx => by
    have := hX _ (ProjSetup.mem_map_refl.mp hx)
    change 0 ≤ x ∧ x ≤ T.c
    omega
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨-, hov, hdu, -⟩ := mixed_filters (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap
      hcols (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)) hr1 hr2
    (refl_range _ hr4) (refl_range _ hr3) a1 a2 b3 b4 hresp dresp
  rw [← Finset.map_inter, Finset.inter_comm] at hov
  constructor
  · have := lowerClaim T (Rl := lowRowsOf S ((B * g : ℕ) : ℤ) r)
      (Cl := lowColsOf S ((B * g : ℕ) : ℤ) r) a3 a4 (by rw [hτ, h3]; exact hτs)
      (lowerFilter_of_reflect T hov)
    rw [hτ, h3] at this
    exact this
  · have := dual_claim_of_filter T a1 a2 hdu hA.up
    rw [hσ, h1] at this
    exact this

end SkewRibbonPeriod
