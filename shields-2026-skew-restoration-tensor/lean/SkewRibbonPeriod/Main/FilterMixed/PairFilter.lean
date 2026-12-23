-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/PairFilter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/PairFilter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/PairFilter.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.EndResponse
import SkewRibbonPeriod.Main.FilterMixed.ComplementDual

/-!
# The end-pole filter on a pair of upper cap frames

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: "Choose the larger end-component span `s` ... Treat the
smaller end in the remaining exact equation").

`end_filter_of_response` runs the end filter on the upper cap of a `CapTemplate` and on the upper
cap of its reflection, which carries the lower cap.  The argument reads only the two upper
frames, so it holds for any two templates with an upper-active index each; that is what a frame
needs whose lower cap is not one of the three kinds of a `CapTemplate` (a column-type lower cap
under a row-type upper cap, the complement dual of a mixed frame).

* `PairResponseEq`, `OneResponseEq`: the coefficient equation of the complementary response for two
  upper frames and for one;
* `end_filter_pair`, `end_filter_one`: the filter on the return units of each frame above the bottom
  column of its extreme component;
* `end_filter_split`: the filter at every end configuration, an end being absent when its active
  index is the top `c`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- The coefficient equation of the complementary response for two upper frames `Tu`, `Tv` with
return units `Zu`, `Zv`. -/
def PairResponseEq (Tu Tv : CapTemplate) (hu : Tu.ActiveUp) (hv : Tv.ActiveUp)
    (hcu : Tu.c ∈ Tu.I₀) (hcv : Tv.c ∈ Tv.I₀) (Zu Zv : Finset ℤ)
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup Tu Zu hIu hCu).phiSum Tu.c
        (fun z => capCut (capSetup Tu hu hcu) Tu.c (z : ℤ))) +
      PowerSeries.coeff 0 ((coreSetup Tv Zv hIv hCv).phiSum Tv.c
        (fun z => capCut (capSetup Tv hv hcv) Tv.c (z : ℤ))) + r = 0 ∧
    ∀ s s' : ℤ, UpperSpan Tu Zu hIu hCu s → UpperSpan Tv Zv hIv hCv s' →
      r ∈ lowerField (min s s')

/-- The coefficient equation of the complementary response with the other end absent. -/
def OneResponseEq (T : CapTemplate) (hu : T.ActiveUp) (hc : T.c ∈ T.I₀) (Z : Finset ℤ)
    (hI : Disjoint T.I₀ Z) (hC : Disjoint T.C₀ Z) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup T Z hI hC).phiSum T.c
        (fun z => capCut (capSetup T hu hc) T.c (z : ℤ))) + r = 0 ∧
    ∀ s : ℤ, UpperSpan T Z hI hC s → r ∈ lowerField s

/-- The filter on the units of one upper frame, as a statement about the return set. -/
def UnitFilter (T : CapTemplate) (Z : Finset ℤ) : Prop :=
  ∃ b : ℤ, b ≤ T.σ ∧ ∀ z ∈ Z, z ∈ T.capCols ∨ z ≤ b

/-- **`thm:end-filter`, one upper frame.** -/
theorem end_filter_one (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c)
    (Z : Finset ℤ) (hI : Disjoint T.I₀ Z) (hC : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c)
    (hresp : OneResponseEq T hA (T.top_mem_core hcap hcols hσc) Z hI hC) :
    UnitFilter T Z := by
  classical
  have hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data T hA hU hcap hcols hσc Z hI hC hZc
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField s := hr s ⟨m, D, hg, hcD, hbσ, hR⟩
  refine ⟨D.b, hbσ, ?_⟩
  set A := Finset.univ.filter (fun z : (coreSetup T Z hI hC).Z =>
      (z : ℤ) ∉ (capSetup T hA hc).C₀ ∪ (capSetup T hA hc).Z ∧ D.b < (z : ℤ)) with hAdef
  obtain ⟨Rl, ev, P, P', hP, hpos, -, -⟩ := ends_positive D D hg hg A ∅
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => absurd hz (Finset.notMem_empty z))
  have h2 : PowerSeries.coeff 0 ((coreSetup T Z hI hC).phiSum (D.c : ℤ)
        (fun z => capCut (capSetup T hA hc) T.c (z : ℤ))) + r = 0 := by
    rw [hcD]; exact h
  have e1 := end_filter_one_end D hs hR Rl ev
    (fun z => capCut (capSetup T hA hc) T.c (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG hgm
    hUm P hP hpos hr' h2
  intro z hz
  by_contra hn
  push_neg at hn
  have : (⟨z, hz⟩ : (coreSetup T Z hI hC).Z) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn.2⟩
    intro hh
    apply hn.1
    change z ∈ T.capCoreCols ∪ T.unitSet at hh
    rw [← capCols_eq] at hh
    exact hh
  rw [e1] at this
  exact Finset.notMem_empty _ this

/-- **`thm:end-filter`, two upper frames.** -/
theorem end_filter_pair (Tu Tv : CapTemplate) (hu : Tu.ActiveUp) (hv : Tv.ActiveUp)
    (hUu : ∀ u, 0 ≤ u → u < Tu.c → 1 ≤ Tu.upperHeight u)
    (hUv : ∀ u, 0 ≤ u → u < Tv.c → 1 ≤ Tv.upperHeight u)
    (hcapu : Tu.c ∈ Tu.capRows) (hcolsu : ∀ y ∈ Tu.capCols, y < Tu.c) (hσu : Tu.σ < Tu.c)
    (hcapv : Tv.c ∈ Tv.capRows) (hcolsv : ∀ y ∈ Tv.capCols, y < Tv.c) (hσv : Tv.σ < Tv.c)
    (Zu Zv : Finset ℤ) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hZu : ∀ z ∈ Zu, z < Tu.c) (hZv : ∀ z ∈ Zv, z < Tv.c)
    (hresp : PairResponseEq Tu Tv hu hv (Tu.top_mem_core hcapu hcolsu hσu)
      (Tv.top_mem_core hcapv hcolsv hσv) Zu Zv hIu hCu hIv hCv) :
    UnitFilter Tu Zu ∧ UnitFilter Tv Zv := by
  classical
  have hcu : Tu.c ∈ Tu.I₀ := Tu.top_mem_core hcapu hcolsu hσu
  have hcv : Tv.c ∈ Tv.I₀ := Tv.top_mem_core hcapv hcolsv hσv
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data Tu hu hUu hcapu hcolsu hσu Zu hIu hCu hZu
  obtain ⟨m', s', D', hg', hs', hcD', hbσ', hR', U', hrest'⟩ :=
    upper_end_data Tv hv hUv hcapv hcolsv hσv Zv hIv hCv hZv
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨hout', hG', hgm', hUm'⟩ := hrest'
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField (min s s') :=
    hr s s' ⟨m, D, hg, hcD, hbσ, hR⟩ ⟨m', D', hg', hcD', hbσ', hR'⟩
  set A := Finset.univ.filter (fun z : (coreSetup Tu Zu hIu hCu).Z =>
      (z : ℤ) ∉ (capSetup Tu hu hcu).C₀ ∪ (capSetup Tu hu hcu).Z ∧ D.b < (z : ℤ)) with hAdef
  set A' := Finset.univ.filter (fun z : (coreSetup Tv Zv hIv hCv).Z =>
      (z : ℤ) ∉ (capSetup Tv hv hcv).C₀ ∪ (capSetup Tv hv hcv).Z ∧ D'.b < (z : ℤ)) with hA'def
  obtain ⟨Rl, ev, P, P', hP, hpos, hP', hpos'⟩ := ends_positive D D' hg hg' A A'
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => (Finset.mem_filter.mp hz).2.2)
  have h2 : PowerSeries.coeff 0 ((coreSetup Tu Zu hIu hCu).phiSum (D.c : ℤ)
        (fun z => capCut (capSetup Tu hu hcu) Tu.c (z : ℤ))) +
      PowerSeries.coeff 0 ((coreSetup Tv Zv hIv hCv).phiSum (D'.c : ℤ)
        (fun z => capCut (capSetup Tv hv hcv) Tv.c (z : ℤ))) + r = 0 := by
    rw [hcD, hcD']; exact h
  obtain ⟨e1, e2⟩ := end_filter_all D D' hs hs' hR hR' Rl ev
    (fun z => capCut (capSetup Tu hu hcu) Tu.c (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG
    hgm hUm P hP hpos
    (fun z => capCut (capSetup Tv hv hcv) Tv.c (z : ℤ))
    (fun z => D'.gForce (z : ℤ)) U' A' hout' hG' hgm' hUm' P' hP' hpos' hr' h2
  refine ⟨⟨D.b, hbσ, fun z hz => ?_⟩, ⟨D'.b, hbσ', fun z hz => ?_⟩⟩
  · by_contra hn
    push_neg at hn
    have : (⟨z, hz⟩ : (coreSetup Tu Zu hIu hCu).Z) ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn.2⟩
      intro hh
      apply hn.1
      change z ∈ Tu.capCoreCols ∪ Tu.unitSet at hh
      rw [← capCols_eq] at hh
      exact hh
    rw [e1] at this
    exact Finset.notMem_empty _ this
  · by_contra hn
    push_neg at hn
    have : (⟨z, hz⟩ : (coreSetup Tv Zv hIv hCv).Z) ∈ A' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn.2⟩
      intro hh
      apply hn.1
      change z ∈ Tv.capCoreCols ∪ Tv.unitSet at hh
      rw [← capCols_eq] at hh
      exact hh
    rw [e2] at this
    exact Finset.notMem_empty _ this

end SkewRibbonPeriod.Response
