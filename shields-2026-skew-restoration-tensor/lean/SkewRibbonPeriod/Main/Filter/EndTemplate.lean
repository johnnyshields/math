-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/EndTemplate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/EndTemplate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/EndTemplate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.EndPos
import SkewRibbonPeriod.Main.Filter.LowerEnd

/-!
# The end-pole filter of an actual cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: "Choose the larger end-component span `s` ... Treat the
smaller end in the remaining exact equation. This proves the stronger end-component exclusion").

For a `CapTemplate` with both ends present (`σ < c`, `0 < τ`), the highest component of the core
carries the upper end and the lowest component, read through the reflection, the lower end
(`upper_end_data`, `lower_end_data`).  `end_filter_template` states `thm:end-filter` for these data:
for the actual forcing `capCut` of each end, the vanishing of the constant coefficient of the
complementary response, `coeff 0 (phiSum S G) + coeff 0 (phiSum S' G') + r = 0` with a remainder `r`
in the lower field of the smaller end span, forces every return unit above the bottom column of
either component to be a cap column.  The positivity of the endpoint products is
`ends_positive`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

/-- The top row of the reflected cap template is a core row, from the positive lower heights. -/
theorem reflectT_top_mem_core (T : CapTemplate) (hA : T.Active)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c) :
    T.reflectT.c ∈ T.reflectT.I₀ := by
  have hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
    rw [T.reflectT_upperHeight]
    exact hL _ (by change u < T.c at h2; omega) (by change 0 ≤ u at h1; omega)
  have hc0 : 0 < T.reflectT.c := by change 0 < T.c; omega
  obtain ⟨hcap', hcols'⟩ := T.reflectT.top_of_heights (T.reflectT_activeUp hA) hc0 hU'
  have hσc' : T.reflectT.σ < T.reflectT.c := by change T.c - T.τ < T.c; omega
  exact T.reflectT.top_mem_core hcap' hcols' hσc'

open CapTemplate in
/-- **`thm:end-filter` for an actual cap template.**  With the forcing `capCut` of the upper cap on
the core setup with return units `ZR`, and of the reflected lower cap on the reflected core setup
with return units `ZL`, the vanishing complementary response with a remainder in the lower field of
the smaller span leaves no return unit above the bottom column of either component outside the
corresponding cap columns. -/
theorem end_filter_template (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    (ZR ZL : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZc : ∀ z ∈ ZR, z < T.c) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL)
    (hZpos : ∀ z ∈ ZL, 0 < z) :
    let hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
    let hc' : T.reflectT.c ∈ T.reflectT.I₀ := reflectT_top_mem_core T hA hL hτ hτc
    ∃ (bR bL : ℤ), bR ≤ T.σ ∧ bL ≤ T.c - T.τ ∧
      ∀ r : LamK, r ∈ lowerField (min (T.c - bR) (T.c - bL)) →
        PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum T.c
            (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ))) +
          PowerSeries.coeff 0
            ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
              (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).phiSum
              T.reflectT.c
              (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc') T.reflectT.c
                (z : ℤ))) + r = 0 →
        (∀ z : (coreSetup T ZR hIZ hCZ).Z,
          (z : ℤ) ∈ (capSetup T hA.up hc).C₀ ∪ (capSetup T hA.up hc).Z ∨ (z : ℤ) ≤ bR) ∧
        (∀ z : (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
              (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z,
          (z : ℤ) ∈ (capSetup T.reflectT (T.reflectT_activeUp hA) hc').C₀ ∪
            (capSetup T.reflectT (T.reflectT_activeUp hA) hc').Z ∨ (z : ℤ) ≤ bL) := by
  intro hc hc'
  classical
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data T hA.up hU hcap hcols hσc ZR hIZ hCZ hZc
  obtain ⟨hU', hcap', hcols', hσc', hIZ'', hCZ'', hZc'', hEnd'⟩ :=
    lower_end_data T hA hL hτ hτc ZL hIZ' hCZ' hZpos
  obtain ⟨m', s', D', hg', hs', hcD', hbσ', hR', U', hrest'⟩ := hEnd'
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨hout', hG', hgm', hUm'⟩ := hrest'
  refine ⟨D.b, D'.b, hbσ, ?_, ?_⟩
  · have : D'.b ≤ T.c - T.τ := hbσ'
    exact this
  intro r hr h
  set A := Finset.univ.filter (fun z : (coreSetup T ZR hIZ hCZ).Z =>
      (z : ℤ) ∉ (capSetup T hA.up hc).C₀ ∪ (capSetup T hA.up hc).Z ∧ D.b < (z : ℤ)) with hAdef
  set A' := Finset.univ.filter (fun z : (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z =>
      (z : ℤ) ∉ (capSetup T.reflectT (T.reflectT_activeUp hA) hc').C₀ ∪
        (capSetup T.reflectT (T.reflectT_activeUp hA) hc').Z ∧ D'.b < (z : ℤ)) with hA'def
  obtain ⟨Rl, ev, P, P', hP, hpos, hP', hpos'⟩ := ends_positive D D' hg hg' A A'
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => (Finset.mem_filter.mp hz).2.2)
  have hsR : s = T.c - D.b := by have h1 := hg.e_ibot; omega
  have hsL : s' = T.c - D'.b := by
    have h1 := hg'.e_ibot
    have h3 : T.reflectT.c = T.c := rfl
    omega
  have hr' : r ∈ lowerField (min s s') := by rw [hsR, hsL]; exact hr
  have h2 : PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum (D.c : ℤ)
        (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ))) +
      PowerSeries.coeff 0
        ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
          (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).phiSum
          (D'.c : ℤ) (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc')
            T.reflectT.c (z : ℤ))) + r = 0 := by
    rw [hcD, hcD']; exact h
  obtain ⟨e1, e2⟩ := end_filter_all D D' hs hs' hR hR' Rl ev
    (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG hgm
    hUm P hP hpos
    (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc') T.reflectT.c (z : ℤ))
    (fun z => D'.gForce (z : ℤ)) U' A' hout' hG' hgm' hUm' P' hP' hpos' hr' h2
  constructor
  · intro z
    by_contra hn
    push_neg at hn
    have : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1, hn.2⟩
    rw [e1] at this
    exact Finset.notMem_empty _ this
  · intro z
    by_contra hn
    push_neg at hn
    have : z ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1, hn.2⟩
    rw [e2] at this
    exact Finset.notMem_empty _ this

end SkewRibbonPeriod.Response
