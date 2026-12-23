-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/EndResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/EndResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/EndResponse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ResponseEquation

/-!
# The end-pole filter from the coefficient equation of the complementary response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: "the input to `thm:end-filter` is the complementary
response `T_R + T_L = 0`").

`ResponseEq` is the coefficient equation consumed by `end_filter_template`, stated for the two
ends of a `CapTemplate` with return units `ZR`, `ZL`: the constant `z`-coefficients of the two
limiting numerators `φ_R`, `φ_L` of the forcing `capCut`, plus a remainder `r`, vanish, with `r` in
the lower field of the smaller of the spans of the two extreme positive components
(`UpperSpan`, `LowerSpan`).  `end_filter_of_response` derives the end filter from it.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- `s` is the span `c - b` of a highest positive component of the core setup with units `Z`,
presented as a `TopData` over the lower field of `s`, with `b ≤ σ`. -/
def UpperSpan (T : CapTemplate) (Z : Finset ℤ) (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z)
    (s : ℤ) : Prop :=
  ∃ (m : ℕ) (D : TopData (coreSetup T Z hIZ hCZ) (Fin m) (lowerField s)),
    TopGeom D ∧ (D.c : ℤ) = T.c ∧ D.b ≤ T.σ ∧
      (D.c : ℤ) - (coreSetup T Z hIZ hCZ).e D.ibot = s

/-- **The coefficient equation of the complementary response** (`thm:end-filter`, input): the
constant `z`-coefficients of the limiting numerators of the two cap responses sum, with a remainder
`r` in the lower field of the smaller extreme span, to zero. -/
def ResponseEq (T : CapTemplate) (hA : T.Active) (hc : T.c ∈ T.I₀)
    (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZR ZL : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ))) +
      PowerSeries.coeff 0
        ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
          (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).phiSum
          T.reflectT.c
          (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc') T.reflectT.c
            (z : ℤ))) + r = 0 ∧
    ∀ s s' : ℤ, UpperSpan T ZR hIZ hCZ s →
      UpperSpan T.reflectT (ZL.map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') s' →
      r ∈ lowerField (min s s')

/-- **`thm:end-filter` from the coefficient equation.**  The two ends of an actual cap template,
with the coefficient equation of the complementary response, leave no return unit above the bottom
column of either extreme component outside the cap columns. -/
theorem end_filter_of_response (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    (ZR ZL : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZc : ∀ z ∈ ZR, z < T.c) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL)
    (hZpos : ∀ z ∈ ZL, 0 < z)
    (hresp : ResponseEq T hA (T.top_mem_core hcap hcols hσc)
      (reflectT_top_mem_core T hA hL hτ hτc) ZR ZL hIZ hCZ hIZ' hCZ') :
    let hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
    let hc' : T.reflectT.c ∈ T.reflectT.I₀ := reflectT_top_mem_core T hA hL hτ hτc
    ∃ (bR bL : ℤ), bR ≤ T.σ ∧ bL ≤ T.c - T.τ ∧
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
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField (min s s') := hr s s' ⟨m, D, hg, hcD, hbσ, hR⟩ ⟨m', D', hg', hcD', hbσ', hR'⟩
  refine ⟨D.b, D'.b, hbσ, ?_, ?_⟩
  · have : D'.b ≤ T.c - T.τ := hbσ'
    exact this
  set A := Finset.univ.filter (fun z : (coreSetup T ZR hIZ hCZ).Z =>
      (z : ℤ) ∉ (capSetup T hA.up hc).C₀ ∪ (capSetup T hA.up hc).Z ∧ D.b < (z : ℤ)) with hAdef
  set A' := Finset.univ.filter (fun z : (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z =>
      (z : ℤ) ∉ (capSetup T.reflectT (T.reflectT_activeUp hA) hc').C₀ ∪
        (capSetup T.reflectT (T.reflectT_activeUp hA) hc').Z ∧ D'.b < (z : ℤ)) with hA'def
  obtain ⟨Rl, ev, P, P', hP, hpos, hP', hpos'⟩ := ends_positive D D' hg hg' A A'
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => (Finset.mem_filter.mp hz).2.2)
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

/-- The coefficient equation with the lower end absent (`σ = c`): only the reflected lower cap
contributes. -/
def ResponseEqLower (T : CapTemplate) (hA : T.Active) (hc' : T.reflectT.c ∈ T.reflectT.I₀)
    (ZL : Finset ℤ) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0
        ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
          (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).phiSum
          T.reflectT.c
          (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc') T.reflectT.c
            (z : ℤ))) + r = 0 ∧
    ∀ s' : ℤ, UpperSpan T.reflectT (ZL.map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') s' →
      r ∈ lowerField s'

/-- The coefficient equation with the upper end absent (`τ = 0`). -/
def ResponseEqUpper (T : CapTemplate) (hA : T.Active) (hc : T.c ∈ T.I₀) (ZR : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ))) + r = 0 ∧
    ∀ s : ℤ, UpperSpan T ZR hIZ hCZ s → r ∈ lowerField s

/-- **`thm:end-filter`, upper end alone** (`τ = 0`). -/
theorem end_filter_of_response_upper (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c)
    (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZc : ∀ z ∈ ZR, z < T.c)
    (hresp : ResponseEqUpper T hA (T.top_mem_core hcap hcols hσc) ZR hIZ hCZ) :
    let hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
    ∃ bR : ℤ, bR ≤ T.σ ∧
        ∀ z : (coreSetup T ZR hIZ hCZ).Z,
          (z : ℤ) ∈ (capSetup T hA.up hc).C₀ ∪ (capSetup T hA.up hc).Z ∨ (z : ℤ) ≤ bR := by
  intro hc
  classical
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data T hA.up hU hcap hcols hσc ZR hIZ hCZ hZc
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField s := hr s ⟨m, D, hg, hcD, hbσ, hR⟩
  refine ⟨D.b, hbσ, ?_⟩
  set A := Finset.univ.filter (fun z : (coreSetup T ZR hIZ hCZ).Z =>
      (z : ℤ) ∉ (capSetup T hA.up hc).C₀ ∪ (capSetup T hA.up hc).Z ∧ D.b < (z : ℤ)) with hAdef
  obtain ⟨Rl, ev, P, P', hP, hpos, -, -⟩ := ends_positive D D hg hg A ∅
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => absurd hz (Finset.notMem_empty z))
  have h2 : PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum (D.c : ℤ)
        (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ))) + r = 0 := by
    rw [hcD]; exact h
  have e1 := end_filter_one_end D hs hR Rl ev
    (fun z => capCut (capSetup T hA.up hc) T.c (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG hgm
    hUm P hP hpos hr' h2
  intro z
  by_contra hn
  push_neg at hn
  have : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1, hn.2⟩
  rw [e1] at this
  exact Finset.notMem_empty _ this

/-- **`thm:end-filter`, lower end alone** (`σ = c`). -/
theorem end_filter_of_response_lower (T : CapTemplate) (hA : T.Active)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    (ZL : Finset ℤ) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL)
    (hZpos : ∀ z ∈ ZL, 0 < z)
    (hresp : ResponseEqLower T hA (reflectT_top_mem_core T hA hL hτ hτc) ZL hIZ' hCZ') :
    let hc' : T.reflectT.c ∈ T.reflectT.I₀ := reflectT_top_mem_core T hA hL hτ hτc
    ∃ bL : ℤ, bL ≤ T.c - T.τ ∧
        ∀ z : (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
              (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z,
          (z : ℤ) ∈ (capSetup T.reflectT (T.reflectT_activeUp hA) hc').C₀ ∪
            (capSetup T.reflectT (T.reflectT_activeUp hA) hc').Z ∨ (z : ℤ) ≤ bL := by
  intro hc'
  classical
  obtain ⟨hU', hcap', hcols', hσc', hIZ'', hCZ'', hZc'', hEnd'⟩ :=
    lower_end_data T hA hL hτ hτc ZL hIZ' hCZ' hZpos
  obtain ⟨m', s', D', hg', hs', hcD', hbσ', hR', U', hrest'⟩ := hEnd'
  obtain ⟨hout', hG', hgm', hUm'⟩ := hrest'
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField s' := hr s' ⟨m', D', hg', hcD', hbσ', hR'⟩
  refine ⟨D'.b, hbσ', ?_⟩
  set A' := Finset.univ.filter (fun z : (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z =>
      (z : ℤ) ∉ (capSetup T.reflectT (T.reflectT_activeUp hA) hc').C₀ ∪
        (capSetup T.reflectT (T.reflectT_activeUp hA) hc').Z ∧ D'.b < (z : ℤ)) with hA'def
  obtain ⟨Rl, ev, P, P', hP, hpos, -, -⟩ := ends_positive D' D' hg' hg' A' ∅
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => absurd hz (Finset.notMem_empty z))
  have h2 : PowerSeries.coeff 0
        ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
          (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).phiSum
          (D'.c : ℤ) (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc')
            T.reflectT.c (z : ℤ))) + r = 0 := by
    rw [hcD']; exact h
  have e1 := end_filter_one_end D' hs' hR' Rl ev
    (fun z => capCut (capSetup T.reflectT (T.reflectT_activeUp hA) hc') T.reflectT.c (z : ℤ))
    (fun z => D'.gForce (z : ℤ)) U' A' hout' hG' hgm' hUm' P hP hpos hr' h2
  intro z
  by_contra hn
  push_neg at hn
  have : z ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1, hn.2⟩
  rw [e1] at this
  exact Finset.notMem_empty _ this

end SkewRibbonPeriod.Response
