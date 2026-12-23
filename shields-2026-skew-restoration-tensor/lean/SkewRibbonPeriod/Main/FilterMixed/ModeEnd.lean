-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/ModeEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/ModeEnd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/ModeEnd.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.FrameFilter

/-!
# The end filter with a present end

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`).

An end of a frame is either absent (`e = 0`) and its first-response numerator is a sum over the
added return units, with the forcing `capCut` of the cap, or present (`e = 1`) and its numerator is
a sum over the missing cap units `S ∖ Z`, with the forcing `capG` of the cap vector.  The end data
of the highest component (`upper_end_data`) holds for the forcing `capG` on every unit above the
bottom column `b`, whether or not the unit is a cap column; for an added unit `capCut = capG`.

* `cutM`: the forcing of an end in its mode (`true` is present: missing cap units);
* `PairResponseEqM`, `OneResponseEqM`: the coefficient equations with a mode at each end;
* `ModeFilter`: the filter of an end in its mode: an added unit is a cap column or at most `b`, a
  missing cap unit is at most `b`;
* `end_filter_pair_mode`, `end_filter_one_mode`: `thm:end-filter` for both modes.

**Differs from the paper's route.**  The paper filters the sets `A_R`, `A_L` of both modes by one
residue computation; here the unit set of the present end is the setup's unit set, so the existing
residue computation runs unchanged on the missing cap units.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- The forcing of an end in its mode: `capG` on the missing cap units of a present end (`true`),
`capCut` on the added units of an absent end (`false`). -/
noncomputable def cutM (mode : Bool) (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (z : ℤ) : LamK :=
  if mode = true then (capSetup T hA hc).capG T.c z else capCut (capSetup T hA hc) T.c z

/-- The end data of the highest component for the forcing of a mode. -/
def UpperEndDataM (mode : Bool) (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c) : Prop :=
    ∃ (m : ℕ) (s : ℤ) (D : TopData (coreSetup T Z hIZ hCZ) (Fin m) (lowerField s)),
      TopGeom D ∧ 0 < s ∧ (D.c : ℤ) = T.c ∧ D.b ≤ T.σ ∧
      (D.c : ℤ) - (coreSetup T Z hIZ hCZ).e D.ibot = s ∧
      ∃ U : (coreSetup T Z hIZ hCZ).Z → LamK,
        let hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
        let P := capSetup T hA hc
        let S := coreSetup T Z hIZ hCZ
        let A : Finset S.Z := Finset.univ.filter
          (fun z : S.Z => (mode = true ∨ (z : ℤ) ∉ P.C₀ ∪ P.Z) ∧ D.b < (z : ℤ))
        (∀ z ∉ A, cutM mode T hA hc z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0) ∧
        (∀ z ∈ A, cutM mode T hA hc z = D.gForce z -
          LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
            (S.A D.c D.ibot) * U z) ∧
        (∀ z ∈ A, D.gForce z ∈ lowerField s) ∧ (∀ z ∈ A, U z ∈ lowerField s)

theorem upper_end_data_mode (mode : Bool) (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c) :
    UpperEndDataM mode T hA hU hcap hcols hσc Z hIZ hCZ hZc := by
  unfold UpperEndDataM
  obtain ⟨b, ibot, m, c, D, hcT, hb0, hbσ, h1, h2, h3, h4, hg⟩ :=
    upper_topData T hA hU hcap hcols hσc Z hIZ hCZ hZc
  have hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  have hcD : (D.c : ℤ) = T.c := by rw [h1]; exact hcT
  have hR : (D.c : ℤ) - (coreSetup T Z hIZ hCZ).e D.ibot =
      (c : ℤ) - (coreSetup T Z hIZ hCZ).e ibot := by rw [h1, h2]
  have hdet := capSetup_det_ne_zero T hA hc hU
  have hanch := anchor_of_template T hA hc Z hIZ hCZ D hg hcD (by rw [h3]; exact hbσ) hσc
  refine ⟨m, _, D, hg, h4, hcD, by rw [h3]; exact hbσ, hR, ?_⟩
  classical
  let S := coreSetup T Z hIZ hCZ
  let P := capSetup T hA hc
  have hex : ∀ z : S.Z, D.b < (z : ℤ) → ∃ U ∈ lowerField ((c : ℤ) - S.e ibot),
      P.capG T.c z = D.gForce z - (D.top - D.ω) * U := fun z hz => by
    obtain ⟨U, hUm, hUe⟩ := D.anchored_forcing hg h4 hR P hdet T.σ (by rw [hcD]; exact hσc)
      hanch hz
    exact ⟨U, hUm, by rw [← hcD]; exact hUe⟩
  refine ⟨fun z => if h : D.b < (z : ℤ) then Classical.choose (hex z h) else 0, ?_⟩
  have hUc : ∀ z : S.Z, ∀ h : D.b < (z : ℤ), (Classical.choose (hex z h)) ∈
      lowerField ((c : ℤ) - S.e ibot) ∧
      P.capG T.c z = D.gForce z - (D.top - D.ω) * Classical.choose (hex z h) :=
    fun z h => Classical.choose_spec (hex z h)
  intro hc' P' S' A'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hbz : D.b < (z : ℤ)
    · have hin : mode = false ∧ (z : ℤ) ∈ P'.C₀ ∪ P'.Z := by
        by_contra hn
        apply hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbz⟩
        by_cases hm : mode = true
        · exact Or.inl hm
        · right
          intro hi
          exact hn ⟨by simpa using hm, hi⟩
      have hm : ¬ mode = true := by rw [hin.1]; simp
      have h0 : cutM mode T hA hc' z = 0 := by
        unfold cutM
        rw [if_neg hm]
        exact if_pos hin.2
      rw [h0, zero_mul]
    · have hne : (z : ℤ) ≠ D.b := fun h => by
        have hb : (S.e D.ibot : ℤ) = D.b := hg.e_ibot
        exact Finset.disjoint_left.mp S.hCZ (h ▸ hb ▸ (S.e D.ibot).2) z.2
      rw [D.compF_eq_zero_of_lt hg (by omega), mul_zero]
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hbz := hz'.2.2
    have hcut : cutM mode T hA hc' z = P.capG T.c z := by
      unfold cutM
      by_cases hm : mode = true
      · rw [if_pos hm]
      · have : (z : ℤ) ∉ P'.C₀ ∪ P'.Z := by
          rcases hz'.2.1 with h | h
          · exact absurd h hm
          · exact h
        rw [if_neg hm]
        exact if_neg this
    rw [hcut]
    simp only [dif_pos hbz]
    exact (hUc z hbz).2
  · intro z hz
    exact D.gForce_mem hg hR (Finset.mem_filter.mp hz).2.2
  · intro z hz
    have hbz := (Finset.mem_filter.mp hz).2.2
    simp only [dif_pos hbz]
    exact (hUc z hbz).1

/-- The coefficient equation of the complementary response for two upper frames, each end in its
mode. -/
def PairResponseEqM (mu mv : Bool) (Tu Tv : CapTemplate) (hu : Tu.ActiveUp) (hv : Tv.ActiveUp)
    (hcu : Tu.c ∈ Tu.I₀) (hcv : Tv.c ∈ Tv.I₀) (Zu Zv : Finset ℤ)
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup Tu Zu hIu hCu).phiSum Tu.c
        (fun z => cutM mu Tu hu hcu (z : ℤ))) +
      PowerSeries.coeff 0 ((coreSetup Tv Zv hIv hCv).phiSum Tv.c
        (fun z => cutM mv Tv hv hcv (z : ℤ))) + r = 0 ∧
    ∀ s s' : ℤ, UpperSpan Tu Zu hIu hCu s → UpperSpan Tv Zv hIv hCv s' →
      r ∈ lowerField (min s s')

/-- The coefficient equation of the complementary response with the other end absent, the end in its
mode. -/
def OneResponseEqM (mode : Bool) (T : CapTemplate) (hu : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (Z : Finset ℤ) (hI : Disjoint T.I₀ Z) (hC : Disjoint T.C₀ Z) : Prop :=
  ∃ r : LamK,
    PowerSeries.coeff 0 ((coreSetup T Z hI hC).phiSum T.c
        (fun z => cutM mode T hu hc (z : ℤ))) + r = 0 ∧
    ∀ s : ℤ, UpperSpan T Z hI hC s → r ∈ lowerField s

/-- The filter on the units of one upper frame in its mode: an absent end's units are cap columns or
at most `b`, a present end's units are at most `b`. -/
def UnitFilterM (mode : Bool) (T : CapTemplate) (Z : Finset ℤ) : Prop :=
  ∃ b : ℤ, b ≤ T.σ ∧ ∀ z ∈ Z, (mode = false ∧ z ∈ T.capCols) ∨ z ≤ b

theorem UnitFilter.toM {T : CapTemplate} {Z : Finset ℤ} (h : UnitFilter T Z) :
    UnitFilterM false T Z := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, fun z hz => (h z hz).imp (fun h' => ⟨rfl, h'⟩) id⟩

/-- **`thm:end-filter`, one upper frame, in its mode.** -/
theorem end_filter_one_mode (mode : Bool) (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c)
    (Z : Finset ℤ) (hI : Disjoint T.I₀ Z) (hC : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c)
    (hresp : OneResponseEqM mode T hA (T.top_mem_core hcap hcols hσc) Z hI hC) :
    UnitFilterM mode T Z := by
  classical
  have hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data_mode mode T hA hU hcap hcols hσc Z hI hC hZc
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField s := hr s ⟨m, D, hg, hcD, hbσ, hR⟩
  refine ⟨D.b, hbσ, ?_⟩
  set A := Finset.univ.filter (fun z : (coreSetup T Z hI hC).Z =>
      (mode = true ∨ (z : ℤ) ∉ (capSetup T hA hc).C₀ ∪ (capSetup T hA hc).Z) ∧ D.b < (z : ℤ))
    with hAdef
  obtain ⟨Rl, ev, P, P', hP, hpos, -, -⟩ := ends_positive D D hg hg A ∅
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => absurd hz (Finset.notMem_empty z))
  have h2 : PowerSeries.coeff 0 ((coreSetup T Z hI hC).phiSum (D.c : ℤ)
        (fun z => cutM mode T hA hc (z : ℤ))) + r = 0 := by
    rw [hcD]; exact h
  have e1 := end_filter_one_end D hs hR Rl ev
    (fun z => cutM mode T hA hc (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG hgm
    hUm P hP hpos hr' h2
  intro z hz
  by_contra hn
  push_neg at hn
  have hzA : (⟨z, hz⟩ : (coreSetup T Z hI hC).Z) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hn.2)⟩
    by_cases hm : mode = true
    · exact Or.inl hm
    · right
      intro hh
      apply hn.1 (by simpa using hm)
      change z ∈ T.capCoreCols ∪ T.unitSet at hh
      rw [← capCols_eq] at hh
      exact hh
  rw [e1] at hzA
  exact Finset.notMem_empty _ hzA

/-- **`thm:end-filter`, two upper frames, each end in its mode.** -/
theorem end_filter_pair_mode (mu mv : Bool) (Tu Tv : CapTemplate) (hu : Tu.ActiveUp)
    (hv : Tv.ActiveUp)
    (hUu : ∀ u, 0 ≤ u → u < Tu.c → 1 ≤ Tu.upperHeight u)
    (hUv : ∀ u, 0 ≤ u → u < Tv.c → 1 ≤ Tv.upperHeight u)
    (hcapu : Tu.c ∈ Tu.capRows) (hcolsu : ∀ y ∈ Tu.capCols, y < Tu.c) (hσu : Tu.σ < Tu.c)
    (hcapv : Tv.c ∈ Tv.capRows) (hcolsv : ∀ y ∈ Tv.capCols, y < Tv.c) (hσv : Tv.σ < Tv.c)
    (Zu Zv : Finset ℤ) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hZu : ∀ z ∈ Zu, z < Tu.c) (hZv : ∀ z ∈ Zv, z < Tv.c)
    (hresp : PairResponseEqM mu mv Tu Tv hu hv (Tu.top_mem_core hcapu hcolsu hσu)
      (Tv.top_mem_core hcapv hcolsv hσv) Zu Zv hIu hCu hIv hCv) :
    UnitFilterM mu Tu Zu ∧ UnitFilterM mv Tv Zv := by
  classical
  have hcu : Tu.c ∈ Tu.I₀ := Tu.top_mem_core hcapu hcolsu hσu
  have hcv : Tv.c ∈ Tv.I₀ := Tv.top_mem_core hcapv hcolsv hσv
  obtain ⟨m, s, D, hg, hs, hcD, hbσ, hR, U, hrest⟩ :=
    upper_end_data_mode mu Tu hu hUu hcapu hcolsu hσu Zu hIu hCu hZu
  obtain ⟨m', s', D', hg', hs', hcD', hbσ', hR', U', hrest'⟩ :=
    upper_end_data_mode mv Tv hv hUv hcapv hcolsv hσv Zv hIv hCv hZv
  obtain ⟨hout, hG, hgm, hUm⟩ := hrest
  obtain ⟨hout', hG', hgm', hUm'⟩ := hrest'
  obtain ⟨r, h, hr⟩ := hresp
  have hr' : r ∈ lowerField (min s s') :=
    hr s s' ⟨m, D, hg, hcD, hbσ, hR⟩ ⟨m', D', hg', hcD', hbσ', hR'⟩
  set A := Finset.univ.filter (fun z : (coreSetup Tu Zu hIu hCu).Z =>
      (mu = true ∨ (z : ℤ) ∉ (capSetup Tu hu hcu).C₀ ∪ (capSetup Tu hu hcu).Z) ∧ D.b < (z : ℤ))
    with hAdef
  set A' := Finset.univ.filter (fun z : (coreSetup Tv Zv hIv hCv).Z =>
      (mv = true ∨ (z : ℤ) ∉ (capSetup Tv hv hcv).C₀ ∪ (capSetup Tv hv hcv).Z) ∧ D'.b < (z : ℤ))
    with hA'def
  obtain ⟨Rl, ev, P, P', hP, hpos, hP', hpos'⟩ := ends_positive D D' hg hg' A A'
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => (Finset.mem_filter.mp hz).2.2)
  have h2 : PowerSeries.coeff 0 ((coreSetup Tu Zu hIu hCu).phiSum (D.c : ℤ)
        (fun z => cutM mu Tu hu hcu (z : ℤ))) +
      PowerSeries.coeff 0 ((coreSetup Tv Zv hIv hCv).phiSum (D'.c : ℤ)
        (fun z => cutM mv Tv hv hcv (z : ℤ))) + r = 0 := by
    rw [hcD, hcD']; exact h
  obtain ⟨e1, e2⟩ := end_filter_all D D' hs hs' hR hR' Rl ev
    (fun z => cutM mu Tu hu hcu (z : ℤ)) (fun z => D.gForce (z : ℤ)) U A hout hG
    hgm hUm P hP hpos
    (fun z => cutM mv Tv hv hcv (z : ℤ))
    (fun z => D'.gForce (z : ℤ)) U' A' hout' hG' hgm' hUm' P' hP' hpos' hr' h2
  refine ⟨⟨D.b, hbσ, fun z hz => ?_⟩, ⟨D'.b, hbσ', fun z hz => ?_⟩⟩
  · by_contra hn
    push_neg at hn
    have hzA : (⟨z, hz⟩ : (coreSetup Tu Zu hIu hCu).Z) ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn.2⟩
      by_cases hm : mu = true
      · exact Or.inl hm
      · right
        intro hh
        apply hn.1 (by simpa using hm)
        change z ∈ Tu.capCoreCols ∪ Tu.unitSet at hh
        rw [← capCols_eq] at hh
        exact hh
    rw [e1] at hzA
    exact Finset.notMem_empty _ hzA
  · by_contra hn
    push_neg at hn
    have hzA : (⟨z, hz⟩ : (coreSetup Tv Zv hIv hCv).Z) ∈ A' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn.2⟩
      by_cases hm : mv = true
      · exact Or.inl hm
      · right
        intro hh
        apply hn.1 (by simpa using hm)
        change z ∈ Tv.capCoreCols ∪ Tv.unitSet at hh
        rw [← capCols_eq] at hh
        exact hh
    rw [e2] at hzA
    exact Finset.notMem_empty _ hzA

end SkewRibbonPeriod.Response
