-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStatesM.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStatesM.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedStatesM.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.FrameMode
import SkewRibbonPeriod.Main.FilterMixed.MixedStates

/-!
# The mixed-state windows with the present end in the paper's form

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`, and the mixed-state paragraph after
`tab:cap-signs`).

In state `10` the upper end is present (`e_R = 1`) and the lower end absent (`e_L = 0`); in state
`01` the upper end is absent and the lower end present.  A present end sums over the missing cap
units with the forcing `capG` (`lem:first-response`, `e_R = 1`), an absent end over the added return
units with `capCut`.  The data `RowStateDataM`, `ColStateDataM` carry the response equation
`FrameRespM` of the frame in these modes and no complement-dual equation; the windows follow from the
filter of each end (`missing_claim_of_filter` for the present end).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response CapTemplate

/-- The four unit-set filters of a frame pair with the modes of state `10` or `01`: the filters on
the two sets of units. -/
theorem mixed_filtersM {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) (mu mv : Bool)
    {Zu : Finset ℤ} {Rv Cv : Finset ℤ}
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu) (hZu : ∀ z ∈ Zu, z ≤ Tu.c)
    (hRv : ∀ x ∈ Rv, 0 ≤ x ∧ x ≤ Tv.c) (hCv : ∀ x ∈ Cv, 0 ≤ x ∧ x ≤ Tv.c)
    (s3 : Rv \ Cv = Tv.I₀) (s4 : Cv \ Rv = Tv.C₀)
    (resp : FrameRespM F mu mv Zu (Rv ∩ Cv)) :
    UnitFilterM mu Tu Zu ∧ UnitFilterM mv Tv (Rv ∩ Cv) := by
  obtain ⟨hIv, hCv'⟩ := inter_disjoint_strict (X := Rv) (Y := Cv) ⟨s3, s4⟩
  exact F.filterM hIu hCu hIv hCv' hZu (fun z hz => (hRv z (Finset.mem_inter.mp hz).1).2) resp


/-- **The state-`10` windows of an actual cap template, present upper end.**  The added lower return
rows lie above `τ` by the filter of the absent lower end (when `τ` is not itself an added row), and
every upper cap row above `σ` is an upper return row by the filter of the present upper end on the
missing cap units. -/
theorem rowWindows_of_templateM {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hA : T.Active) (hc : T.c = r)
    (h1 : T.capRows = Ucap S r) (h3 : T.lowCapRows = Iminus S r)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u)
    (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r)
    {σ τ : ℤ} (hσ : T.σ = σ) (hτ : T.τ = τ) (hσc : σ ≤ r) (hτ0 : 0 ≤ τ)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)
    (hresp : FrameRespM (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)) true false
      (T.Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))) :
    RowWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB hc e1 e2 e3 e4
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
  have hIu : Disjoint T.I₀ (T.Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
      refColsOf S ((B * g : ℕ) : ℤ) r)) :=
    Finset.disjoint_left.mpr fun x hx hz => (T.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.1 hx
  have hCu : Disjoint T.C₀ (T.Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
      refColsOf S ((B * g : ℕ) : ℤ) r)) :=
    Finset.disjoint_left.mpr fun x hx hz => (T.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.2 hx
  obtain ⟨hmu, hov⟩ := mixed_filtersM (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU
      hL hcap hcols (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)) true false hIu hCu
    (fun z hz => (T.zref_vacant z (Finset.mem_sdiff.mp hz).1).2.1)
    (refl_range _ hr4) (refl_range _ hr3) b3 b4 hresp
  have hov' : UnitFilter T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
      (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) := by
    obtain ⟨b, hb, hf⟩ := hov
    exact ⟨b, hb, fun z hz => (hf z (by rwa [Finset.inter_comm])).imp (fun h => h.2) id⟩
  have hov2 : UnitFilter T.reflectT ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
      (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) := by
    obtain ⟨b, hb, hf⟩ := hov
    exact ⟨b, hb, fun z hz => (hf z hz).imp (fun h => h.2) id⟩
  rw [← Finset.map_inter, Finset.inter_comm] at hov2
  constructor
  · have := lowerClaim T (Rl := lowRowsOf S ((B * g : ℕ) : ℤ) r)
      (Cl := lowColsOf S ((B * g : ℕ) : ℤ) r) a3 a4 (by rw [hτ, h3]; exact hτs)
      (lowerFilter_of_reflect T hov2)
    rw [hτ, h3] at this
    exact this
  · have := missing_claim_of_filter T a1 hmu
    rw [hσ, h1] at this
    exact this

/-- **The state-`01` windows of an actual frame, present lower end.** -/
theorem colWindows_of_frameM {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hc : T.c = r)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r)
    {σ τ : ℤ} (F : Frame2 (T.rowTop σ) (T.reflectT.colTop (T.c - τ)))
    (h2 : Cplus S r = refColsOf S ((A * g : ℕ) : ℤ) r)
    (h4 : Vcap S r = lowColsOf S ((A * g : ℕ) : ℤ) r)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (hresp : FrameRespM F false true
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (T.reflectT.Zref \ ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))) :
    ColWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB hc e1 e2 e3 e4
  have hr1 : ∀ x ∈ refRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refRowsOf_range hx
  have hr2 : ∀ x ∈ refColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refColsOf_range hx
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hIu, hCu'⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  have hIv : Disjoint (T.reflectT.colTop (T.c - τ)).I₀ (T.reflectT.Zref \
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))) :=
    Finset.disjoint_left.mpr fun x hx hz =>
      (T.reflectT.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.1 hx
  have hCv : Disjoint (T.reflectT.colTop (T.c - τ)).C₀ (T.reflectT.Zref \
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))) :=
    Finset.disjoint_left.mpr fun x hx hz =>
      (T.reflectT.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.2 hx
  obtain ⟨hou, hmv⟩ := F.filterM hIu hCu' hIv hCv
    (fun z hz => (hr1 z (Finset.mem_inter.mp hz).1).2)
    (fun z hz => (T.reflectT.zref_vacant z (Finset.mem_sdiff.mp hz).1).2.1) hresp
  constructor
  · intro v hv hvn
    have key := missing_claim_of_filter (T.reflectT.colTop (T.c - τ))
      (R := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
      (C := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) b3 hmv
      (T.c - v) (by
        rw [colTop_capRows, mem_reflectT_refRows, show T.c - (T.c - v) = v by ring, e4, ← h4]
        exact hv)
      (by
        rw [ProjSetup.mem_map_refl, show T.c - (T.c - v) = v by ring]
        exact hvn)
    change T.c - v ≤ T.c - τ at key
    omega
  · intro v hv hvn
    have hou' : UnitFilter (T.rowTop σ) (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
        refColsOf S ((B * g : ℕ) : ℤ) r) := by
      obtain ⟨b, hb, hf⟩ := hou
      exact ⟨b, hb, fun z hz => (hf z hz).imp (fun h => h.2) id⟩
    have := upper_claim_of_filter (T.rowTop σ) a1 a2 (by
        rw [rowTop_capCols, e2, ← h2]; exact hσs) hou' v hv (by
        rw [rowTop_capCols, e2, ← h2]; exact hvn)
    exact this

/-- The data of state `10` with the present upper end: an actual cap template of the mixed kind, the
identification of its lists with the cap and `p`-reference lists of `S`, and the response equation of
its frame, the upper end present and the lower end absent. -/
structure RowStateDataM (S : Diagram) (g r L A B : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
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
  hresp : FrameRespM (Frame2.ofTemplate T hA (by rw [hc]; exact_mod_cast hr0) hU hL hcap hcols
        (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)) true false
      (T.Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))

/-- The data of state `01` with the present lower end. -/
structure ColStateDataM (S : Diagram) (g r L A B : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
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
  hresp : FrameRespM (colFrame_of_lists hr0 hc e1 e2 e3 e4 h1 h2 h3 h4 hσrow hσ0 hσc hτrow hτ0 hU hL)
      false true
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (T.reflectT.Zref \ ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- **The mixed-state windows, present end in the paper's form.** -/
def MixedStateWindowsM : Prop :=
  ∀ {S : Diagram}, IsConnectedSkew S → ∀ {g r L A B : ℕ}, HasPHeights S g r →
    span S = L * g + r → 0 < r → r < g → B < A → 2 * A ≤ L → 1 ≤ B → ∀ {σ τ : ℤ},
    (∃ T, RowStateDataM S g r L A B σ τ T) ∨ (∃ T, ColStateDataM S g r L A B σ τ T) →
    RowWindows S (B * g) r σ τ ∨ ColWindows S (B * g) r σ τ

/-- **The mixed-state windows, present end in the paper's form.** -/
theorem mixedStateWindowsM : MixedStateWindowsM := by
  intro S hS g r L A B hP hspan hr0 hrg hBA hAL hB σ τ h
  rcases h with ⟨T, d⟩ | ⟨T, d⟩
  · exact Or.inl (rowWindows_of_templateM hS hP hspan hr0 hrg hBA hAL hB d.hA d.hc d.h1 d.h3
      d.hU d.hL d.hcap d.hcols d.e1 d.e2 d.e3 d.e4 d.hσ d.hτ d.hσc d.hτ0 d.hτs d.hresp)
  · exact Or.inr (colWindows_of_frameM hS hP hspan hr0 hrg hBA hAL hB d.hc d.e1 d.e2 d.e3 d.e4
      (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0 d.hσc
        d.hτrow d.hτ0 d.hU d.hL) d.h2 d.h4 d.hσs d.hresp)

end SkewRibbonPeriod
