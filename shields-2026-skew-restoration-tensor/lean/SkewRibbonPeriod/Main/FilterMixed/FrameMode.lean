-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/FrameMode.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/FrameMode.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/FrameMode.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.ModeEnd

/-!
# The end filter of a frame with a present end

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response` with `e_R = 1`, `thm:end-filter`).

`FrameRespM` is the coefficient equation of the complementary response of a frame pair with the end
of each frame in its mode (`cutM`): an absent end sums over the added return units with the forcing
`capCut`, a present end over the missing cap units `Zref ∖ Z` with the forcing `capG`.
`Frame2.filterM` is the end filter it gives, and `missing_claim_of_filter` the consequence of the
filter on the missing cap units: every cap row above `σ` is a return row.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- The coefficient equation of the complementary response of a frame pair, each end in its mode. -/
def FrameRespM {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) (mu mv : Bool) (Zu Zv : Finset ℤ) : Prop :=
  (∀ (h1 : Tu.σ < Tu.c) (h2 : Tv.σ < Tv.c) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
      (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv),
    PairResponseEqM mu mv Tu Tv F.hu F.hv (Tu.top_mem_core F.hcapu F.hcolsu h1)
      (Tv.top_mem_core F.hcapv F.hcolsv h2) Zu Zv hIu hCu hIv hCv) ∧
  (∀ (h1 : Tu.σ < Tu.c), Tv.σ = Tv.c → ∀ (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu),
    OneResponseEqM mu Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1) Zu hIu hCu) ∧
  (Tu.σ = Tu.c → ∀ (h2 : Tv.σ < Tv.c) (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv),
    OneResponseEqM mv Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2) Zv hIv hCv)

/-- **The end filter of a frame pair at every end configuration, each end in its mode.** -/
theorem Frame2.filterM {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) {mu mv : Bool} {Zu Zv : Finset ℤ}
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hZu : ∀ z ∈ Zu, z ≤ Tu.c) (hZv : ∀ z ∈ Zv, z ≤ Tv.c) (hresp : FrameRespM F mu mv Zu Zv) :
    UnitFilterM mu Tu Zu ∧ UnitFilterM mv Tv Zv := by
  obtain ⟨hb, hu1, hv1⟩ := hresp
  have degU : Tu.σ = Tu.c → UnitFilterM mu Tu Zu := fun h =>
    ⟨Tu.c, h ▸ le_rfl, fun z hz => Or.inr (hZu z hz)⟩
  have degV : Tv.σ = Tv.c → UnitFilterM mv Tv Zv := fun h =>
    ⟨Tv.c, h ▸ le_rfl, fun z hz => Or.inr (hZv z hz)⟩
  have ltZ : ∀ (T : CapTemplate) (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
      (h : T.σ < T.c) (Z : Finset ℤ) (hI : Disjoint T.I₀ Z), (∀ z ∈ Z, z ≤ T.c) →
      ∀ z ∈ Z, z < T.c := fun T hcap hcols h Z hI hZ z hz =>
    lt_of_le_of_ne (hZ z hz) fun e =>
      Finset.disjoint_left.mp hI (T.top_mem_core hcap hcols h) (e ▸ hz)
  rcases lt_or_eq_of_le F.hσu with h1 | h1 <;> rcases lt_or_eq_of_le F.hσv with h2 | h2
  · exact end_filter_pair_mode mu mv Tu Tv F.hu F.hv F.hUu F.hUv F.hcapu F.hcolsu h1 F.hcapv
      F.hcolsv h2 Zu Zv hIu hCu hIv hCv (ltZ Tu F.hcapu F.hcolsu h1 Zu hIu hZu)
      (ltZ Tv F.hcapv F.hcolsv h2 Zv hIv hZv) (hb h1 h2 hIu hCu hIv hCv)
  · exact ⟨end_filter_one_mode mu Tu F.hu F.hUu F.hcapu F.hcolsu h1 Zu hIu hCu
      (ltZ Tu F.hcapu F.hcolsu h1 Zu hIu hZu) (hu1 h1 h2 hIu hCu), degV h2⟩
  · exact ⟨degU h1, end_filter_one_mode mv Tv F.hv F.hUv F.hcapv F.hcolsv h2 Zv hIv hCv
      (ltZ Tv F.hcapv F.hcolsv h2 Zv hIv hZv) (hv1 h1 h2 hIv hCv)⟩
  · exact ⟨degU h1, degV h2⟩

/-- **Every cap row above `σ` is a return row**, from the filter on the missing cap units
`Zref ∖ (R ∩ C)` of a present end. -/
theorem missing_claim_of_filter (T : CapTemplate) {R C : Finset ℤ} (s1 : R \ C = T.I₀)
    (hf : UnitFilterM true T (T.Zref \ (R ∩ C))) :
    ∀ v ∈ T.capRows, v ∉ R → v ≤ T.σ := by
  obtain ⟨b, hb, hf⟩ := hf
  intro v hv hvR
  rcases mem_capRows.mp hv with h | h | ⟨-, h⟩
  · exact absurd (Finset.mem_sdiff.mp (s1 ▸ h)).1 hvR
  · have hm : v ∈ T.Zref \ (R ∩ C) :=
      Finset.mem_sdiff.mpr ⟨h, fun hh => hvR (Finset.mem_inter.mp hh).1⟩
    rcases hf v hm with ⟨h', -⟩ | h'
    · simp at h'
    · exact le_trans h' hb
  · exact h.le

end SkewRibbonPeriod.Response
