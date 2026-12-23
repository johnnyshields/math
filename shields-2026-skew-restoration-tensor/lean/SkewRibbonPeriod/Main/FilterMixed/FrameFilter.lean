-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/FrameFilter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/FrameFilter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/FrameFilter.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.PairFilter
import SkewRibbonPeriod.Main.FilterWindows.Windows

/-!
# The end filter of a frame and of its complement dual

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`) and section "Type and clock compatibility" (`prop:clocks`:
the antitransposed frame, `(I, C) ↦ (K ∖ C, K ∖ I)`).

A `Frame2 Tu Tv` is a pair of upper cap frames: `Tu` the upper cap, `Tv` the reflection of the lower
cap.  `FrameResp` is the coefficient equation of the complementary response for its return units at
every end configuration (an end is absent when its active index is the top `c`), and
`Frame2.filter` the end filter it gives.  `Frame2.dual` is the pair of complement duals, again a
`Frame2`.  On the return pairs `(R, C)` of the two frames:

* `upper_claim_of_filter`: the filter on the units gives the added return columns below `σ`;
* `dual_claim_of_filter`: the filter of the dual gives the missing cap rows at or below `σ`, that
  is, every cap row above `σ` is a return row.

The second is the inclusion opposite to the first: it is not a statement about the frame itself but
about its complement dual, which carries its own response equation.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- A pair of upper cap frames with the hypotheses the end filter reads. -/
structure Frame2 (Tu Tv : CapTemplate) : Prop where
  hu : Tu.ActiveUp
  hv : Tv.ActiveUp
  hUu : ∀ u, 0 ≤ u → u < Tu.c → 1 ≤ Tu.upperHeight u
  hUv : ∀ u, 0 ≤ u → u < Tv.c → 1 ≤ Tv.upperHeight u
  hcapu : Tu.c ∈ Tu.capRows
  hcolsu : ∀ y ∈ Tu.capCols, y < Tu.c
  hcapv : Tv.c ∈ Tv.capRows
  hcolsv : ∀ y ∈ Tv.capCols, y < Tv.c
  hσu : Tu.σ ≤ Tu.c
  hσv : Tv.σ ≤ Tv.c

/-- The coefficient equation of the complementary response of a frame pair with return units
`Zu`, `Zv`, at each end configuration. -/
def FrameResp {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) (Zu Zv : Finset ℤ) : Prop :=
  (∀ (h1 : Tu.σ < Tu.c) (h2 : Tv.σ < Tv.c) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
      (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv),
    PairResponseEq Tu Tv F.hu F.hv (Tu.top_mem_core F.hcapu F.hcolsu h1)
      (Tv.top_mem_core F.hcapv F.hcolsv h2) Zu Zv hIu hCu hIv hCv) ∧
  (∀ (h1 : Tu.σ < Tu.c), Tv.σ = Tv.c → ∀ (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu),
    OneResponseEq Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1) Zu hIu hCu) ∧
  (Tu.σ = Tu.c → ∀ (h2 : Tv.σ < Tv.c) (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv),
    OneResponseEq Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2) Zv hIv hCv)

/-- **The end filter of a frame pair, at every end configuration.** -/
theorem Frame2.filter {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) {Zu Zv : Finset ℤ}
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hZu : ∀ z ∈ Zu, z ≤ Tu.c) (hZv : ∀ z ∈ Zv, z ≤ Tv.c) (hresp : FrameResp F Zu Zv) :
    UnitFilter Tu Zu ∧ UnitFilter Tv Zv := by
  obtain ⟨hb, hu1, hv1⟩ := hresp
  have degU : Tu.σ = Tu.c → UnitFilter Tu Zu := fun h =>
    ⟨Tu.c, h ▸ le_rfl, fun z hz => Or.inr (hZu z hz)⟩
  have degV : Tv.σ = Tv.c → UnitFilter Tv Zv := fun h =>
    ⟨Tv.c, h ▸ le_rfl, fun z hz => Or.inr (hZv z hz)⟩
  have ltZ : ∀ (T : CapTemplate) (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
      (h : T.σ < T.c) (Z : Finset ℤ) (hI : Disjoint T.I₀ Z), (∀ z ∈ Z, z ≤ T.c) →
      ∀ z ∈ Z, z < T.c := fun T hcap hcols h Z hI hZ z hz =>
    lt_of_le_of_ne (hZ z hz) fun e =>
      Finset.disjoint_left.mp hI (T.top_mem_core hcap hcols h) (e ▸ hz)
  rcases lt_or_eq_of_le F.hσu with h1 | h1 <;> rcases lt_or_eq_of_le F.hσv with h2 | h2
  · exact end_filter_pair Tu Tv F.hu F.hv F.hUu F.hUv F.hcapu F.hcolsu h1 F.hcapv F.hcolsv h2
      Zu Zv hIu hCu hIv hCv (ltZ Tu F.hcapu F.hcolsu h1 Zu hIu hZu)
      (ltZ Tv F.hcapv F.hcolsv h2 Zv hIv hZv) (hb h1 h2 hIu hCu hIv hCv)
  · exact ⟨end_filter_one Tu F.hu F.hUu F.hcapu F.hcolsu h1 Zu hIu hCu
      (ltZ Tu F.hcapu F.hcolsu h1 Zu hIu hZu) (hu1 h1 h2 hIu hCu), degV h2⟩
  · exact ⟨degU h1, end_filter_one Tv F.hv F.hUv F.hcapv F.hcolsv h2 Zv hIv hCv
      (ltZ Tv F.hcapv F.hcolsv h2 Zv hIv hZv) (hv1 h1 h2 hIv hCv)⟩
  · exact ⟨degU h1, degV h2⟩

/-- The complement dual of a frame pair is a frame pair. -/
theorem Frame2.dual {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) :
    Frame2 Tu.dualUpper Tv.dualUpper := by
  have one : ∀ (T : CapTemplate) (hA : T.ActiveUp)
      (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c),
      T.dualUpper.c ∈ T.dualUpper.capRows ∧ ∀ y ∈ T.dualUpper.capCols, y < T.dualUpper.c :=
    fun T hA hcap hcols => by
      refine ⟨(dualUpper_capRows hA).mpr ⟨⟨?_, le_rfl⟩, fun h => lt_irrefl _ (hcols _ h)⟩, ?_⟩
      · exact (capRows_range hA hcap).1
      · intro y hy
        obtain ⟨⟨_, h2⟩, h3⟩ := (dualUpper_capCols hA).mp hy
        exact lt_of_le_of_ne h2 fun e => h3 (e ▸ hcap)
  obtain ⟨a1, a2⟩ := one Tu F.hu F.hcapu F.hcolsu
  obtain ⟨b1, b2⟩ := one Tv F.hv F.hcapv F.hcolsv
  exact ⟨dualUpper_activeUp F.hu, dualUpper_activeUp F.hv,
    fun u h1 h2 => by rw [dualUpper_upperHeight F.hu]; exact F.hUu u h1 h2,
    fun u h1 h2 => by rw [dualUpper_upperHeight F.hv]; exact F.hUv u h1 h2,
    a1, a2, b1, b2, F.hσu, F.hσv⟩

/-- **The added return columns lie below `σ`**, from the filter on the units of the return pair
`(R, C)`, when `σ` is not itself an added column. -/
theorem upper_claim_of_filter (T : CapTemplate) {R C : Finset ℤ} (s1 : R \ C = T.I₀)
    (s2 : C \ R = T.C₀) (hσs : T.σ ∈ C → T.σ ∈ T.capCols) (hf : UnitFilter T (R ∩ C)) :
    ∀ v ∈ C, v ∉ T.capCols → v < T.σ :=
  upperClaim T s1 s2 hσs hf

/-- The units of the complement dual of the return pair `(R, C)` in `[0, c]`. -/
def dualUnits (c : ℤ) (R C : Finset ℤ) : Finset ℤ :=
  (Finset.Icc 0 c).filter fun x => x ∉ R ∧ x ∉ C

theorem mem_dualUnits {c : ℤ} {R C : Finset ℤ} {x : ℤ} :
    x ∈ dualUnits c R C ↔ (0 ≤ x ∧ x ≤ c) ∧ x ∉ R ∧ x ∉ C := by
  unfold dualUnits
  simp only [Finset.mem_filter, Finset.mem_Icc]

theorem dualUnits_disjoint {T : CapTemplate} {R C : Finset ℤ} (s1 : R \ C = T.I₀)
    (s2 : C \ R = T.C₀) :
    Disjoint T.dualUpper.I₀ (dualUnits T.c R C) ∧ Disjoint T.dualUpper.C₀ (dualUnits T.c R C) := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hz
    have : x ∈ R \ C := by rw [s1]; exact hx
    exact (mem_dualUnits.mp hz).2.1 (Finset.mem_sdiff.mp this).1
  · rw [Finset.disjoint_left]
    intro x hx hz
    have : x ∈ C \ R := by rw [s2]; exact hx
    exact (mem_dualUnits.mp hz).2.2 (Finset.mem_sdiff.mp this).1

/-- **Every cap row above `σ` is a return row**, from the filter on the units of the complement
dual of the return pair `(R, C)`: a cap row outside `R` is a vacancy of the pair, so a unit of the
dual, and the dual filter puts it at or below `σ`. -/
theorem dual_claim_of_filter (T : CapTemplate) {R C : Finset ℤ} (s1 : R \ C = T.I₀)
    (s2 : C \ R = T.C₀) (hf : UnitFilter T.dualUpper (dualUnits T.c R C))
    (hA : T.ActiveUp) :
    ∀ v ∈ T.capRows, v ∉ R → v ≤ T.σ := by
  obtain ⟨b, hb, hf⟩ := hf
  intro v hv hvR
  by_cases hvσ : v = T.σ
  · exact hvσ.le
  have hrange := capRows_range hA hv
  have hvC : v ∉ C := by
    intro hC
    have hmem : v ∈ C \ R := Finset.mem_sdiff.mpr ⟨hC, hvR⟩
    rw [s2] at hmem
    rcases mem_capRows.mp hv with h | h | ⟨-, h⟩
    · exact Finset.disjoint_left.mp T.core_disjoint h hmem
    · exact (T.zref_vacant v h).2.2.2 hmem
    · exact hvσ h
  rcases hf v (mem_dualUnits.mpr ⟨hrange, hvR, hvC⟩) with h | h
  · exact absurd hv ((dualUpper_capCols hA).mp h).2
  · exact le_trans h hb

end SkewRibbonPeriod.Response
