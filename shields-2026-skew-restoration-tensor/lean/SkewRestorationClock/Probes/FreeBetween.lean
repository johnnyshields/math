/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/FreeBetween.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.FreeHeads
import SkewRestorationClock.Compensation.Comp2Between

/-!
# The sandwich at a head and `BetweenCaps` of its row and column lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, first sentence): "the actual spanning support lies between the two real caps of `K`".

For a diagram `B` and the head `j` (the window `[j p, j p + w]`), `Ribbon.headLists` is the pair of the row
list `{r ≤ w : X(j p + r) = 1}` and the column list `{r ≤ w : Y(j p + r) = 1}`.  The support
`headSupp` has the label `X` at the rows that are *not* in the row list and the label `Y` at the
columns that are in the column list.  Hence `FreeHeadAt B p w M j` (terminal support `⊆` support at `j`
`⊆` initial support) is, for the lists, `BetweenCaps` with the initial cap `L_0` and the terminal cap
`L_M`: rows from `L_0` up to `L_M`, columns from `L_M` up to `L_0`
(`freeHeadAt_iff_betweenCaps`).  The raw lists contain the column `0` of the initial head and the row
`w` of the terminal head, which the head inclusions of `lem:include` except.

`spanningSupportBetween_iff` identifies it with lane-comp2's `Compensation.SpanningSupportBetween`
when the caps are the table lists: `L_0 = slotHead cs s t R C 0 1` and `L_M = slotHead cs s t R C 1 0`
(`Ribbon.capTable_of_diagram` gives these after erasing the column `0` and the row `w`).
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

/-- The row list and the column list of the head `j` of `B`. -/
noncomputable def headListsOf (B : Diagram) (p w j : ℕ) : Finset ℕ × Finset ℕ :=
  headLists (wordX B) (wordY B) p w j

theorem mem_headListsOf_fst {B : Diagram} {p w j r : ℕ} :
    r ∈ (headListsOf B p w j).1 ↔ r ≤ w ∧ wordX B (j * p + r) = 1 := by
  unfold headListsOf headLists
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem mem_headListsOf_snd {B : Diagram} {p w j r : ℕ} :
    r ∈ (headListsOf B p w j).2 ↔ r ≤ w ∧ wordY B (j * p + r) = 1 := by
  unfold headListsOf headLists
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- **The sandwich at a head is `BetweenCaps` of its lists.** -/
theorem freeHeadAt_iff_betweenCaps {B : Diagram} (hB : IsConnectedSkew B) {p w M j : ℕ} :
    FreeHeadAt B p w M j ↔
      Compensation.BetweenCaps (headListsOf B p w 0) (headListsOf B p w M) (headListsOf B p w j) := by
  have hbin := fun q => word_binary hB q
  have hXs : ∀ (k r : ℕ), (Label.X, r) ∈ headSupp B p w k ↔
      r ≤ w ∧ r ∉ (headListsOf B p w k).1 := by
    intro k r
    rw [mem_headSupp_iff, mem_headListsOf_fst]
    have := (hbin (k * p + r)).1
    simp only [support]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, fun h => by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by
        have := h2 ∘ fun h => ⟨h1, h⟩
        omega⟩
  have hYs : ∀ (k r : ℕ), (Label.Y, r) ∈ headSupp B p w k ↔ r ∈ (headListsOf B p w k).2 := by
    intro k r
    rw [mem_headSupp_iff, mem_headListsOf_snd]
    simp only [support]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hr : ∀ (k r : ℕ), r ∈ (headListsOf B p w k).1 → r ≤ w := fun k r h =>
    (mem_headListsOf_fst.mp h).1
  have hc : ∀ (k r : ℕ), r ∈ (headListsOf B p w k).2 → r ≤ w := fun k r h =>
    (mem_headListsOf_snd.mp h).1
  unfold FreeHeadAt Compensation.BetweenCaps
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- rows of L_0 ⊆ rows of L_j: the unselected rows of the head j are unselected in L_0
      intro r hr0
      by_contra hn
      have := (hXs j r).mpr ⟨hr 0 r hr0, hn⟩
      have := ((hXs 0 r).mp (h1 this)).2
      exact this hr0
    · -- rows of L_j ⊆ rows of L_M
      intro r hrj
      by_contra hn
      have := (hXs M r).mpr ⟨hr j r hrj, hn⟩
      have := ((hXs j r).mp (h3 this)).2
      exact this hrj
    · -- columns of L_M ⊆ columns of L_j
      intro r hrM
      exact (hYs j r).mp (h3 ((hYs M r).mpr hrM))
    · intro r hrj
      exact (hYs 0 r).mp (h1 ((hYs j r).mpr hrj))
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨ℓ, r⟩ hmem
      cases ℓ
      · obtain ⟨hrw, hnot⟩ := (hXs j r).mp hmem
        exact (hXs 0 r).mpr ⟨hrw, fun h => hnot (a1 h)⟩
      · exact (hYs 0 r).mpr (a4 ((hYs j r).mp hmem))
    · rintro ⟨ℓ, r⟩ hmem
      cases ℓ
      · obtain ⟨hrw, hnot⟩ := (hXs M r).mp hmem
        exact (hXs j r).mpr ⟨hrw, fun h => hnot (a2 h)⟩
      · exact (hYs j r).mpr (a3 ((hYs M r).mp hmem))

/-- **`Compensation.SpanningSupportBetween` for the head `j` of `B`**, when the end heads are the
table caps `slotHead cs s t R C 0 1` and `slotHead cs s t R C 1 0`. -/
theorem spanningSupportBetween_iff {B : Diagram} (hB : IsConnectedSkew B) {p w M j : ℕ}
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (h0 : headListsOf B p w 0 = slotHead cs s t R C 0 1)
    (hM : headListsOf B p w M = slotHead cs s t R C 1 0) :
    FreeHeadAt B p w M j ↔
      Compensation.SpanningSupportBetween cs s t R C (headListsOf B p w j) := by
  rw [freeHeadAt_iff_betweenCaps hB, Compensation.SpanningSupportBetween, h0, hM]

/-- **The head layout of a nonribbon outer** (`lem:windows`, `lem:private-return`: "a head is covered
in a read if it belongs to an actual large interval, and free otherwise").  A family `large a l` of
whole large intervals: every head `j` with `a ≤ j ≤ a + l` of an interval lies in a matched
component (`CoveredHeadAt'`), and every head in no interval is free, i.e. lies between its caps
(`Cell.FirstHeadBetween` of the mate board). -/
def NonribbonHeadLayout : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ large : ℕ → ℕ → Prop,
          (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' H p χ.ω.width j) ∧
          ∀ j, 1 ≤ j → j < span χ.D → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
            ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
              ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
                (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
                (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
                Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
                  (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

/-- **`NonThinHeadsBetween` from the head layout**: a head is in an interval (covered) or in none
(free). -/
theorem nonThinHeadsBetween_of_layout (h : NonribbonHeadLayout) : NonThinHeadsBetween := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM _
  obtain ⟨large, hcov, hfree⟩ := h n ih F χ p hχ hF hn hD H hH hS
  by_cases hin : ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hin
    exact Or.inl (hcov a l hl j h1 h2)
  · right
    push Not at hin
    exact fun PH v hHeq hw0 hws hbm => hfree j hj1 hjM (fun a l hl h => by
      have := hin a l hl h.1; omega) PH v hHeq hw0 hws hbm

/-- **`thm:pitch` from its final inputs**: the ribbon head inclusions, the layout of the private
windows, the thin heads and the head layout. -/
theorem thmPitch_final (hsel : RibbonSelIncl) (hT : NonribbonLayoutT) (hlow : NonribbonThinLower)
    (hH : NonribbonHeadLayout) : ThmPitch :=
  thmPitch_of_layoutT_between hsel hT hlow (nonThinHeadsBetween_of_layout hH)

end SkewRestorationClock.Ribbon
