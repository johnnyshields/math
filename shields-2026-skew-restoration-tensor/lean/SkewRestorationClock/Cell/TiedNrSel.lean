/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrSel.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceFacts
import SkewRestorationClock.Cell.TiedWords
import SkewRestorationClock.Operators.Tied2Sel
import SkewRestorationClock.Operators.TiedMiddleSource

/-!
# The word-level facts of a tied source at the four sites only

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, the tied case): "use the shorter pole argument of `lem:tied` at just the initial,
first internal, last internal and terminal sites."

`SourceNeutralLoc` is `SourceNeutral` with the neutrality of the internal heads required at the heads
`M - 1` and `1` only (the first internal head and the reflected last internal head); the other internal
heads of a nonribbon source are not neutral.  `SourceTiedWordsLoc` bundles it with the slot structure.

* `lead_sel_eq_loc`: `lead_sel_eq` with the neutrality hypothesis at the four heads `j`, `j'`, `M - j`,
  `M - j'` only;
* `hsrcSel_of_neutral_loc`: the source windows at two of the heads `1`, `M - 1`, `M` have equal
  selections;
* `middle_sel_eq_head_loc`: the middle windows of the heads `1`, `M - 1`, `M`, `0` have the selections of
  the head `0`;
* `winSel_rev_stat_loc`: the reflected selection has the same middle window at the head `1` as at `0`,
  from the windows at the heads `M - 1` and `M`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The three head-list facts of a tied source at the four sites**: the last internal head agrees
with the first internal head, the terminal head with it up to position `w - d - 1`, the initial head
from position `d + 1`. -/
structure SourceNeutralLoc {r : ℕ} (PF : Profile (r + 1)) (p M w d : ℕ) : Prop where
  last : headLists (wordX PF.cells) (wordY PF.cells) p w (M - 1) =
    headLists (wordX PF.cells) (wordY PF.cells) p w 1
  terminal : ∀ i, i ≤ w - d - 1 →
    ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).1 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
    (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).2 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2))
  initial : ∀ i, d + 1 ≤ i →
    ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
    (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 ↔
      i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2))

/-- **What the four-site tied argument reads off the source word.** -/
structure SourceTiedWordsLoc {r : ℕ} (PF : Profile (r + 1)) (p M w d : ℕ) : Prop where
  slots : ∃ R C : Finset ℕ, SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C
  neutral : SourceNeutralLoc PF p M w d

/-- The internal heads `1` and `M - 1` of a four-site neutral source are one neutral choice. -/
theorem SourceNeutralLoc.head {r : ℕ} {PF : Profile (r + 1)} {p M w d : ℕ}
    (hSN : SourceNeutralLoc PF p M w d) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i < M)
    (hi : i = 1 ∨ i = M - 1) :
    headLists (wordX PF.cells) (wordY PF.cells) p w i =
      headLists (wordX PF.cells) (wordY PF.cells) p w 1 := by
  rcases hi with rfl | rfl
  · rfl
  · exact hSN.last

/-- **`lead_sel_eq` with the neutrality at four heads.** -/
theorem lead_sel_eq_loc {r : ℕ} (PF : Profile (r + 1)) {M p w d j j' : ℕ}
    (hspan : Prof.span PF = M * p + w)
    (hdw2 : 2 * d + 1 ≤ w) (hj : 1 ≤ j) (hjM : j ≤ M) (hj' : 1 ≤ j') (hjM' : j' ≤ M)
    (hneutral : ∀ i, 1 ≤ i → i < M → (i = j ∨ i = j' ∨ i = M - j ∨ i = M - j') →
      headLists (wordX PF.cells) (wordY PF.cells) p w i =
        headLists (wordX PF.cells) (wordY PF.cells) p w 1)
    (hLM : ∀ i, i ≤ w - d - 1 →
      ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).1 ↔
        i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).2 ↔
        i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)))
    (hL0 : ∀ i, d + 1 ≤ i →
      ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1 ↔
        i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 ↔
        i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)))
    (hp : 1 ≤ p) (hwj : j * p + (d + 1) ≤ Prof.span PF + 1)
    (hwj' : j' * p + (d + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      CF = Finset.univ.image (Prof.properCol PF) → IF = Finset.univ.image (Prof.properRow PF) →
      winSel (j * p) d hwj CF = winSel (j' * p) d hwj' CF ∧
        winSel (j * p) d hwj IF = winSel (j' * p) d hwj' IF ∧
        winSel (j * p) d hwj (CF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (j * p) d hwj (IF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (IF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hCF hIF
  subst hCF hIF
  -- list agreement of two heads on the leading positions
  have lead : ∀ i, 1 ≤ i → i ≤ M → (i = j ∨ i = j') → ∀ q, q ≤ d →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)) := by
    intro i hi1 hiM hmem q hq
    by_cases hiM' : i = M
    · subst hiM'; exact hLM q (by omega)
    · rw [hneutral i hi1 (by omega) (by omega)]; exact ⟨Iff.rfl, Iff.rfl⟩
  have trail : ∀ i, i < M → (i = M - j ∨ i = M - j') → ∀ q, w - d ≤ q →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)) := by
    intro i hiM hmem q hq
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hL0 q (by omega)
    · rw [hneutral i hi0 hiM (by omega)]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hjp : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hMi : ∀ i, i ≤ M → (M - i) * p + i * p = M * p := fun i hi => by
    rw [← Nat.add_mul]; congr 1; omega
  have hpos : ∀ i, 1 ≤ i → 0 < i * p + 0 := fun i hi => by
    have := Nat.mul_pos hi hp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (winSel_eq_of_headLists PF (p := p) (w := w) (j := j) (j' := j') (r₀ := 0) (len := d)
      (by simpa using hwj) (by simpa using hwj') (hpos j hj) (hpos j' hj')
      (by have := hjp j hjM; omega) (by have := hjp j' hjM'; omega) (by omega)
      (fun q _ hq => by
        have a := lead j hj hjM (by omega) q (by omega)
        have b := lead j' hj' hjM' (by omega) q (by omega)
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)).1
    simpa using this
  · have := (winSel_eq_of_headLists PF (p := p) (w := w) (j := j) (j' := j') (r₀ := 0) (len := d)
      (by simpa using hwj) (by simpa using hwj') (hpos j hj) (hpos j' hj')
      (by have := hjp j hjM; omega) (by have := hjp j' hjM'; omega) (by omega)
      (fun q _ hq => by
        have a := lead j hj hjM (by omega) q (by omega)
        have b := lead j' hj' hjM' (by omega) q (by omega)
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)).2
    simpa using this
  all_goals
    -- reflected windows: heads `M - j`, `M - j'`, positions `w - d, …, w`
    have hr1 : (Prof.span PF - j * p - d) + (d + 1) ≤ Prof.span PF + 1 := by
      have := hjp j hjM; omega
    have hr2 : (Prof.span PF - j' * p - d) + (d + 1) ≤ Prof.span PF + 1 := by
      have := hjp j' hjM'; omega
    have e1 : Prof.span PF - j * p - d = (M - j) * p + (w - d) := by
      have := hMi j hjM; omega
    have e2 : Prof.span PF - j' * p - d = (M - j') * p + (w - d) := by
      have := hMi j' hjM'; omega
    have hw1 : (M - j) * p + (w - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hw2 : (M - j') * p + (w - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hpos1 : 0 < (M - j) * p + (w - d) := by omega
    have hpos2 : 0 < (M - j') * p + (w - d) := by omega
    have key := winSel_eq_of_headLists PF (p := p) (w := w) (j := M - j) (j' := M - j')
      (r₀ := w - d) (len := d) hw1 hw2 hpos1 hpos2
      (by have := hMi j hjM; have := Nat.mul_pos hj hp; omega)
      (by have := hMi j' hjM'; have := Nat.mul_pos hj' hp; omega) (by omega)
      (fun q hq1 hq2 => by
        have a := trail (M - j) (by omega) (by omega) q hq1
        have b := trail (M - j') (by omega) (by omega) q hq1
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hr1 (by omega), SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hr2 (by omega)]
    rw [winSel_congr_pos e1 hr1 hw1, winSel_congr_pos e2 hr2 hw2, key.1]
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hr1 (by omega), SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hr2 (by omega)]
    rw [winSel_congr_pos e1 hr1 hw1, winSel_congr_pos e2 hr2 hw2, key.2]


/-- **The source windows at two of the heads `1`, `M - 1`, `M` have equal selections.** -/
theorem hsrcSel_of_neutral_loc {r : ℕ} (PF : Profile (r + 1)) {M p w d j j' : ℕ}
    (hspan : Prof.span PF = M * p + w) (hdw2 : 2 * d + 1 ≤ w) (hj : 1 ≤ j) (hjM : j ≤ M)
    (hj' : 1 ≤ j') (hjM' : j' ≤ M) (hjs : j = 1 ∨ j = M - 1 ∨ j = M)
    (hjs' : j' = 1 ∨ j' = M - 1 ∨ j' = M) (hp : 1 ≤ p) (hSN : SourceNeutralLoc PF p M w d)
    (hwj : j * p + (d + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (d + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (j * p) d hwj CF = winSel (j' * p) d hwj' CF ∧
        winSel (j * p) d hwj IF = winSel (j' * p) d hwj' IF ∧
        winSel (j * p) d hwj (CF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (j * p) d hwj (IF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (IF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hF
  obtain ⟨hC, hI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  exact lead_sel_eq_loc PF hspan hdw2 hj hjM hj' hjM'
    (fun i hi1 hiM hi => hSN.head hi1 hiM (by omega)) hSN.terminal hSN.initial hp hwj hwj'
    CF IF hC hI

/-- **The middle windows of the heads `0`, `1`, `M - 1`, `M` of the source have the selections of the
head `0`.** -/
theorem middle_sel_eq_head_loc {r : ℕ} (PF : Profile (r + 1)) {p M w d L j : ℕ}
    (hSN : SourceNeutralLoc PF p M w d) (hL : w = 2 * d + 2 + L) (hspan : Prof.span PF = M * p + w)
    (hj : j = 0 ∨ j = 1 ∨ j = M - 1 ∨ j = M) (hjM : j ≤ M) (hM : 2 ≤ M)
    (hwj : d + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
    (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1) :
    winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properCol PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properRow PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properRow PF)) := by
  have hlist : ∀ q, d + 1 ≤ q → q ≤ w - d - 1 →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2)) := by
    intro q h1 h2
    obtain ⟨a0, a1⟩ := hSN.initial q h1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨Iff.rfl, Iff.rfl⟩
    by_cases hjM' : j = M
    · subst hjM'
      obtain ⟨b0, b1⟩ := hSN.terminal q h2
      exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
    · have := hSN.head hj0 (by omega) (by omega)
      rw [this]
      exact ⟨a0.symm, a1.symm⟩
  have hip : j * p ≤ M * p := Nat.mul_le_mul_right p hjM
  constructor
  · ext x
    rw [mem_winSel_cols PF hwj x, mem_winSel_cols PF hw0 x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).2
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : d + 1 + j * p + (x : ℕ) = j * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  · ext x
    rw [mem_winSel_rows PF hwj x, mem_winSel_rows PF hw0 x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).1
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : d + 1 + j * p + (x : ℕ) = j * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩

/-- **The reflected selection has the same middle window at the head `1` as at the head `0`**, from the
windows at the heads `M - 1` and `M`. -/
theorem winSel_rev_stat_loc {m M p w d w' : ℕ} (hm : m = M * p + w) (hw : w = 2 * d + 2 + w')
    (S : Finset (Fin (m + 1))) (hM : 1 ≤ M)
    (hS1 : ∀ (hwj : d + 1 + (M - 1) * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1),
      winSel (d + 1 + (M - 1) * p) w' hwj S = winSel (d + 1) w' hw0 S)
    (hS2 : ∀ (hwj : d + 1 + M * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1),
      winSel (d + 1 + M * p) w' hwj S = winSel (d + 1) w' hw0 S) :
    ∀ (hw1 : d + 1 + 1 * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1),
      winSel (d + 1 + 1 * p) w' hw1 (S.map Fin.revPerm.toEmbedding) =
        winSel (d + 1) w' hw0 (S.map Fin.revPerm.toEmbedding) := by
  intro hw1 hw0
  have hmi : (M - 1) * p + 1 * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hip : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have e1 : m + 1 - (d + 1 + 1 * p + (w' + 1)) = d + 1 + (M - 1) * p := by omega
  have e2 : m + 1 - (d + 1 + (w' + 1)) = d + 1 + M * p := by omega
  have hr1 : (m + 1 - (d + 1 + 1 * p + (w' + 1))) + (w' + 1) ≤ m + 1 := by omega
  have hr0 : (m + 1 - (d + 1 + (w' + 1))) + (w' + 1) ≤ m + 1 := by omega
  ext x
  rw [mem_winSel_rev hw1 hr1, mem_winSel_rev hw0 hr0]
  rw [winSel_congr_pos e1 hr1 (by omega) S, winSel_congr_pos e2 hr0 (by omega) S,
    hS1 (by omega) hw0, hS2 (by omega) hw0]

end SkewRestorationClock.Cell
