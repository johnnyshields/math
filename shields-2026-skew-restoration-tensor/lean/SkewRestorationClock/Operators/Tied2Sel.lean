/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Sel.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Facts
import SkewRestorationClock.Operators.TiedLists
import SkewRestorationClock.Operators.TiedMiddle
import SkewRestorationClock.Ribbon.ChartStationary

/-!
# The leading windows of the source heads `1, …, M` have the same selections

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "In each source read the leading interval is stationary at sites
`1, …, M`."

`lead_sel_eq`: the heads `1, …, M - 1` of the source word have the lists of the neutral head, the
terminal head agrees with it at the positions `≤ w - d - 1`, and the initial head agrees with it at the
positions `≥ d + 1`.  So the windows `[j p, j p + d]`, `1 ≤ j ≤ M`, of the proper board of the source
have the same selected columns and rows, and so do the windows of the turned board (the reflected
windows `[(M - j) p + w - d, (M - j) p + w]` of heads `0, …, M - 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The source windows at the heads `j`, `j'` have equal selections, in both readings.** -/
theorem lead_sel_eq {r : ℕ} (PF : Profile (r + 1)) {M p w d j j' : ℕ} (hspan : Prof.span PF = M * p + w)
    (hdw2 : 2 * d + 1 ≤ w) (hj : 1 ≤ j) (hjM : j ≤ M) (hj' : 1 ≤ j') (hjM' : j' ≤ M)
    (hneutral : ∀ i, 1 ≤ i → i < M →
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
  have lead : ∀ i, 1 ≤ i → i ≤ M → ∀ q, q ≤ d →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)) := by
    intro i hi1 hiM q hq
    by_cases hiM' : i = M
    · subst hiM'; exact hLM q (by omega)
    · rw [hneutral i hi1 (by omega)]; exact ⟨Iff.rfl, Iff.rfl⟩
  have trail : ∀ i, i < M → ∀ q, w - d ≤ q →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).1) ∧
      (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
        q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 1).2)) := by
    intro i hiM q hq
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hL0 q (by omega)
    · rw [hneutral i hi0 hiM]; exact ⟨Iff.rfl, Iff.rfl⟩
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
        have a := lead j hj hjM q (by omega)
        have b := lead j' hj' hjM' q (by omega)
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)).1
    simpa using this
  · have := (winSel_eq_of_headLists PF (p := p) (w := w) (j := j) (j' := j') (r₀ := 0) (len := d)
      (by simpa using hwj) (by simpa using hwj') (hpos j hj) (hpos j' hj')
      (by have := hjp j hjM; omega) (by have := hjp j' hjM'; omega) (by omega)
      (fun q _ hq => by
        have a := lead j hj hjM q (by omega)
        have b := lead j' hj' hjM' q (by omega)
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
        have a := trail (M - j) (by omega) q hq1
        have b := trail (M - j') (by omega) q hq1
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hr1 (by omega), SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hr2 (by omega)]
    rw [winSel_congr_pos e1 hr1 hw1, winSel_congr_pos e2 hr2 hw2, key.1]
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hr1 (by omega), SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hr2 (by omega)]
    rw [winSel_congr_pos e1 hr1 hw1, winSel_congr_pos e2 hr2 hw2, key.2]

end SkewRestorationClock.Operators
