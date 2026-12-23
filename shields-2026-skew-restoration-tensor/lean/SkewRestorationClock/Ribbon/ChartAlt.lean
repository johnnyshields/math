/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartAlt.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartHeads
import SkewRestorationClock.Ribbon.RevAlt
import SkewRestorationClock.Ribbon.NeutralBeyond
import SkewRestorationClock.Ribbon.CapTable

/-!
# The allowed alternatives on an actual chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`, `lem:private-count`).

* `turn_window_flags`: the flags of the local board of the window `[a, a + w]` of the turned board are
  the reflection `revFlags w` of the flags of the window `[m + 1 - a - (w + 1), …]` of the board.
* `chart_alt₂`, `chart_alt₁`: the relations `alt₂`, `alt₁` of `source_split_bound` for the source board
  of a ribbon chart, from the cap table (`alt_*`, `altRev_*`) and `chart_heads`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

section Window

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

theorem mem_winSel_val (S : Finset (Fin (m + 1))) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (x : ℕ) :
    x ∈ (winSel a w hw S).map Fin.valEmbedding ↔
      x ≤ w ∧ ∃ h : a + x < m + 1, (⟨a + x, h⟩ : Fin (m + 1)) ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := (mem_winSel_iff hw S j).mp hj
    exact ⟨by have := j.2; simp [Fin.valEmbedding_apply]; omega, by have := j.2; simp [winEmb] at hj' ⊢; omega, hj'⟩
  · rintro ⟨hx, h, hS⟩
    exact ⟨⟨x, by omega⟩, (mem_winSel_iff hw S _).mpr hS, rfl⟩

theorem mem_rev_map_val (C : Finset (Fin (m + 1))) {k : ℕ} (hk : k < m + 1) :
    (⟨k, hk⟩ : Fin (m + 1)) ∈ C.map Fin.revPerm.toEmbedding ↔
      (⟨m - k, by omega⟩ : Fin (m + 1)) ∈ C := by
  rw [mem_rev_map]
  have : Fin.rev (⟨k, hk⟩ : Fin (m + 1)) = ⟨m - k, by omega⟩ := Fin.ext (by simp)
  rw [this]

/-- **The window of the turned board is the reflected window.** -/
theorem turn_window_flags (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw₀ : (m + 1 - (a + (w + 1))) + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : I.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < a →
      ((turnPair e c : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val < a)
    (hb2 : ∀ c : I.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((turnPair e c : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val < a + (w + 1))
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)))
    (hc2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) + (w + 1)) :
    boardFlags (headBoard (turnPair e) (turnPair_weak e hweak) hw hb1 hb2) =
      revFlags w (boardFlags (headBoard e hweak hw₀ hc1 hc2)) := by
  have hbd : ∀ (S : Finset (Fin (m + 1))) (b : ℕ) (hb : b + (w + 1) ≤ m + 1),
      ∀ y ∈ ((winSel b w hb S).map Fin.valEmbedding : Finset ℕ), y ≤ w := by
    intro S b hb y hy
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at hy
    obtain ⟨j, -, rfl⟩ := hy
    have := j.2; omega
  unfold headBoard
  refine Prod.ext ?_ ?_
  · rw [boardFlags_winPair_rows]
    ext x
    rw [mem_rev_rows (by rw [boardFlags_winPair_cols]; exact hbd _ _ _), boardFlags_winPair_cols,
      mem_winSel_val _ hw, mem_winSel_val _ hw₀]
    constructor
    · rintro ⟨hx, h, hmem⟩
      rw [mem_rev_map_val _ h] at hmem
      refine ⟨hx, by omega, by omega, ?_⟩
      have : (⟨m + 1 - (a + (w + 1)) + (w - x), by omega⟩ : Fin (m + 1)) = ⟨m - (a + x), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this]; exact hmem
    · rintro ⟨hx, -, h, hmem⟩
      refine ⟨hx, by omega, ?_⟩
      rw [mem_rev_map_val _ (by omega)]
      have : (⟨m + 1 - (a + (w + 1)) + (w - x), h⟩ : Fin (m + 1)) = ⟨m - (a + x), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [← this]; exact hmem
  · rw [boardFlags_winPair_cols]
    ext x
    rw [mem_rev_cols (by rw [boardFlags_winPair_rows]; exact hbd _ _ _), boardFlags_winPair_rows,
      mem_winSel_val _ hw, mem_winSel_val _ hw₀]
    constructor
    · rintro ⟨hx, h, hmem⟩
      rw [mem_rev_map_val _ h] at hmem
      refine ⟨hx, by omega, by omega, ?_⟩
      have : (⟨m + 1 - (a + (w + 1)) + (w - x), by omega⟩ : Fin (m + 1)) = ⟨m - (a + x), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this]; exact hmem
    · rintro ⟨hx, -, h, hmem⟩
      refine ⟨hx, by omega, ?_⟩
      rw [mem_rev_map_val _ (by omega)]
      have : (⟨m + 1 - (a + (w + 1)) + (w - x), h⟩ : Fin (m + 1)) = ⟨m - (a + x), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [← this]; exact hmem


theorem headBoard_flags_congr (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a a' w : ℕ} (h : a = a')
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hb1' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a' → ((e c : Fin (m + 1)) : ℕ) < a')
    (hb2' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a' + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a' + (w + 1)) :
    boardFlags (headBoard e hweak hw hb1 hb2) = boardFlags (headBoard e hweak hw' hb1' hb2') := by
  subst h; rfl

/-- **Turning twice.**  The reflection of the window `[a, a + w]` of the turned board is the window
`[J, J + w]`, `J = m + 1 - (a + (w + 1))`, of the board. -/
theorem turn_turn_flags (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a w J : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hJ : J + (a + (w + 1)) = m + 1) (hJw : J + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : I.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < a →
      ((turnPair e c : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val < a)
    (hb2 : ∀ c : I.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((turnPair e c : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val < a + (w + 1))
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J → ((e c : Fin (m + 1)) : ℕ) < J)
    (hc2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1)) :
    boardFlags (turnPair (headBoard (turnPair e) (turnPair_weak e hweak) hw hb1 hb2)) =
      boardFlags (headBoard e hweak hJw hc1 hc2) := by
  have hoff : m + 1 - (a + (w + 1)) = J := by omega
  have hc1' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) := by rw [hoff]; exact hc1
  have hc2' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < m + 1 - (a + (w + 1)) + (w + 1) := by rw [hoff]; exact hc2
  rw [boardFlags_turn, turn_window_flags e hweak hw (by omega) hb1 hb2 hc1' hc2']
  obtain ⟨h1, h2⟩ := boardFlags_le
    (headBoard e hweak (by omega : (m + 1 - (a + (w + 1))) + (w + 1) ≤ m + 1) hc1' hc2')
  rw [revFlags_revFlags h1 h2]
  exact headBoard_flags_congr e hweak hoff _ _ _ _ _ _

end Window

section Flags

/-- **The flag relations of the neutral heads on a chart.**  For the table data of a ribbon chart
(`chart_heads`): the neutral head `N` of an internal block is an allowed alternative of the initial head
(`Alt`), and the reflected neutral head is an allowed alternative of the reflected terminal head. -/
theorem table_alts {cs : AttachCase} {s t w : ℕ} {R C : Finset ℕ} (hsw : s ≤ w) (htw : t ≤ w)
    (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1)) (hbase : IsBase cs s t R C)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) {H0 HM HN : Flags}
    (h0 : H0 = slotHead cs s t R C 0 1) (hM : HM = slotHead cs s t R C 1 0)
    (hN : HN = slotHead cs s t R C 0 0 ∨ HN = slotHead cs s t R C 1 1)
    (hcol0 : 0 ∈ H0.2) (hwM : w ∈ HM.1) :
    (∃ a, Alt (H0.1, H0.2.erase 0) HN a) ∧
      ∃ a, Alt (revFlags w (HM.1.erase w, HM.2)) (revFlags w HN) a := by
  subst h0 hM
  have hst' : cs.IsMixed → s ≠ t := fun h => hst.resolve_right (by simpa using h)
  cases cs
  · obtain ⟨hs, ht⟩ : s ∈ R ∧ t ∈ C := hbase
    obtain ⟨e1, e2, e3, e4⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [e1] at hcol0 ⊢; rw [e4] at hwM ⊢
    simp only at hcol0 hwM ⊢
    rcases hN with rfl | rfl
    · rw [e2]
      exact ⟨⟨t, alt_HH_Z0 hs ht hcol0⟩, ⟨w - s, altRev_HH_Z0 hR hC hsw htw hs ht hwM⟩⟩
    · rw [e3]
      exact ⟨⟨s, alt_HH_Z1 hs hcol0⟩, ⟨w - t, altRev_HH_Z1 hR hC hsw htw hs ht hwM⟩⟩
  · obtain ⟨ht, hs⟩ : t ∉ R ∧ s ∉ C := hbase
    obtain ⟨e1, e2, e3, e4⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [e1] at hcol0 ⊢; rw [e4] at hwM ⊢
    simp only at hcol0 hwM ⊢
    rcases hN with rfl | rfl
    · rw [e2]
      exact ⟨⟨t, alt_VV_Z0 ht hs hcol0⟩, ⟨w - s, altRev_VV_Z0 hR hC hsw htw ht hs hwM⟩⟩
    · rw [e3]
      exact ⟨⟨s, alt_VV_Z1 ht hs hcol0⟩, ⟨w - t, altRev_VV_Z1 hR hC hsw htw ht hs hwM⟩⟩
  · obtain ⟨hs, ht⟩ : s ∈ R ∧ t ∉ R := hbase
    obtain ⟨e1, e2, e3, e4⟩ := capTable_HV (s := s) (t := t) hs ht
    rw [e1] at hcol0 ⊢; rw [e4] at hwM ⊢
    simp only at hcol0 hwM ⊢
    rcases hN with rfl | rfl
    · rw [e2]
      exact ⟨⟨t, alt_HV_Z0 hs ht hcol0⟩, ⟨w - s, altRev_HV_Z0 hR hC hsw htw hs ht hwM⟩⟩
    · rw [e3]
      exact ⟨⟨s, alt_HV_Z1 hs ht hcol0⟩, ⟨w - t, altRev_HV_Z1 hR hC hsw htw hs ht hwM⟩⟩
  · obtain ⟨ht, hs⟩ : t ∈ C ∧ s ∉ C := hbase
    obtain ⟨e1, e2, e3, e4⟩ := capTable_VH (s := s) (t := t) ht hs
    rw [e1] at hcol0 ⊢; rw [e4] at hwM ⊢
    simp only at hcol0 hwM ⊢
    rcases hN with rfl | rfl
    · rw [e2]
      exact ⟨⟨t, alt_VH_Z0 ht hs hcol0⟩, ⟨w - s, altRev_VH_Z0 hR hC hsw htw ht hs hwM⟩⟩
    · rw [e3]
      exact ⟨⟨s, alt_VH_Z1 ht hs hcol0⟩, ⟨w - t, altRev_VH_Z1 hR hC hsw htw ht hs hwM⟩⟩

end Flags

end SkewRestorationClock.Ribbon
