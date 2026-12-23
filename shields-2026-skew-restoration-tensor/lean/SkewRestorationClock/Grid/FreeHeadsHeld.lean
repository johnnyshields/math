/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadsHeld.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadsBetweenN20
import SkewRestorationClock.Grid.FreeHeadsBetweenP4
import SkewRestorationClock.Grid.CellAdmissionPairs

/-!
# The free heads of the mate at the held pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`: "In either read, if `J_a` is free with `a = 1` or `a = t`").

For each held pair with `w + 2 ≤ p` or `w + 1 = p` and a chart source, the large components of the mate are
all of span `p + w` (`t = 1`), so the covered heads are `[a, a + 1]` for each opening `a`.  The theorems
`*_free_heads` list the internal free heads `1 ≤ j < M`:

| mate | `M` | large components `(a, l)` | free internal heads |
|---|---|---|---|
| `p4Mate` | 4 | `(1, 1)` | `3` |
| `p4Src` (flipped) | 4 | `(2, 1)` | `1` |
| `pairMate` (`N = 20`) | 6 | `(2, 1)`, `(4, 1)` | `1` |
| `p3Mate` | 7 | `(4, 1)` | `1, 2, 3, 6` |
| `m6Mate`, `n6Mate` | 6 | `(1, 1)`, `(3, 1)` | `5` |
| `q4Mate` | 4 | `(1, 1)` | `3` |

The turned read exchanges the head `j` with `M - j`, so the heads reached by `lem:free-action` in some read are
`1`, `t`, `M - 1`, `M - t`, that is `1` and `M - 1` for `t = 1`.  Every free head listed is among them, except
`2` and `3` of `p3Mate` (`p3_free_heads_unreached`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

theorem p4Mate_largeComp_iff {a l : ℕ} : LargeComp p4Mate 4 1 a l ↔ a = 1 ∧ l = 1 := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨rfl, rfl⟩ := p4_classify hc hl
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨4, 9, p4Mate_comp, by norm_num, rfl, rfl⟩

theorem p4Src_largeComp_iff {a l : ℕ} : LargeComp p4Src 4 1 a l ↔ a = 2 ∧ l = 1 := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨rfl, rfl⟩ := pf_classify hc hl
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨8, 13, p4Src_comp, by norm_num, rfl, rfl⟩

theorem q4Mate_largeComp_iff {a l : ℕ} : LargeComp q4Mate 4 2 a l ↔ a = 1 ∧ l = 1 := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨rfl, rfl⟩ := q4_classify hc hl
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨4, 10, q4Mate_comp, by norm_num, rfl, rfl⟩

theorem p3Mate_largeComp_iff {a l : ℕ} : LargeComp p3Mate 3 1 a l ↔ a = 4 ∧ l = 1 := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨i, hi, hA', hB'⟩ := p3_kids A B hc hl
    simp only [p3A] at hA' hB'
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨12, 16, p3Mate_comp, by norm_num, rfl, rfl⟩

theorem pairMate_large_classify : ∀ A < 19, ∀ B < 19, (A < B ∧ hAt mateFlags A = 0 ∧
    (∀ j < B, A ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (B + 1) = 0) → B - A = 5 →
    (A = 6 ∧ B = 11) ∨ (A = 12 ∧ B = 17) := by
  decide +kernel

theorem pairMate_largeComp_iff {a l : ℕ} :
    LargeComp pairMate 3 2 a l ↔ (a = 2 ∧ l = 1) ∨ (a = 4 ∧ l = 1) := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨hA19, hB19, hh⟩ := pairMate_posComp_lt hc
    have h5 : B - A = 5 := by
      rcases pairMate_comp_spans A hA19 B hB19 hh with h | h <;> omega
    have hcl := pairMate_large_classify A hA19 B hB19 hh h5
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨6, 11, pairMate_comp1, by norm_num, rfl, rfl⟩
    · exact ⟨12, 17, pairMate_comp2, by norm_num, rfl, rfl⟩

theorem m6Mate_largeComp_iff {a l : ℕ} :
    LargeComp m6Mate 4 1 a l ↔ (a = 1 ∧ l = 1) ∨ (a = 3 ∧ l = 1) := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    obtain ⟨i, hi, hA', hB'⟩ := m6_kids A B hc hl
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [m6A] at hA' hB' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨4, 9, m6Mate_comp1, by norm_num, rfl, rfl⟩
    · exact ⟨12, 17, m6Mate_comp2, by norm_num, rfl, rfl⟩

theorem n6Mate_largeComp_iff {a l : ℕ} :
    LargeComp n6Mate 4 2 a l ↔ (a = 1 ∧ l = 1) ∨ (a = 3 ∧ l = 1) := by
  constructor
  · rintro ⟨A, B, hc, hl, hA, hB⟩
    rcases n6_classify hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨4, 10, n6Mate_comp1, by norm_num, rfl, rfl⟩
    · exact ⟨12, 18, n6Mate_comp2, by norm_num, rfl, rfl⟩

/-- The free internal heads of `p4Mate`: `j = 3 = M - 1`. -/
theorem p4Mate_free_heads : ∀ j, 1 ≤ j → j < 4 →
    ((¬ ∃ a l, LargeComp p4Mate 4 1 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 3) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    exact h ⟨1, 1, p4Mate_largeComp_iff.2 ⟨rfl, rfl⟩, by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := p4Mate_largeComp_iff.1 hc
    omega

/-- The free internal heads of `p4Src` (flipped pair): `j = 1`. -/
theorem p4Src_free_heads : ∀ j, 1 ≤ j → j < 4 →
    ((¬ ∃ a l, LargeComp p4Src 4 1 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 1) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    exact h ⟨2, 1, p4Src_largeComp_iff.2 ⟨rfl, rfl⟩, by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := p4Src_largeComp_iff.1 hc
    omega

/-- The free internal heads of `q4Mate`: `j = 3 = M - 1`. -/
theorem q4Mate_free_heads : ∀ j, 1 ≤ j → j < 4 →
    ((¬ ∃ a l, LargeComp q4Mate 4 2 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 3) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    exact h ⟨1, 1, q4Mate_largeComp_iff.2 ⟨rfl, rfl⟩, by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := q4Mate_largeComp_iff.1 hc
    omega

/-- The free internal heads of `pairMate` (`N = 20`): `j = 1`. -/
theorem pairMate_free_heads : ∀ j, 1 ≤ j → j < 6 →
    ((¬ ∃ a l, LargeComp pairMate 3 2 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 1) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h ⟨2, 1, pairMate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨2, 1, pairMate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨4, 1, pairMate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨4, 1, pairMate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    rcases pairMate_largeComp_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The free internal heads of `p3Mate`: `1, 2, 3, 6`. -/
theorem p3Mate_free_heads : ∀ j, 1 ≤ j → j < 7 →
    ((¬ ∃ a l, LargeComp p3Mate 3 1 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    exact h ⟨4, 1, p3Mate_largeComp_iff.2 ⟨rfl, rfl⟩, by omega, by omega⟩
  · intro hj ⟨a, l, hc, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := p3Mate_largeComp_iff.1 hc
    omega

/-- The free internal heads of `m6Mate`: `j = 5 = M - 1`. -/
theorem m6Mate_free_heads : ∀ j, 1 ≤ j → j < 6 →
    ((¬ ∃ a l, LargeComp m6Mate 4 1 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 5) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h ⟨1, 1, m6Mate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨1, 1, m6Mate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨3, 1, m6Mate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨3, 1, m6Mate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    rcases m6Mate_largeComp_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The free internal heads of `n6Mate`: `j = 5 = M - 1`. -/
theorem n6Mate_free_heads : ∀ j, 1 ≤ j → j < 6 →
    ((¬ ∃ a l, LargeComp n6Mate 4 2 a l ∧ a ≤ j ∧ j ≤ a + l) ↔ j = 5) := by
  intro j h1 h2
  constructor
  · intro h
    by_contra hne
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h ⟨1, 1, n6Mate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨1, 1, n6Mate_largeComp_iff.2 (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨3, 1, n6Mate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
    · exact h ⟨3, 1, n6Mate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  · rintro rfl ⟨a, l, hc, h3, h4⟩
    rcases n6Mate_largeComp_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **The free heads of `p3Mate` outside the reach of `lem:free-action`** (`1`, `t = 1`, and their mirrors
`M - 1 = 6`, `M - t = 6` in the turned read): `2` and `3`. -/
theorem p3_free_heads_unreached : ∀ j, 1 ≤ j → j < 7 →
    ((¬ ∃ a l, LargeComp p3Mate 3 1 a l ∧ a ≤ j ∧ j ≤ a + l) ∧ j ≠ 1 ∧ j ≠ 6 ↔ (j = 2 ∨ j = 3)) := by
  intro j h1 h2
  constructor
  · rintro ⟨h, h3, h4⟩
    have := (p3Mate_free_heads j h1 h2).1 h
    omega
  · intro hj
    exact ⟨(p3Mate_free_heads j h1 h2).2 (by omega), by omega, by omega⟩

end SkewRestorationClock.Grid
