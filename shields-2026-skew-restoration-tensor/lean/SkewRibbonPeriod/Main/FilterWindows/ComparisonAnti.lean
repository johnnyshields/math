-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ComparisonAnti.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ComparisonAnti.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ComparisonAnti.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.Split
import SkewRibbonPeriod.Geometry.Propagation
import SkewGluing.Lines.WordFacts

/-!
# The complement dual of the flags and the return bands

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`: "on full flags this sends `(X, Y)` to
`([0, N] ∖ Y, [0, N] ∖ X)`, and on a return band `(I, C)` to `(K ∖ C, K ∖ I)`").

Antitransposition exchanges the proper flags by complement, `flagI (AT S) = [1, N) ∖ flagC S` and
`flagC (AT S) = [1, N) ∖ flagI S` (`flagI_antitranspose`, `flagC_antitranspose`).  Every window of
a flag in `[1, N)` therefore dualizes: a position lies in the window of `AT S` exactly when it lies
in the range and not in the window of the other flag of `S`.  The reference, lower reference and
cap bands are read this way (`mem_refRowsOf_anti`, ..., `mem_Cplus_anti`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

theorem mem_flagI_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} :
    k ∈ flagI (antitranspose S) ↔ 1 ≤ k ∧ k < (span S : ℤ) ∧ k ∉ flagC S := by
  rw [mem_flagI, span_antitranspose]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h => ?_⟩
    have := (mem_flagC.mp h).2.2
    rw [wordB_antitranspose hS h1 h2] at h3
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [wordB_antitranspose hS h1 h2]
    rcases Lines.wordA_bit hS h1 h2 with h | h
    · omega
    · exact absurd (mem_flagC.mpr ⟨h1, h2, h⟩) h3

theorem mem_flagC_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} :
    k ∈ flagC (antitranspose S) ↔ 1 ≤ k ∧ k < (span S : ℤ) ∧ k ∉ flagI S := by
  rw [mem_flagC, span_antitranspose]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h => ?_⟩
    have := (mem_flagI.mp h).2.2
    rw [wordA_antitranspose hS h1 h2] at h3
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [wordA_antitranspose hS h1 h2]
    rcases Lines.wordB_bit hS h1 h2 with h | h
    · omega
    · exact absurd (mem_flagI.mpr ⟨h1, h2, h⟩) h3

/-- A window of the row flag of `AT S` inside `[1, N)` is the complement, in the range, of the
same window of the column flag of `S`. -/
theorem mem_window_flagI_anti {S : Diagram} (hS : IsConnectedSkew S) {lo hi off y : ℤ}
    (h1 : 1 ≤ lo) (h2 : hi < (span S : ℤ)) :
    y ∈ window (flagI (antitranspose S)) lo hi off ↔
      (lo ≤ off + y ∧ off + y ≤ hi) ∧ y ∉ window (flagC S) lo hi off := by
  rw [mem_window, mem_window, mem_flagI_antitranspose hS]
  constructor
  · rintro ⟨⟨a, b, c⟩, d, e⟩
    exact ⟨⟨d, e⟩, fun h => c h.1⟩
  · rintro ⟨⟨d, e⟩, h⟩
    exact ⟨⟨by omega, by omega, fun hc => h ⟨hc, d, e⟩⟩, d, e⟩

theorem mem_window_flagC_anti {S : Diagram} (hS : IsConnectedSkew S) {lo hi off y : ℤ}
    (h1 : 1 ≤ lo) (h2 : hi < (span S : ℤ)) :
    y ∈ window (flagC (antitranspose S)) lo hi off ↔
      (lo ≤ off + y ∧ off + y ≤ hi) ∧ y ∉ window (flagI S) lo hi off := by
  rw [mem_window, mem_window, mem_flagC_antitranspose hS]
  constructor
  · rintro ⟨⟨a, b, c⟩, d, e⟩
    exact ⟨⟨d, e⟩, fun h => c h.1⟩
  · rintro ⟨⟨d, e⟩, h⟩
    exact ⟨⟨by omega, by omega, fun hc => h ⟨hc, d, e⟩⟩, d, e⟩

section Bands

variable {S : Diagram} (hS : IsConnectedSkew S) {p c y : ℤ}

include hS

/-- The reference rows of `AT S` are the complement of the reference columns of `S`. -/
theorem mem_refRowsOf_anti (hp : 1 ≤ p) (hpc : 1 ≤ (span S : ℤ) - p - c) :
    y ∈ refRowsOf (antitranspose S) p c ↔ (0 ≤ y ∧ y ≤ c) ∧ y ∉ refColsOf S p c := by
  unfold refRowsOf refColsOf
  rw [span_antitranspose, mem_window_flagI_anti hS hpc (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_refColsOf_anti (hp : 1 ≤ p) (hpc : 1 ≤ (span S : ℤ) - p - c) :
    y ∈ refColsOf (antitranspose S) p c ↔ (0 ≤ y ∧ y ≤ c) ∧ y ∉ refRowsOf S p c := by
  unfold refRowsOf refColsOf
  rw [span_antitranspose, mem_window_flagC_anti hS hpc (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_lowRowsOf_anti (hp : 1 ≤ p) (hpc : p + c < (span S : ℤ)) :
    y ∈ lowRowsOf (antitranspose S) p c ↔ (0 ≤ y ∧ y ≤ c) ∧ y ∉ lowColsOf S p c := by
  unfold lowRowsOf lowColsOf
  rw [mem_window_flagI_anti hS hp (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_lowColsOf_anti (hp : 1 ≤ p) (hpc : p + c < (span S : ℤ)) :
    y ∈ lowColsOf (antitranspose S) p c ↔ (0 ≤ y ∧ y ≤ c) ∧ y ∉ lowRowsOf S p c := by
  unfold lowRowsOf lowColsOf
  rw [mem_window_flagC_anti hS hp (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

/-- The upper cap columns of `AT S` are the complement of the upper cap rows without their top
row. -/
theorem mem_Cplus_anti (hcN : c < (span S : ℤ)) :
    y ∈ Cplus (antitranspose S) c ↔ (0 ≤ y ∧ y < c) ∧ y ∉ Iplus S c := by
  unfold Cplus Iplus
  rw [span_antitranspose, mem_window_flagC_anti hS (by omega : 1 ≤ (span S : ℤ) - c)
    (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_Iplus_anti (hcN : c < (span S : ℤ)) :
    y ∈ Iplus (antitranspose S) c ↔ (0 ≤ y ∧ y < c) ∧ y ∉ Cplus S c := by
  unfold Cplus Iplus
  rw [span_antitranspose, mem_window_flagI_anti hS (by omega : 1 ≤ (span S : ℤ) - c)
    (by omega)]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_Iminus_anti (hc : c < (span S : ℤ)) :
    y ∈ Iminus (antitranspose S) c ↔ (1 ≤ y ∧ y ≤ c) ∧ y ∉ Cminus S c := by
  unfold Iminus Cminus
  rw [mem_window_flagI_anti hS le_rfl hc]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

theorem mem_Cminus_anti (hc : c < (span S : ℤ)) :
    y ∈ Cminus (antitranspose S) c ↔ (1 ≤ y ∧ y ≤ c) ∧ y ∉ Iminus S c := by
  unfold Iminus Cminus
  rw [mem_window_flagC_anti hS le_rfl hc]
  constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨by omega, by omega⟩, d⟩

end Bands

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing Response

variable {S : Diagram} {q : ℕ} {c σ τ : ℤ}

/-- **The state-`00` windows of the antitranspose, on the source.**  The window form of the filter
on `AT S` is the pair of strict claims on the complementary lists of `S`: every lower cap column
outside the lower return columns lies above `τ`, and every upper cap row outside the return rows
lies below `σ`. -/
theorem ordWindows_anti_iff (hS : IsConnectedSkew S) (hq : 1 ≤ (q : ℤ))
    (hqc : (q : ℤ) + c < (span S : ℤ))
    (hqN : 1 ≤ (span S : ℤ) - (q : ℤ) - c) (hc : 0 ≤ c) :
    OrdWindows (antitranspose S) q c σ τ ↔
      (∀ v, v ∈ Vcap S c → v ∉ lowColsOf S (q : ℤ) c → τ < v) ∧
        ∀ v, v ∈ Ucap S c → v ∉ refRowsOf S (q : ℤ) c → v < σ := by
  have hcN : c < (span S : ℤ) := by omega
  unfold OrdWindows
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun v => ?_)
  · have e : (v ∈ lowRowsOf (antitranspose S) (q : ℤ) c ∧ v ∉ Iminus (antitranspose S) c) ↔
        (v ∈ Vcap S c ∧ v ∉ lowColsOf S (q : ℤ) c) := by
      rw [mem_lowRowsOf_anti hS hq hqc, mem_Iminus_anti hS hcN]
      unfold Vcap
      rw [Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨a, b⟩, d⟩, h⟩
        refine ⟨?_, d⟩
        by_cases h0 : v = 0
        · exact Or.inl h0
        · exact Or.inr (by_contra fun hn => h ⟨⟨by omega, b⟩, hn⟩)
      · rintro ⟨h | h, d⟩
        · subst h
          exact ⟨⟨⟨le_rfl, hc⟩, d⟩, fun h => by omega⟩
        · have := Cminus_range h
          exact ⟨⟨⟨by omega, this.2⟩, d⟩, fun hh => hh.2 h⟩
    rw [← and_imp, ← and_imp, e]
  · have e : (v ∈ refColsOf (antitranspose S) (q : ℤ) c ∧ v ∉ Cplus (antitranspose S) c) ↔
        (v ∈ Ucap S c ∧ v ∉ refRowsOf S (q : ℤ) c) := by
      rw [mem_refColsOf_anti hS hq hqN, mem_Cplus_anti hS hcN]
      unfold Ucap
      rw [Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨a, b⟩, d⟩, h⟩
        refine ⟨?_, d⟩
        by_cases h0 : v = c
        · exact Or.inl h0
        · exact Or.inr (by_contra fun hn => h ⟨⟨a, by omega⟩, hn⟩)
      · rintro ⟨h | h, d⟩
        · subst h
          exact ⟨⟨⟨hc, le_rfl⟩, d⟩, fun h => by omega⟩
        · have := Iplus_range hcN.le h
          exact ⟨⟨⟨this.1, by omega⟩, d⟩, fun hh => hh.2 h⟩
    rw [← and_imp, ← and_imp, e]

end SkewRibbonPeriod
