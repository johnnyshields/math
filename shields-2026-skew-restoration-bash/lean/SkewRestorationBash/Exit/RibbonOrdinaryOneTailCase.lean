/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.EmptyTopology
import SkewMarkedFactor.MarkedCharts

/-!
# The ordinary one-tail case of a positive-width mark

A legal mark of positive width has a lower middle tail exactly when its phase \(s\) is below
the width, and an upper middle tail exactly when its phase \(t\) is positive.  The ordinary
cases are the attachments \((H,H)\) and \((V,V)\); the mixed ones are \((H,V)\) and \((V,H)\).
Every positive-width mark falls in exactly one of: mixed; ordinary with no tail; ordinary with
exactly one tail; ordinary with two tails.  This file fixes that split.
-/

namespace SkewGluing

namespace MarkedInner

/-- Some marked diagonal carries a lower middle tail. -/
def HasLowerTail (ω : MarkedInner) : Prop :=
  ∃ a : ℤ, 0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧ ω.TailLower a

/-- Some marked diagonal carries an upper middle tail. -/
def HasUpperTail (ω : MarkedInner) : Prop :=
  ∃ a : ℤ, 0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧ ω.TailUpper a

/-- The lower tail is present exactly when the lower phase is below the width. -/
theorem hasLowerTail_iff {ω : MarkedInner} {s t : ℤ} (h : ω.IsPhases s t) :
    ω.HasLowerTail ↔ s < ω.widthZ := by
  obtain ⟨h1, h2, h3, h4, hl, _⟩ := h
  constructor
  · rintro ⟨a, ha0, ha1, hat⟩
    have := (hl a ha0 ha1).mp hat
    omega
  · intro hs
    exact ⟨s, by omega, by omega, (hl s (by omega) (by omega)).mpr le_rfl⟩

/-- The upper tail is present exactly when the upper phase is positive. -/
theorem hasUpperTail_iff {ω : MarkedInner} {s t : ℤ} (h : ω.IsPhases s t) :
    ω.HasUpperTail ↔ 0 < t := by
  obtain ⟨h1, h2, h3, h4, _, hu⟩ := h
  constructor
  · rintro ⟨a, ha0, ha1, hat⟩
    have := (hu a ha0 ha1).mp hat
    omega
  · intro ht
    exact ⟨0, le_rfl, by omega, (hu 0 le_rfl (by omega)).mpr ht⟩

/-- Ordinary, with exactly one middle tail. -/
def IsOrdinaryOneTail (ω : MarkedInner) : Prop :=
  ω.IsOrdinary ∧ (ω.HasLowerTail ∧ ¬ ω.HasUpperTail ∨ ¬ ω.HasLowerTail ∧ ω.HasUpperTail)

/-- Ordinary, with no middle tail. -/
def IsOrdinaryNoTail (ω : MarkedInner) : Prop :=
  ω.IsOrdinary ∧ ¬ ω.HasLowerTail ∧ ¬ ω.HasUpperTail

/-- Ordinary, with both middle tails. -/
def IsOrdinaryTwoTail (ω : MarkedInner) : Prop :=
  ω.IsOrdinary ∧ ω.HasLowerTail ∧ ω.HasUpperTail

/-- In phase terms, the one-tail case is \(s<w,\ t=0\) or \(s=w,\ 0<t\). -/
theorem isOrdinaryOneTail_iff_phases {ω : MarkedInner} {s t : ℤ} (h : ω.IsPhases s t) :
    ω.IsOrdinaryOneTail ↔
      ω.IsOrdinary ∧ (s < ω.widthZ ∧ t = 0 ∨ s = ω.widthZ ∧ 0 < t) := by
  have hs := hasLowerTail_iff h
  have ht := hasUpperTail_iff h
  obtain ⟨h1, h2, h3, h4, _, _⟩ := h
  unfold IsOrdinaryOneTail
  rw [hs, ht]
  constructor <;> rintro ⟨ho, hh⟩ <;> refine ⟨ho, ?_⟩ <;> omega

/-- Every positive-width legal mark is mixed or lies in exactly one of the three ordinary
tail classes. -/
theorem positiveWidth_tail_split {ω : MarkedInner} :
    ω.case.IsMixed ∨ ω.IsOrdinaryNoTail ∨ ω.IsOrdinaryOneTail ∨ ω.IsOrdinaryTwoTail := by
  by_cases hm : ω.case.IsMixed
  · exact Or.inl hm
  right
  have ho : ω.IsOrdinary := hm
  unfold IsOrdinaryNoTail IsOrdinaryOneTail IsOrdinaryTwoTail
  by_cases hl : ω.HasLowerTail <;> by_cases hu : ω.HasUpperTail <;> simp [ho, hl, hu]

/-- The four classes are pairwise exclusive. -/
theorem positiveWidth_tail_split_exclusive {ω : MarkedInner} :
    (ω.case.IsMixed → ¬ ω.IsOrdinary) ∧
    (ω.IsOrdinaryNoTail → ¬ ω.IsOrdinaryOneTail ∧ ¬ ω.IsOrdinaryTwoTail) ∧
    (ω.IsOrdinaryOneTail → ¬ ω.IsOrdinaryTwoTail) := by
  refine ⟨fun hm ho => ho hm, ?_, ?_⟩
  · rintro ⟨_, hl, hu⟩
    exact ⟨fun ⟨_, h⟩ => by tauto, fun ⟨_, h, _⟩ => hl h⟩
  · rintro ⟨_, h⟩ ⟨_, hl, hu⟩
    tauto

end MarkedInner

end SkewGluing

namespace SkewRestorationBash

open SkewGluing

/-- The exit obligation of the ordinary one-tail case, as a statement about charts. -/
def RibbonOrdinaryOneTailChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinaryOneTail → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

end SkewRestorationBash
