/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTail
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailCase

/-!
# The no-tail predicate and the tail partition

The tail-free ordinary class `IsOrdinaryNoTail` and the phase form used by
`RibbonOrdinaryNoTail` describe the same legal marks of positive width.  Spans of
Schur-equal connected diagrams agree.
-/

namespace SkewGluing

namespace MarkedInner

/-- An ordinary mark is one in case (a) or (b). -/
theorem isOrdinary_iff_case {ω : MarkedInner} : ω.IsOrdinary ↔ ω.case = .a ∨ ω.case = .b := by
  unfold IsOrdinary AttachCase.IsMixed
  cases h : ω.case <;> simp

/-- On a legal mark of positive width, the tail-free ordinary class is the phase form
\(s=w\), \(t=0\) in case (a) or (b). -/
theorem IsLegalNonempty.isOrdinaryNoTail_iff {ω : MarkedInner} (h : ω.IsLegalNonempty) :
    ω.IsOrdinaryNoTail ↔ (ω.case = .a ∨ ω.case = .b) ∧ ω.IsPhases ω.widthZ 0 := by
  unfold IsOrdinaryNoTail
  rw [isOrdinary_iff_case]
  constructor
  · rintro ⟨ho, hl, hu⟩
    refine ⟨ho, ?_⟩
    obtain ⟨s, t, hph⟩ := h.exists_phases
    have h1 := hasLowerTail_iff hph
    have h2 := hasUpperTail_iff hph
    obtain ⟨a1, a2, a3, a4, _, _⟩ := hph
    have hs : s = ω.widthZ := by
      by_contra hne
      exact hl (h1.mpr (by omega))
    have ht : t = 0 := by
      by_contra hne
      exact hu (h2.mpr (by omega))
    subst hs ht
    exact ⟨a1, a2, a3, a4, by assumption, by assumption⟩
  · rintro ⟨ho, hph⟩
    refine ⟨ho, ?_, ?_⟩
    · rw [hasLowerTail_iff hph]; omega
    · rw [hasUpperTail_iff hph]; omega

end MarkedInner

end SkewGluing

namespace SkewRestorationBash

open SkewGluing

/-- The ribbon no-tail source is exactly the legal ordinary tail-free mark on a ribbon outer. -/
theorem ribbonOrdinaryNoTail_iff {χ : Chart} :
    RibbonOrdinaryNoTail χ ↔
      χ.ω.IsLegalNonempty ∧ χ.ω.IsOrdinaryNoTail ∧ SkewRibbonPeriod.interior χ.D = ∅ := by
  unfold RibbonOrdinaryNoTail
  constructor
  · rintro ⟨h, hc, hp, hI⟩
    exact ⟨h, (h.isOrdinaryNoTail_iff).mpr ⟨hc, hp⟩, hI⟩
  · rintro ⟨h, hn, hI⟩
    obtain ⟨hc, hp⟩ := (h.isOrdinaryNoTail_iff).mp hn
    exact ⟨h, hc, hp, hI⟩

end SkewRestorationBash
