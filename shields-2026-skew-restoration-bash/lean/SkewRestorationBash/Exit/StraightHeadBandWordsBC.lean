/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Complete closed band words, cases (b) and (c)

The ordinary case (a), the mixed case (d) and EMPTY are in `TerminalNativeDictionary`.  Here
are the two remaining cases, with no hypothesis on the two coarse bits: on the closed band
`[jp, jp + w]` every flag of the composite is the mark's own flag except at the two variable
slots, where it reads the outer's coarse bits `Xw A j`, `Yw A j` through the legal compiler
(`a27geometry:head-table`, the complete table without the equal-bits restriction).
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- Complete closed band words of a vertical ordinary mark, case (b). -/
theorem terminal_vertical_native_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hb : ω.case = .b) {s t : ℤ} (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    Xw (ω.compose A) (j * ω.period + x) =
      (if x = t then 1 - Yw A j else Xw ω.W x) ∧
    Yw (ω.compose A) (j * ω.period + x) =
      (if x = s then 1 - Xw A j else Yw ω.W x) := by
  have hp := h.ports_b hA hb hphase j hj hjm
  simp only [hb, portDecode, Prod.mk.injEq] at hp
  have hn := terminal_native_word_nonport h hphase hf hA hj hjm hx hw
  constructor
  · by_cases ht : x = t
    · subst x
      rw [ite_eq_left rfl]
      have := hp.2
      omega
    · rw [ite_eq_right ht]
      exact hn.1 (by simp [hb, holesB, ht])
  · by_cases hs : x = s
    · subst x
      rw [ite_eq_left rfl]
      have := hp.1
      omega
    · rw [ite_eq_right hs]
      exact hn.2 (by simp [hb, holesA, hs])

/-- Complete closed band words of a mixed mark, case (c). -/
theorem terminal_mixed_c_native_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hc : ω.case = .c) {s t : ℤ} (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    Xw (ω.compose A) (j * ω.period + x) =
      (if x = s then Xw A j else if x = t then 1 - Yw A j else Xw ω.W x) ∧
    Yw (ω.compose A) (j * ω.period + x) = Yw ω.W x := by
  have hp := h.ports_c hA hc hphase j hj hjm
  simp only [hc, portDecode, Prod.mk.injEq] at hp
  have hn := terminal_native_word_nonport h hphase hf hA hj hjm hx hw
  refine ⟨?_, hn.2 (by simp [hc, holesA])⟩
  by_cases hs : x = s
  · subst x
    rw [ite_eq_left rfl]
    exact hp.1
  · rw [ite_eq_right hs]
    by_cases ht : x = t
    · subst x
      rw [ite_eq_left rfl]
      have := hp.2
      omega
    · rw [ite_eq_right ht]
      exact hn.1 (by simp [hc, holesB, hs, ht])
