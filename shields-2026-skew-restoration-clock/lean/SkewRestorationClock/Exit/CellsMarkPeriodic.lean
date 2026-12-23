/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsHeadsSplit
import SkewRestorationClock.TerminalNativeDictionary

/-!
# The lower and upper copies of a legal mark carry the same words

Composing a legal nonempty mark with a one-cell outer gives a translate of the inner, whose
first and last band are the first and second band of the composite.  Off the variable
residues both bands read the words of the overlap, so the inner's words at `x` and at `p + x`
agree.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction

/-- Off the holes, the words of a legal nonempty mark at `p + x` equal those at `x` for
`0 ≤ x ≤ w`. -/
theorem cells_mark_periodic {ω : MarkedInner} (h : ω.IsLegalNonempty) {s t : ℤ}
    (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period) {x : ℤ} (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    (x ∉ holesB ω.case s t → Xw ω.E (ω.period + x) = Xw ω.E x) ∧
    (x ∉ holesA ω.case s t → Yw ω.E (ω.period + x) = Yw ω.E x) := by
  have hA := isConnectedSkew_singleton ((0, 0) : ℤ × ℤ)
  have hspan : (span ({(0, 0)} : Diagram) : ℤ) = 1 := by
    simp [span, minContent, maxContent, contents]
  have hE : IsConnectedSkew ω.E := h.1.1.1
  have hspE : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  have h0 := terminal_native_word_nonport h hphase hf hA (j := 0) (x := x) le_rfl
    (by rw [hspan]; norm_num) hx hw
  have h1 := terminal_native_word_nonport h hphase hf hA (j := 1) (x := x) (by norm_num)
    (by rw [hspan]) hx hw
  rw [MarkedInner.compose_singleton'] at h0 h1
  have t0 := SkewRibbonPeriod.CapFrame.words_translate hE (ω.origin {(0, 0)} (0, 0))
    (k := 0 * ω.period + x) (by simpa using hx) (by rw [hspE]; have := h.1.period_pos; simp; omega)
  have t1 := SkewRibbonPeriod.CapFrame.words_translate hE (ω.origin {(0, 0)} (0, 0))
    (k := 1 * ω.period + x) (by have := h.1.period_pos; omega) (by rw [hspE]; omega)
  simp only [one_mul, zero_mul, zero_add] at h0 h1 t0 t1
  exact ⟨fun hh => by rw [← t1.1, h1.1 hh, ← h0.1 hh, t0.1] ,
    fun hh => by rw [← t1.2, h1.2 hh, ← h0.2 hh, t0.2]⟩

end SkewRestorationClock
