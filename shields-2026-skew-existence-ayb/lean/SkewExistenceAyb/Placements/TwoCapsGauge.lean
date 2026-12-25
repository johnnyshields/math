/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CapInstance.Border
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-! # The positive-center cap gauge

The profile is only read at actual positive rows.  The opening term is the actual
parent entry at the opening, not a value prescribed on the proper zero axis.
-/

namespace SkewExistenceAyb.Placements.TwoCapsGauge

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N A L η : ℕ} {F G D D' : Diagram} {h : Coequal F G N}

/-- The leading parent term is read from the actual measured profile, provided
the opening lies in its physical window. No zero-axis value is substituted. -/
theorem actual_parent_leading {t b c d a : ℕ} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) (hb : 0 < b) (hab : a < b)
    (ha : 0 < A) (window : A < t + b) (fit : A + (c-a) ≤ N) :
    h.turn.rx A (A + (c-a)) = f 0 A := by
  have H := C.lists 0 hb A ha window (by omega) (by omega)
    (by intro bad; omega) (by omega)
  simpa only [Coequal.rx, Nat.add_zero, Nat.sub_zero] using H

/-- Every parent and interior entry appearing in the opening test has a positive
row and a column strictly inside the actual parent span. -/
theorem opening_positions (M : Matched (D := D) (D' := D') h A L)
    {w : ℕ} (fit : w + η < L) :
    0 < A ∧ A + η < N ∧
    (∀ i ≤ w, 0 < A + w ∧ A + η + i < N) ∧
    (∀ i < w, 0 < w - i ∧ η < N) := by
  have ha := M.left.one_le
  have hN : A + L < N := h.span_left ▸ M.left.lt_span
  constructor
  · omega
  constructor
  · omega
  constructor
  · intro i hi
    omega
  · intro i hi
    omega

/-- The interior formula of `eq:cap-gauge`, using only the actual entries needed
by this particular test. -/
theorem interior (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) (f : ℕ → ℕ → HField) {z w : ℕ}
    (hz : 0 < z) (fit : z + w + η < L)
    (left : ∀ i ≤ w, h.rx (A + z + w) (A + z + η + i) = f (w-i) (A+z+w))
    (right : ∀ i ≤ w, h.rx (z+w-i) (z+η) = f (w-i) (z+w-i)) :
    ∑ i ∈ Finset.range (w+1), coeff i (M.left.nu h.left) *
      (f (w-i) (A+z+w) - f (w-i) (z+w-i)) = 0 := by
  have H := M.kernel_conjugation reach hz fit
  convert H using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ w := by simpa using hi
  rw [left i hi', right i hi']
  
/-- At the opening, the last summand uses the real parent entry at `(A,A+η)`.
The other profile readings are at strictly positive rows. -/
theorem opening (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) (f : ℕ → ℕ → HField) {w : ℕ}
    (_hw : 0 < w) (fit : w + η < L)
    (left : ∀ i ≤ w, h.rx (A+w) (A+η+i) = f (w-i) (A+w))
    (right : ∀ i < w, h.rx (w-i) η = f (w-i) (w-i))
    (parent : h.rx A (A+η) = f 0 A) :
    (∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) *
      (f (w-i) (A+w) - f (w-i) (w-i))) +
      coeff w (M.left.nu h.left) * (f 0 (A+w) - f 0 A) = 0 := by
  have H := M.kernel_conjugation_center reach fit
  rw [Finset.sum_range_succ] at H
  simp only [left w le_rfl, Nat.sub_self, parent] at H
  have HL : ∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) * h.rx (A+w) (A+η+i)
      = ∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) * f (w-i) (A+w) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [left i (by have := Finset.mem_range.mp hi; omega)]
  have HR : ∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) * h.rx (w-i) η
      = ∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) * f (w-i) (w-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [right i (Finset.mem_range.mp hi)]
  rw [HL, HR] at H
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  linear_combination H

/-- Once the opening is on the leading phase, the border term has the paper's
`B₀` value. This equality concerns the actual parent entry, not the axis. -/
theorem opening_with_B0 (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) (f : ℕ → ℕ → HField) {w : ℕ}
    (hw : 0 < w) (fit : w + η < L)
    (left : ∀ i ≤ w, h.rx (A+w) (A+η+i) = f (w-i) (A+w))
    (right : ∀ i < w, h.rx (w-i) η = f (w-i) (w-i))
    (parent : h.rx A (A+η) = f 0 A) (phase : f 0 A = f 0 0) :
    (∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) *
      (f (w-i) (A+w) - f (w-i) (w-i))) +
      coeff w (M.left.nu h.left) * (f 0 (A+w) - f 0 0) = 0 := by
  simpa only [phase] using opening M reach f hw fit left right parent

/-- The opening correction with `B₀` read in the actual measured window.
The equalities for the remaining summands are exactly the physical profile
readings needed for this test, including any exceptional-grade exclusions. -/
theorem measured_opening_with_B0 {t b c d a : ℕ}
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A L)
    (reach : h.turn.ReachLE (c-a)) {w : ℕ}
    (hb : 0 < b) (hab : a < b) (window : A < t+b)
    (hw : 0 < w) (fit : w + (c-a) < L)
    (left : ∀ i ≤ w, h.turn.rx (A+w) (A+(c-a)+i) = f (w-i) (A+w))
    (right : ∀ i < w, h.turn.rx (w-i) (c-a) = f (w-i) ((w-i : ℕ) : ZMod b))
    (phase : f 0 A = f 0 0) :
    (∑ i ∈ Finset.range w, coeff i (M.left.nu h.turn.left) *
      (f (w-i) (A+w) - f (w-i) ((w-i : ℕ) : ZMod b))) +
      coeff w (M.left.nu h.turn.left) * (f 0 (A+w) - f 0 0) = 0 := by
  have pos := opening_positions M fit
  have parent := actual_parent_leading f C hb hab pos.1 window (by omega)
  have left' : ∀ i ≤ w, h.turn.rx (A+w) (A+(c-a)+i) =
      f (w-i) ((A+w : ℕ) : ZMod b) := by
    intro i hi
    simpa only [Nat.cast_add] using left i hi
  have phase' : f 0 (A : ZMod b) = f 0 ((0 : ℕ) : ZMod b) := by simpa using phase
  have result := opening_with_B0 M reach (fun v i => f v i) hw fit left' right parent phase'
  simpa only [Nat.cast_add, Nat.cast_zero] using result

/-- One opening test kills the first possible gauge coefficient if its leading
level moves and the remaining grade-`w` terms cancel. This is the local
calibration step, not the global existence of a suitable test. -/
theorem opening_first_moved (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) (f : ℕ → ℕ → HField) {w : ℕ}
    (hw : 0 < w) (fit : w + η < L)
    (left : ∀ i ≤ w, h.rx (A+w) (A+η+i) = f (w-i) (A+w))
    (right : ∀ i < w, h.rx (w-i) η = f (w-i) (w-i))
    (parent : h.rx A (A+η) = f 0 A)
    (lower : ∀ i, 0 < i → i < w → coeff i (M.left.nu h.left) = 0)
    (grade : f w (A+w) = f w w)
    (moved : f 0 (A+w) ≠ f 0 A) :
    coeff w (M.left.nu h.left) = 0 := by
  have H := opening M reach f hw fit left right parent
  have zeros : (∑ i ∈ Finset.range w, coeff i (M.left.nu h.left) *
      (f (w-i) (A+w) - f (w-i) (w-i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hiw := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst i
      simp [grade]
    · rw [lower i (by omega) hiw, zero_mul]
  rw [zeros, zero_add] at H
  exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr moved)

end SkewExistenceAyb.Placements.TwoCapsGauge
