/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapGlobal.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapAlt

/-!
# The starts of the initial window against a neutral window, on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`).

`capStarts_global`: for a board `e` with cuts at the ends of the windows `[0, w]` and `[a₀, a₀ + w]`, the
column `0` not selected, the head board of the window `a₀` an allowed alternative of the head board of the
window `0` (`Alt`), and no initial signature of span above `σ` at the window `a₀`, the starts of a prime
color of span `σ` in `[0, w]` are the starts at `a₀ + y` except at `y = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

open Classical in
/-- **The initial window against a neutral window.** -/
theorem capStarts_global {m w a₀ σ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s : Lambda} (hs : Prime s)
    (hCS : ColorSpan s σ) (hw0 : 0 + (w + 1) ≤ m + 1) (hwa : a₀ + (w + 1) ≤ m + 1)
    (hb01 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < 0 → ((e c : Fin (m + 1)) : ℕ) < 0)
    (hb02 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < 0 + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < 0 + (w + 1))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a₀ → ((e c : Fin (m + 1)) : ℕ) < a₀)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a₀ + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a₀ + (w + 1))
    (h0C : (0 : Fin (m + 1)) ∉ C)
    (halt : ∃ a, Alt (boardFlags (headBoard e hweak hw0 hb01 hb02))
      (boardFlags (headBoard e hweak hwa hb1 hb2)) a)
    (hmax : ∀ d', σ < d' → d' ≤ w → ¬ ReadSig L a₀ d') :
    ∀ y, y ≤ w → (y ∈ startsColor e s ↔ (y ≠ 0 ∧ a₀ + y ∈ startsColor e s)) := by
  obtain ⟨a, halt⟩ := halt
  have hwin0 := hwin_of_balanced hweak hb01 hb02
  have hwina := hwin_of_balanced hweak hb1 hb2
  have h0I : (0 : Fin (w + 1)) ∉
      (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C) := by
    intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h0C (by simpa [winEmb] using h)
  have key := capStarts_window_boards (eI := winPair hw0 e hwin0) (eN := winPair hwa e hwina)
    (winPair_mono hw0 he hwin0) (winPair_weak hweak hw0 hwin0) (winPair_mono hwa he hwina)
    (winPair_weak hweak hwa hwina) hs hCS halt h0I
    (first_component_le he hweak hL hwa hb1 hb2 hmax)
  intro y hy
  have h1 := startsColor_window (hw := hw0) hwin0 hb01 hb02 s y
  have h2 := startsColor_window (hw := hwa) hwina hb1 hb2 s (a₀ + y)
  have e1 : y ∈ startsColor e s ↔ y ∈ startsColor (winPair hw0 e hwin0) s := by
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := h1.mp ⟨h, by omega, by omega⟩
      simpa [show z = y by omega] using hz
    · intro h
      exact (h1.mpr ⟨y, h, by simp⟩).1
  have e2 : a₀ + y ∈ startsColor e s ↔ y ∈ startsColor (winPair hwa e hwina) s := by
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := h2.mp ⟨h, by omega, by omega⟩
      simpa [show z = y by omega] using hz
    · intro h
      exact (h2.mpr ⟨y, h, rfl⟩).1
  rw [e1, e2]
  exact key y hy

end SkewRestorationClock.Operators
