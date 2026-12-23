/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ComponentWindows.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Compensation.Comp2CoveredWords

/-!
# The two end windows and the sandwich of a component, from the words of the mate

`lem:windows`, `lem:private-return`, `lem:admit-test`: a positive component `[d, b]` of the flags
of the mate's profile `P` has the words of `P` on the whole interval (`trailing_window_words`), so
the three properties of the component that `CoveredHeadAt'` asks for are statements about the
words of `P` at the positions of the interval.

* `isConnectedSkew_compProfile`: the diagram of a positive component is connected.
* `windowsAgree_of_mate_words`: `WindowsAgree p (compProfile h).cells P.cells` from the words of `P`
  at `d + k` and `b - k` against those at `k` and `span P - k`, for `1 ≤ k < p`.
* `terminalInInitial_of_mate_words`: `Cell.TerminalInInitial p w (compProfile h).cells` from the
  support inclusion of the words of `P` on the window `[d, d + p + w]`.
* `coveredHeadAt_of_mate_words`: `CoveredHeadAt' P.cells p w j` for every head `j ∈ [a, a + 1]` of a
  one-cell component (`b - a p = p + w`), from those word conditions alone.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows

variable {n : ℕ}

/-- **The diagram of a positive component is connected.** -/
theorem isConnectedSkew_compProfile {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    IsConnectedSkew (compProfile h).cells :=
  Profile.isConnectedSkew_cells (compProfile h)

/-- **`WindowsAgree` of a component from the words of the mate**: the first window of `[d, b]`
agrees with that of `P` when the words of `P` at `d + k` are those at `k`, and the last when the
words at `b - k` are those at `span P - k`, for `1 ≤ k < p`. -/
theorem windowsAgree_of_mate_words (P : Profile n) {d b p : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hp : p ≤ b - d) (hpP : p ≤ Prof.span P)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k)) :
    WindowsAgree p (compProfile h).cells P.cells := by
  have hY := isConnectedSkew_compProfile h
  have hP := Profile.isConnectedSkew_cells P
  have hsY : span (compProfile h).cells = b - d := by
    rw [Prof.span_cells]; exact span_compProfile (h := h)
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  have hbd := h.1
  refine ⟨?_, ?_⟩
  · refine firstWindow_eq_translate_of_words hY hP (by omega) (by omega) (fun k hk1 hk2 => ?_)
    have t := trailing_window_words P h (j := k) (by omega)
    rw [← t.1, ← t.2]
    exact hF k hk1 hk2
  · refine lastWindowP_agree_of_rotate hY.2.1 hP.2.1 ?_
    refine firstWindow_eq_translate_of_words (isConnectedSkew_rotate hY) (isConnectedSkew_rotate hP)
      (by rw [span_rotate]; omega) (by rw [span_rotate]; omega) (fun k hk1 hk2 => ?_)
    rw [wordX_rotate hY (by omega), wordY_rotate hY (by omega), wordX_rotate hP (by omega),
      wordY_rotate hP (by omega), hsY, hsP]
    have t1 := trailing_window_words P h (j := b - d - k) (by omega)
    have e : d + (b - d - k) = b - k := by omega
    rw [e] at t1
    have l := hL k hk1 hk2
    rw [← t1.1, ← t1.2]
    exact ⟨l.2, l.1⟩

/-- **`Cell.TerminalInInitial` of a component from the words of the mate**: the support inclusion
of `lem:admit-test` for the component is the inclusion of the words of `P` at `d + p + r` in those
at `d + r`, `r ≤ w`. -/
theorem terminalInInitial_of_mate_words (P : Profile n) {d b p w : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hb : p + w ≤ b - d)
    (hT : ∀ (ℓ : Label) r, r ≤ w →
      support (wordX P.cells) (wordY P.cells) ℓ (d + (p + r)) = 1 →
        support (wordX P.cells) (wordY P.cells) ℓ (d + r) = 1) :
    Cell.TerminalInInitial p w (compProfile h).cells := by
  intro ℓ r hr h1
  have t1 := trailing_window_words P h (j := p + r) (by omega)
  have t0 := trailing_window_words P h (j := r) (by omega)
  have := hT ℓ r hr (by
    cases ℓ
    · simp only [support] at h1 ⊢; rw [t1.1]; exact h1
    · simp only [support] at h1 ⊢; rw [t1.2]; exact h1)
  cases ℓ
  · simp only [support] at this ⊢; rw [← t0.1]; exact this
  · simp only [support] at this ⊢; rw [← t0.2]; exact this

/-- **`CoveredHeadAt'` at both heads of a one-cell component, from the words of the mate.** -/
theorem coveredHeadAt_of_mate_words (P : Profile n) {a p w b : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = 1 * p + w)
    (hpP : p ≤ Prof.span P)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (a * p + k) = wordX P.cells k ∧ wordY P.cells (a * p + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))
    (hT : ∀ (ℓ : Label) r, r ≤ w →
      support (wordX P.cells) (wordY P.cells) ℓ (a * p + (p + r)) = 1 →
        support (wordX P.cells) (wordY P.cells) ℓ (a * p + r) = 1)
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + 1) :
    CoveredHeadAt' P.cells p w j :=
  coveredHeadAt_of_component P h hb le_rfl (isConnectedSkew_compProfile h)
    (ySandwich_of_admission (terminalInInitial_of_mate_words P h (by omega) hT))
    (windowsAgree_of_mate_words P h (by omega) hpP hF hL) haj hjl

end SkewRestorationClock.Ribbon
