/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/HsmallLayout.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.FreeCutsInputs
import SkewRestorationClock.Grid.PrivateReturn

/-!
# The layout input of the free head cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Apply the bounded crossing assertion of `lem:paired` with `d = p` to
obtain the free cuts", together with the corner transport statement that the components of span at
least `p` are the large ones, on the intervals `[a p, (a + l) p + w]`.

`LargeExtremes Q large p w` says that a nonzero entry of `Q` of reach at least `p` lies inside a
large interval.  `hsmall_of_largeExtremes`: then a boundary of a free head (`i p` or `i p + w + 1`
with `i` in no large interval, `covered i` false) is crossed by no nonzero entry of reach at least
`p`, which is `hsmall` of `isCut_of_free_head`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ}

/-- A nonzero entry of reach at least `p` lies inside a large interval. -/
def LargeExtremes (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (large : ℕ → ℕ → Prop)
    (p w : ℕ) : Prop :=
  ∀ a₀ b₀ : Fin (m + 1), Q a₀ b₀ ≠ 0 → p ≤ (b₀ : ℕ) - (a₀ : ℕ) →
    ∃ a l, large a l ∧ a * p ≤ (a₀ : ℕ) ∧ (b₀ : ℕ) ≤ (a + l) * p + w

/-- **`hsmall` at the start `i p` of a free head.** -/
theorem hsmall_start {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {large : ℕ → ℕ → Prop}
    {p w : ℕ} (hp : 0 < p) (hw : w < p) (hlay : LargeExtremes Q large p w) {i : ℕ}
    (hfree : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i * p → i * p ≤ (b : ℕ) → Q a b ≠ 0 →
      (b : ℕ) - (a : ℕ) < p := by
  intro a b ha hb hne
  by_contra hno
  obtain ⟨a', l, hl, h1, h2⟩ := hlay a b hne (not_lt.1 hno)
  apply hfree
  refine ⟨a', l, hl, ?_, ?_⟩
  · by_contra h
    have : (i + 1) * p ≤ a' * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  · by_contra h
    have : (a' + l + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega

/-- **`hsmall` at the end `i p + w + 1` of a free head** (`w < p`). -/
theorem hsmall_end {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {large : ℕ → ℕ → Prop}
    {p w : ℕ} (hp : 0 < p) (hw : w < p) (hlay : LargeExtremes Q large p w) {i : ℕ}
    (hfree : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i * p + w + 1 → i * p + w + 1 ≤ (b : ℕ) → Q a b ≠ 0 →
      (b : ℕ) - (a : ℕ) < p := by
  intro a b ha hb hne
  by_contra hno
  obtain ⟨a', l, hl, h1, h2⟩ := hlay a b hne (not_lt.1 hno)
  apply hfree
  refine ⟨a', l, hl, ?_, ?_⟩
  · by_contra h
    have : (i + 1) * p ≤ a' * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  · by_contra h
    have : (a' + l) * p + p ≤ i * p := by
      have := Nat.mul_le_mul_right p (show a' + l + 1 ≤ i by omega)
      rw [Nat.add_mul] at this
      omega
    omega

end SkewRestorationClock.Grid
