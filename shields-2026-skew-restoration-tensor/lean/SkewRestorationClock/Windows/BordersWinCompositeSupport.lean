/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCompositeSupport.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinPairPeriod

/-!
# The support inclusion of a one-cell component of a composite mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, `lem:admit-test`): the support of the words at the head phases of the closing block
of a component is contained in that of its opening block (`Cell.TerminalInInitial`).

The support of the label `X` is `1 - X`, that of `Y` is `Y` (`Words.support`).  At the two variable
slots of a block the words read the outer bits `(x_j, y_j)` (`compose_ports_words`), with supports
`1 - x_j` and `y_j`; the other head phases repeat (`compose_head_rep`).

* `composite_head_support_incl`: `support (j + 1 block) = 1 → support (j block) = 1` at every head
  phase `r ≤ w`, provided `x_{j+1} = 0 → x_j = 0` and `y_{j+1} = 1 → y_j = 1`.
* `hT_of_composite`: the hypothesis `hT` of `terminalInInitial_of_mate_words` for the mate
  `translate v (ω ∘ A)`, the component starting at `a p`.
* `pairMate_hT`: the components `[6, 11]` and `[12, 17]` of the `N = 20` mate.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- **The support inclusion at the head phases of consecutive blocks of a composite.** -/
theorem composite_head_support_incl {ω : MarkedInner} {A : Diagram} {p j r : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hj : j + 1 ≤ span A)
    (hx : wordX A (j + 1) = 0 → wordX A j = 0) (hy : wordY A (j + 1) = 1 → wordY A j = 1)
    (hr : r ≤ ω.width) (ℓ : Label) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ ((j + 1) * p + r) = 1 →
      support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ (j * p + r) = 1 := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hrep1 := compose_head_rep hω hp hf hph hA (by omega : j ≤ span A) r hr
  have hrep2 := compose_head_rep hω hp hf hph hA hj r hr
  have P1 := compose_ports_words hω hp hph hA (j := j) (by omega)
  have P2 := compose_ports_words hω hp hph hA (j := j + 1) hj
  have b1 := (closedWord_wordX_wordY hA).binary_le (k := j) (by omega)
  have b2 := (closedWord_wordX_wordY hA).binary_le (k := j + 1) hj
  cases ℓ
  · simp only [support]
    by_cases hs : r ∈ rowSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [rowSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hs
      · subst hs; rw [P2.1, P1.1]; omega
      · subst hs; rw [P2.1, P1.1]; omega
      · rcases hs with rfl | rfl
        · rw [P2.1, P1.1]; omega
        · rw [P2.2, P1.2]; omega
    · rw [hrep1.1 hs, hrep2.1 hs]; exact id
  · simp only [support]
    by_cases hs : r ∈ colSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [colSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hs
      · subst hs; rw [P2.2, P1.2]; omega
      · subst hs; rw [P2.2, P1.2]; omega
      · rcases hs with rfl | rfl
        · rw [P2.1, P1.1]; omega
        · rw [P2.2, P1.2]; omega
    · rw [hrep1.2 hs, hrep2.2 hs]; exact id

variable {n : ℕ} {PH : Profile n} {ω : MarkedInner} {A : Diagram} {p w : ℕ} {v : ℤ × ℤ}

/-- **`hT` for a composite mate** (the support inclusion of `terminalInInitial_of_mate_words`): the
component of the opening `a p`, closing block `a + 1`, when the outer bits at `a + 1` have their
supports `(1 - x, y)` contained in those at `a`. -/
theorem hT_of_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : PH.cells = SkewGluing.translate v (ω.compose A)) (hwid : ω.width = w) {a : ℕ}
    (ha : a + 1 ≤ span A) (hx : wordX A (a + 1) = 0 → wordX A a = 0)
    (hy : wordY A (a + 1) = 1 → wordY A a = 1) :
    ∀ (ℓ : Label) r, r ≤ w →
      support (wordX PH.cells) (wordY PH.cells) ℓ (a * p + (p + r)) = 1 →
        support (wordX PH.cells) (wordY PH.cells) ℓ (a * p + r) = 1 := by
  intro ℓ r hr
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hle2 : (a + 1) * p + r ≤ span (ω.compose A) := by
    have : (a + 1) * p ≤ span A * p := Nat.mul_le_mul_right p ha
    omega
  have hle1 : a * p + r ≤ span (ω.compose A) := by
    have : (a + 1) * p = a * p + p := by ring
    omega
  have e : a * p + (p + r) = (a + 1) * p + r := by ring
  have := composite_head_support_incl (j := a) (r := r) hω hp hf hA ha hx hy (by omega) ℓ
  rw [e, hcells]
  cases ℓ
  · simp only [support] at this ⊢
    rw [wordX_translate hC v hle2, wordX_translate hC v hle1]; exact this
  · simp only [support] at this ⊢
    rw [wordY_translate hC v hle2, wordY_translate hC v hle1]; exact this

/-- **`hT` at the components of the `N = 20` mate**: `[6, 11]` (`a = 2`) and `[12, 17]` (`a = 4`). -/
theorem pairMate_hT {a : ℕ} (ha : a = 2 ∨ a = 4) :
    ∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (a * 3 + (3 + r)) = 1 →
        support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (a * 3 + r) = 1 := by
  have hcells : pairMate.cells = SkewGluing.translate (0, 0) (pairMark'.compose matOuter) := by
    rw [translate_zero_diagram]; exact pairMate_cells
  refine hT_of_composite pairMark'_legal pairMark'_period (by norm_num) matOuter_connected hcells
    pairMark'_width (a := a) (by rw [matOuter_span]; omega) ?_ ?_
  · rcases ha with rfl | rfl <;> decide +kernel
  · rcases ha with rfl | rfl <;> decide +kernel

end SkewRestorationClock.Windows
