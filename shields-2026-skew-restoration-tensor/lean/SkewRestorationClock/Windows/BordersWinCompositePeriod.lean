/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCompositePeriod.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinMatePrivate

/-!
# The word `p`-periodicity of a composite mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

For a mate `PH.cells = translate v (ω ∘ A)` the words at the block `j` are those of the block `0`
(resp. of the last block) except at the two variable slots `s`, `t` of the head phases, which read
the outer bits `(x_j, y_j) = (wordX A j, wordY A j)` (`compose_ports_words`).

* `composite_word_head_eq`: the words at `j p + r`, `r ≤ w`, equal those at `r` when the outer bits
  at `j` equal those at `0`.
* `hF_of_composite`: `∀ k, 1 ≤ k < p`, the words of the mate at `a p + k` are those at `k`, for the
  opening `a` with the outer bits of the block `0`, `(x_a, y_a) = (x_0, y_0)`.
* `hL_of_composite`: the words at `(a + l) p + w - k` hold the same against `N p + w - k` when the
  outer bits at `a + l` and `N = span A` agree.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ}

/-- **The head phases of two blocks of a composite agree when their outer bits do.**  The nonslot
phases repeat (`compose_head_rep`); the two slots read the outer bits (`compose_ports_words`). -/
theorem composite_word_head_eq {ω : MarkedInner} {A : Diagram} {p j₁ j₂ r : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hj₁ : j₁ ≤ span A)
    (hj₂ : j₂ ≤ span A) (hport : wordX A j₁ = wordX A j₂ ∧ wordY A j₁ = wordY A j₂)
    (hr : r ≤ ω.width) :
    wordX (ω.compose A) (j₁ * p + r) = wordX (ω.compose A) (j₂ * p + r) ∧
      wordY (ω.compose A) (j₁ * p + r) = wordY (ω.compose A) (j₂ * p + r) := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hrep1 := compose_head_rep hω hp hf hph hA hj₁ r hr
  have hrep2 := compose_head_rep hω hp hf hph hA hj₂ r hr
  have P1 := compose_ports_words hω hp hph hA (j := j₁) hj₁
  have P2 := compose_ports_words hω hp hph hA (j := j₂) hj₂
  rw [hport.1, hport.2] at P1
  constructor
  · by_cases hs : r ∈ rowSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [rowSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hs
      · subst hs; rw [P1.1, P2.1]
      · subst hs; rw [P1.1, P2.1]
      · rcases hs with rfl | rfl
        · rw [P1.1, P2.1]
        · rw [P1.2, P2.2]
    · rw [hrep1.1 hs, hrep2.1 hs]
  · by_cases hs : r ∈ colSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [colSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hs
      · subst hs; rw [P1.2, P2.2]
      · subst hs; rw [P1.2, P2.2]
      · rcases hs with rfl | rfl
        · rw [P1.1, P2.1]
        · rw [P1.2, P2.2]
    · rw [hrep1.2 hs, hrep2.2 hs]

variable {PH : Profile n} {ω : MarkedInner} {A : Diagram} {p w : ℕ} {v : ℤ × ℤ}

/-- **`hF` for a composite mate**: the words of the mate at `a p + k` are those at `k`,
`1 ≤ k < p`, when the outer bits at the opening `a` are those at the block `0`. -/
theorem hF_of_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : PH.cells = SkewGluing.translate v (ω.compose A)) (hwid : ω.width = w) {a : ℕ}
    (ha : a < span A) (hport : wordX A a = wordX A 0 ∧ wordY A a = wordY A 0) :
    ∀ k, 1 ≤ k → k < p → wordX PH.cells (a * p + k) = wordX PH.cells k ∧
      wordY PH.cells (a * p + k) = wordY PH.cells k := by
  intro k h1 h2
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  by_cases hk : k ≤ w
  · have hle : a * p + k ≤ span (ω.compose A) := by
      have : a * p ≤ span A * p := Nat.mul_le_mul_right p ha.le
      omega
    have hle' : k ≤ span (ω.compose A) := by omega
    have e := composite_word_head_eq (j₁ := a) (j₂ := 0) (r := k) hω hp hf hA ha.le (Nat.zero_le _)
      hport (by omega)
    rw [zero_mul, zero_add] at e
    rw [hcells, wordX_translate hC v hle, wordY_translate hC v hle, wordX_translate hC v hle',
      wordY_translate hC v hle']
    exact e
  · have a1 := mate_private_words hω hp hf hA hcells hwid ha k (by omega) h2
    have a0 := mate_private_words hω hp hf hA hcells hwid (i := 0) (v := v) (by omega) k
      (by omega) h2
    rw [zero_mul, zero_add] at a0
    exact ⟨a1.1.trans a0.1.symm, a1.2.trans a0.2.symm⟩

/-- **`hL` for a composite mate**: the words at `(a + l) p + w - k` are those at `N p + w - k`
(`N = span A`), `1 ≤ k < p`, when the outer bits at `a + l` are those at the last block. -/
theorem hL_of_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : PH.cells = SkewGluing.translate v (ω.compose A)) (hwid : ω.width = w) {a l : ℕ}
    (hal : a + l ≤ span A) (hal1 : 1 ≤ a + l)
    (hport : wordX A (a + l) = wordX A (span A) ∧ wordY A (a + l) = wordY A (span A)) :
    ∀ k, 1 ≤ k → k < p →
      wordX PH.cells ((a + l) * p + w - k) = wordX PH.cells (span A * p + w - k) ∧
        wordY PH.cells ((a + l) * p + w - k) = wordY PH.cells (span A * p + w - k) := by
  intro k h1 h2
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  by_cases hk : k ≤ w
  · have e := composite_word_head_eq (j₁ := a + l) (j₂ := span A) (r := w - k) hω hp hf hA hal
      le_rfl hport (by omega)
    have hle1 : (a + l) * p + (w - k) ≤ span (ω.compose A) := by
      have : (a + l) * p ≤ span A * p := Nat.mul_le_mul_right p hal
      omega
    have hle2 : span A * p + (w - k) ≤ span (ω.compose A) := by omega
    have e1 : (a + l) * p + w - k = (a + l) * p + (w - k) := by omega
    have e2 : span A * p + w - k = span A * p + (w - k) := by omega
    rw [e1, e2, hcells, wordX_translate hC v hle1, wordY_translate hC v hle1,
      wordX_translate hC v hle2, wordY_translate hC v hle2]
    exact e
  · obtain ⟨c, hc⟩ : ∃ c, a + l = c + 1 := ⟨a + l - 1, by omega⟩
    obtain ⟨N', hN'⟩ : ∃ N', span A = N' + 1 := ⟨span A - 1, by
      have := Nat.pos_of_ne_zero (fun h => by omega : span A ≠ 0)
      omega⟩
    have e1 : (a + l) * p + w - k = c * p + (p + w - k) := by
      rw [hc, Nat.add_mul, one_mul]; omega
    have e2 : span A * p + w - k = N' * p + (p + w - k) := by
      rw [hN', Nat.add_mul, one_mul]; omega
    have a1 := mate_private_words hω hp hf hA hcells hwid (i := c) (by omega) (p + w - k)
      (by omega) (by omega)
    have a2 := mate_private_words hω hp hf hA hcells hwid (i := N') (by omega) (p + w - k)
      (by omega) (by omega)
    rw [e1, e2]
    exact ⟨a1.1.trans a2.1.symm, a1.2.trans a2.2.symm⟩

end SkewRestorationClock.Windows
