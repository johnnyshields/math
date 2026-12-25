/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.Completion
import SkewExistenceAyb.Grids.CyclicSeparation

/-!
# Completion on a cycle and separation

The paragraph **Completion on a cycle** of `subsec:component-projection`, towards
`prop:two-boxes`: after completion, the reflection `i ↦ ρ - i` puts the two lists in the setting
of `lem:cyclic-separation`.
-/

namespace SkewExistenceAyb

open Finset

/-- **Completion on a cycle.**  `B` has least period `d` on `ZMod d` and is odd about `ρ`, `F` is
nonzero and odd about `ρ - σ`, and the coefficient equation holds on the triples of sum `ρ - σ`
with at most one argument at `ρ`.  Then `F` has a proper nonunit least period `h` dividing `d`
and `ρ`, and off the multiples of `h` the list `B` equals its average over the lifts modulo
`h`. -/
theorem completion_separation {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    (B F : ZMod d → K) (ρ σ : ZMod d) (hB : ∀ i, B (ρ - i) = -B i)
    (hF : ∀ i, F (ρ - σ - i) = -F i) (hF0 : F ≠ 0) (hper : ∀ p, Function.Periodic B p → p = 0)
    (heq : ∀ i j k, i + j + k = ρ - σ → ¬(i = ρ ∧ j = ρ) → ¬(j = ρ ∧ k = ρ) → ¬(i = ρ ∧ k = ρ) →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) :
    ∃ h : ℕ, 1 < h ∧ h < d ∧ h ∣ d ∧ (h : ZMod d) ∣ ρ ∧
      (∀ p, Function.Periodic F p ↔ (h : ZMod d) ∣ p) ∧
      ∀ x, ¬(h : ZMod d) ∣ x → ((d / h : ℕ) : K) * B x = ∑ j ∈ range (d / h), B (x - j * h) := by
  have full := cycle_completion B F ρ σ hB hF heq
  have neg : ∀ x, B (ρ - x) = -B x := hB
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := cyclic_separation (fun x => F (ρ - x))
    (fun x => B (ρ - x)) (ρ + σ) ρ
    (fun x => by
      have := hF (ρ - x)
      rwa [show ρ - σ - (ρ - x) = ρ - (ρ + σ - x) by abel] at this)
    (fun x => by rw [show ρ - (ρ - x) = x by abel, neg x, neg_neg])
    (fun c => hF0 (funext fun y => by
      have := congrFun c (ρ - y)
      rwa [show ρ - (ρ - y) = y by abel] at this))
    (fun i j k hs => full _ _ _ (by
      rw [show ρ - i + (ρ - j) + (ρ - k) = ρ + ρ + ρ - (i + j + k) by abel, hs]
      abel))
    (fun p hp => hper p fun x => by
      have := hp (ρ - x - p)
      dsimp only at this
      rw [show ρ - (ρ - x - p + p) = x by abel,
        show ρ - (ρ - x - p) = x + p by abel] at this
      exact this.symm)
  refine ⟨h, h1, h2, h3, h4, fun p => ?_, fun x hx => ?_⟩
  · rw [← h5 p]
    constructor
    · intro hp x
      change F (ρ - (x + p)) = F (ρ - x)
      have := hp (ρ - (x + p))
      rw [show ρ - (x + p) + p = ρ - x by abel] at this
      exact this.symm
    · intro hp x
      have := hp (ρ - (x + p))
      change F (ρ - (ρ - (x + p) + p)) = F (ρ - (ρ - (x + p))) at this
      rwa [show ρ - (ρ - (x + p) + p) = x by abel,
        show ρ - (ρ - (x + p)) = x + p by abel, eq_comm] at this
  · have off : ¬(h : ZMod d) ∣ ρ - x := fun c => hx (by
      have := dvd_sub h4 c
      rwa [show ρ - (ρ - x) = x by abel] at this)
    have e := h6 (ρ - x) off
    rw [show ρ - (ρ - x) = x by abel] at e
    rw [e]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    abel

end SkewExistenceAyb
