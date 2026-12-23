/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.Compound.Converse
import SkewParityWord.SignedLastEven.Defs
import SkewParityWord.SignedLastEven.Cast
import SkewParityWord.SignedLastEven.Family
import SkewParityWord.SignedLastEven.Dictionary

/-!
# The signed last-even criterion

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), `prop:signed-last-even`: for positive-area sources of common `N` and `r`,
ordinary equality is equivalent to `L_k(B) = L_k(B')` for every `0 ≤ k ≤ N + 1 - r`.

The proof reduces each `k` to the signed word counts of `v E O^k`: the residual sum of
`eq:last-even` is indexed by vacancies and reverse even hops (`SignedLastEven.Dictionary`), and
the linear form of `thm:parity` (`SignedLastEven.Linear`) turns equality of the signed residual
sums into equality of those counts (`signedLastEven_eq_iff`).

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

theorem FlagPair.s_ne_zero (F : FlagPair N r) : F.s ≠ 0 := by
  intro h
  have := F.onesEval_s_pos (m := r) le_rfl
  rw [h, map_zero] at this
  exact lt_irrefl _ this

/-- Equal parity-word characters give equal signs. -/
theorem FlagPair.eps_eq_of_C_eq (F F' : FlagPair N r) (h : ∀ w, F.C w = F'.C w) :
    F.eps = F'.eps := by
  have hs : F.s = F'.s := parity_converse F F' h
  obtain ⟨L, c, hc⟩ := exists_universal_coeffs (N := N)
  have h1 : cmp (ghLam (N := N)) F.stT (groundSt N) = cmp (ghLam (N := N)) F'.stT (groundSt N) := by
    rw [hc, hc]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have := h w
    change c w * (F.C w : Lam) = c w * (F'.C w : Lam)
    rw [this]
  rw [cmp_ghLam, cmp_ghLam, hs] at h1
  have h2 : ((F.eps : Lam) - F'.eps) * F'.s = 0 := by rw [sub_mul]; exact sub_eq_zero.2 h1
  have h3 := (mul_eq_zero.1 h2).resolve_right F'.s_ne_zero
  have : (F.eps : Lam) = F'.eps := sub_eq_zero.1 h3
  exact_mod_cast this

/-- Signed equality of the counts gives equal signs and equal counts. -/
theorem eps_C_eq_of_signed (F F' : FlagPair N r)
    (h : ∀ w, F.eps * (F.C w : ℤ) = F'.eps * (F'.C w : ℤ)) :
    F.eps = F'.eps ∧ ∀ w, F.C w = F'.C w := by
  obtain ⟨w0, hw0⟩ := F.exists_hist
  have hc0 : (0 : ℤ) < (F.C w0 : ℤ) := by exact_mod_cast hw0
  have hc1 : (0 : ℤ) ≤ (F'.C w0 : ℤ) := Nat.cast_nonneg _
  have he : F.eps = F'.eps := by
    have k0 := h w0
    rcases F.eps_eq_one_or with e | e <;> rcases F'.eps_eq_one_or with e' | e'
    · rw [e, e']
    · rw [e, e'] at k0; linarith
    · rw [e, e'] at k0; linarith
    · rw [e, e']
  refine ⟨he, fun w ↦ ?_⟩
  have := h w
  rw [he] at this
  rcases F'.eps_eq_one_or with e | e <;> rw [e] at this
  · simp only [one_mul, Nat.cast_inj] at this; exact_mod_cast this
  · simp only [Int.reduceNeg, neg_mul, one_mul, neg_inj, Nat.cast_inj] at this; exact_mod_cast this

/-- `prop:signed-last-even`. -/
theorem signed_last_even (F F' : FlagPair N r) (hF : 0 < F.area) (hF' : 0 < F'.area) :
    F.s = F'.s ↔ ∀ k, k ≤ N + 1 - r → F.signedLastEven k = F'.signedLastEven k := by
  constructor
  · intro hs k _
    rw [signedLastEven_eq_iff]
    intro v
    have hC := parity_forward F F' hs
    rw [hC, FlagPair.eps_eq_of_C_eq F F' hC]
  · intro hL
    have zero : ∀ (G : FlagPair N r) (v : List Letter) (k : ℕ), N + 1 - r < k →
        G.C (v ++ Letter.E :: List.replicate k Letter.O) = 0 := by
      intro G v k hk
      rw [G.last_even, G.lastEvenSum_eq_residualCount]
      have : G.vac.powersetCard k = ∅ :=
        Finset.powersetCard_eq_empty.2 (lt_of_le_of_lt G.card_vac_le hk)
      simp [FlagPair.residualCount, this]
    have key : ∀ w, F.eps * (F.C w : ℤ) = F'.eps * (F'.C w : ℤ) := by
      intro w
      by_cases hE : Letter.E ∈ w
      · obtain ⟨v, k, rfl⟩ := exists_last_E w hE
        by_cases hk : k ≤ N + 1 - r
        · exact (signedLastEven_eq_iff F F' k).1 (hL k hk) v
        · push Not at hk
          rw [zero F v k hk, zero F' v k hk]
          simp
      · rw [F.C_eq_zero_of_no_E hF w hE, F'.C_eq_zero_of_no_E hF' w hE]
        simp
    exact parity_converse F F' (eps_C_eq_of_signed F F' key).2
end SkewParityWord
