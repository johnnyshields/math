/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Crossing
import SkewExistenceAyb.Placements.CellShiftedMain

/-!
# The growth of the shifted lists, and `eq:hole-force` with no growth hypothesis

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at displacement `H = N - n`.

* `hlists_grow`: a translation preserving the shifted lists below a grade exceeds it, and one
  preserving all of them is zero.
* `cross_at_delay`: `eq:hole-force` for cells in a domain at a minimal delay.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

variable {N g q M d H n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- **The growth of the shifted lists.** -/
theorem hlists_grow (E : Setting h H g q M d Φ B₀) :
    (∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (hlist H Φ v) x) → n < x.val) ∧
    ∀ x : ZMod g, (∀ v < g, Function.Periodic (hlist H Φ v) x) → x = 0 := by
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd E.g0 E.chain.dvd)
  obtain ⟨Ψ, off, -, CΨ, r⟩ := exists_reflected E.lists E.chain E.two_le E.dvdN
  have Ψ0 : Ψ H 0 = 0 := by
    have o := r H Hg 0
    rw [sub_self, sub_zero] at o
    exact CharZero.eq_neg_self_iff.1 o
  refine shifted_grow CΨ fun v _ s => ?_
  unfold hlist
  split_ifs with c
  · rw [c.1, c.2, zero_add, sub_self, Ψ0]
  refine (off v _ ?_).symm
  by_cases e : v = H
  · refine Or.inr fun c' => c ⟨e, ?_⟩
    rwa [e, add_sub_cancel_right] at c'
  · exact Or.inl e

/-- **`eq:hole-force` for cells in a domain** at a minimal delay `n`, at any displacement. -/
theorem cross_at_delay (E : Setting h H g q M d Φ B₀) {a l k k₀ κ κ₀ : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hk : k + 1 < M) (hk₀ : k₀ + 1 < M) (hκ : κ * g + a = k * g) (hκ₀ : κ₀ * g + a = k₀ * g)
    (P : ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ (hsq E k) (hsq E (k + 1)))
    (P₀ : ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ₀ (hsq E k₀) (hsq E (k₀ + 1)))
    (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ m < M, ∀ z, 0 < z → z < g → hsq E m z z ≠ hsq E 0 z z →
      ∀ v < n, Function.Periodic (hlist H Φ v) (z : ZMod g)) :
    ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      (domBoard S).ent ((κ * g + I : ℕ) : ℤ) (κ * g + J : ℕ)
        = (domBoard S).ent ((κ₀ * g + I : ℕ) : ℤ) (κ₀ * g + J : ℕ) :=
  hcross_cells E S words hk hk₀ hκ hκ₀ P P₀ n0 ng ((hlists_grow E).1 n n0 ng) minimal

end SkewExistenceAyb.WideCross
