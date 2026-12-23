/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The depth bound and the available shifts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `eq:depth`) and «Individual entries and the smaller pitch» (`sec:individual`,
the subsection «The available shifts»).

The data are the pitch `p`, the width `w`, the greatest upper reaches `h` and `b`, the period `q`
of the blue input list (`lem:leading`: `q ∣ p`, `h ≡ w mod q`, `b ≤ q - 2`), and the active
positive row shifts `n` (`θ_n ≠ 0`, `q ∣ n`, `h + n < p`).  With the chosen active shift `x` and
`ℓ = h + x`,

`L₁ = min {p - 1, p - 1 - h + b, p + w + 2 - 2q + b, p + w + 1 - ℓ + b}`  (`eq:depth`)

is `depthBound`.  The available shifts are the active shifts `n ≤ L₁`.

* `depthBound_head`: in the head case (`x` active with `x + h ≤ w`) every active shift is at most
  `L₁`: the first two bounds pay every active shift, the third pays `p - q`, the fourth is at
  least `p + 1`.
* `available_eq_active`: if every active shift is at most `L₁`, the available shifts are the active
  shifts, so the available shifts generate whatever the active shifts generate.
* `private_third_bound`, `private_fourth_bound`: the third and fourth bounds pay the greatest
  active shift `x' = p + w - h - x` in the private case when `x ≥ 2q`, respectively always.

Everything is stated over `ℤ`, with the exact hypotheses each step uses.

Sorry-free.
-/

namespace SkewRestorationClock

/-- **`eq:depth`.**  The depth bound `L₁ = min {p - 1, p - 1 - h + b, p + w + 2 - 2q + b,
p + w + 1 - ℓ + b}`. -/
def depthBound (p q w h b ℓ : ℤ) : ℤ :=
  min (min (p - 1) (p - 1 - h + b)) (min (p + w + 2 - 2 * q + b) (p + w + 1 - ℓ + b))

theorem le_depthBound {p q w h b ℓ n : ℤ} (h1 : n ≤ p - 1) (h2 : n ≤ p - 1 - h + b)
    (h3 : n ≤ p + w + 2 - 2 * q + b) (h4 : n ≤ p + w + 1 - ℓ + b) :
    n ≤ depthBound p q w h b ℓ := by
  unfold depthBound
  exact le_min (le_min h1 h2) (le_min h3 h4)

/-- **The head case of `sec:individual`, «The available shifts».**  Let `x` be an active shift
with `x + h ≤ w` and `ℓ = h + x`; `q ∣ p`, `0 ≤ b`, `0 ≤ h`.  Every active shift `n` (`q ∣ n`,
`0 < n`, `h + n < p`) is at most `L₁`. -/
theorem depthBound_head {p q w h b x n : ℤ} (hq : 0 < q) (hqp : q ∣ p) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hxq : q ∣ x) (hx0 : 0 < x) (hxw : x + h ≤ w) (hnq : q ∣ n)
    (hnp : h + n < p) : n ≤ depthBound p q w h b (h + x) := by
  have hpq : n ≤ p - q := by
    obtain ⟨r, hr⟩ := hnq
    obtain ⟨s, hs⟩ := hqp
    have : r < s := by
      by_contra hrs
      push Not at hrs
      nlinarith
    nlinarith
  have hxq' : q ≤ x := Int.le_of_dvd hx0 hxq
  refine le_depthBound (by linarith) (by linarith) ?_ ?_
  · linarith
  · linarith

/-- If every active shift is at most `L`, the available shifts (active and at most `L`) are the
active shifts. -/
theorem available_eq_active (T : Finset ℕ) (L : ℕ) (h : ∀ n ∈ T, n ≤ L) :
    T.filter (fun n => n ≤ L) = T :=
  Finset.filter_true_of_mem h

/-- The available shifts generate what the active shifts generate: the gcd with `p` is the same. -/
theorem gcd_available_eq (p : ℕ) (T : Finset ℕ) (L : ℕ) (h : ∀ n ∈ T, n ≤ L) :
    Nat.gcd p ((T.filter fun n => n ≤ L).gcd id) = Nat.gcd p (T.gcd id) := by
  rw [available_eq_active T L h]

/-- **The private case: the third bound pays `x'`.**  If `x ≥ 2q` and `h, b ≥ 0`, then the greatest
active shift `x' = p + w - h - x` is at most `p + w + 2 - 2q + b`. -/
theorem private_third_bound {p q w h b x : ℤ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hx : 2 * q ≤ x) :
    p + w - h - x ≤ p + w + 2 - 2 * q + b := by
  linarith

/-- **The private case: the fourth bound pays `x'`.**  For `b ≥ -1` the greatest active shift
`x' = p + w - h - x` is at most `p + w + 1 - (h + x) + b`. -/
theorem private_fourth_bound {p w h b x : ℤ} (hb : -1 ≤ b) :
    p + w - h - x ≤ p + w + 1 - (h + x) + b := by
  linarith

/-- **The private case: the first bound pays `x'`** when the input `h + x` exceeds `w`. -/
theorem private_first_bound {p w h x : ℤ} (hx : w < h + x) : p + w - h - x ≤ p - 1 := by
  linarith

/-- **The private case: the second bound pays `x'`** when `w - b < x`. -/
theorem private_second_bound {p w h b x : ℤ} (hx : w - b < x) :
    p + w - h - x ≤ p - 1 - h + b := by
  linarith

end SkewRestorationClock
