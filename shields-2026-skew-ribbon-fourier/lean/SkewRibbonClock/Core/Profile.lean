/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Profile.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Setting

/-!
# The profile of an equal pair

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:support`
(`prop:profile`, `eq:profile`).

`alpha`, `beta` and `switches` are the half-differences `α`, `β` and the support `A` of `α` of
`sec:boundary`.  `Profile N F H p ℓ B0` collects what `prop:profile` establishes for the pair
`(F, H)` in the orientation it selects, and what `sec:propagation` and `sec:repetition` then
consume: the gcd `p` of `N` and the switch positions, the agreement of the two step words off
`pℤ`, the odd function `B0` modulo `p` carrying `β` there, and its least period `ℓ`.
Sorry-free (definitions only).
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

/-- `α_k = (f_k - g_k) / 2`, for the step words `f = sgn F` and `g = sgn H`. -/
def alpha (F H : Finset ℕ) (k : ℕ) : ℤ := (sgn F k - sgn H k) / 2

/-- `β_k = (f_k - t_k) / 2`, with `t` the step word of `H*`. -/
def beta (N : ℕ) (F H : Finset ℕ) (k : ℕ) : ℤ := (sgn F k - sgn (revCuts N H) k) / 2

/-- The switch positions `A = supp α`: the proper positions where `F` and `H` disagree. -/
def switches (N : ℕ) (F H : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter fun k => sgn F k ≠ sgn H k

/-- The output of `prop:profile` and `eq:profile` for `(F, H)` in the selected orientation.
`p` is the gcd of `N` and the switch positions, `B0` an odd nonzero function modulo `p` with
`B0 0 = 0` carrying `β` off `pℤ`, and `ℓ` its least positive period. -/
structure Profile (N : ℕ) (F H : Finset ℕ) (p ℓ : ℕ) (B0 : ZMod p → ℤ) : Prop where
  p_dvd : p ∣ N
  one_lt : 1 < p
  three_le_quot : 3 ≤ N / p
  p_dvd_switch : ∀ E ∈ switches N F H, p ∣ E
  p_greatest : ∀ d, d ∣ N → (∀ E ∈ switches N F H, d ∣ E) → d ∣ p
  agree : ∀ k, 0 < k → k < N → ¬ p ∣ k → sgn F k = sgn H k
  B0_zero : B0 0 = 0
  B0_odd : ∀ x, B0 (-x) = - B0 x
  B0_ne : ∃ x, B0 x ≠ 0
  profile : ∀ k, 0 < k → k < N → ¬ p ∣ k → (sgn F k - sgn F (N - k)) / 2 = B0 (k : ZMod p)
  least_period : IsLeast {q : ℕ | 0 < q ∧ ∀ x : ZMod p, B0 (x + q) = B0 x} ℓ
  ell_dvd : ℓ ∣ p
  three_le_ell : 3 ≤ ℓ

end SkewRibbonClock
