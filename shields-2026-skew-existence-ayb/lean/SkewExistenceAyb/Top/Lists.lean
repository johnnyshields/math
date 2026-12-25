/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two lists of the full diagonal

The abstract data of `shields-2026-skew-existence-ayb.tex`, `subsec:full-coordinates`: the lists
`x^u_i = X'_{N-i,i+u}` and `y^v_i = Y'_{N-i,i+v-H}` of `eq:full-lists`, with their oddness, their
supports, their initial grades and `eq:full-sum`
(`TopData`; `TopLists` adds that `d` is the least period of the profile);
and the three assertions of the regular
induction, grade by grade.  The induction of `sec:top` uses nothing else of the matrices.
-/

namespace SkewExistenceAyb.Top

open Function

variable {K : Type*} [Field K]

/-- The data of `sec:top` over abstract lists.  `q` is the lag, `p` the gcd of the leading support,
`d` the least period of the opposite profile and `H` the difference of the two totals.  Positions
are integers and the lists vanish off their supports. -/
structure TopData (N p d H q : ℤ) (G : ℤ → K) (x y : ℕ → ℤ → K) : Prop where
  d_pos : 0 < d
  d_dvd : d ∣ p
  p_pos : 0 < p
  p_dvd_N : p ∣ N
  p_dvd_q : p ∣ q
  p_le_q : p ≤ q
  room : 2 * q + p ≤ N
  H_nonneg : 0 ≤ H
  H_lt : H < d
  G_periodic : Periodic G d
  G_odd : ∀ i, G (H - i) = -G i
  G_blank : ∀ i, 0 ≤ i → i ≤ H → G i = 0
  x_odd : ∀ (u : ℕ) i, x u (N - u - i) = -x u i
  y_odd : ∀ (v : ℕ) i, y v (N + H - v - i) = -y v i
  x_supp : ∀ (u : ℕ) i, x u i ≠ 0 → q - u ≤ i ∧ i ≤ N - q
  y_supp : ∀ (v : ℕ) i, y v i ≠ 0 → 0 ≤ i ∧ H - v < i ∧ i < N ∧ i ≤ N + H - v
  x_zero : ∀ i, x 0 i ≠ 0 → p ∣ i
  x_zero_lag : x 0 q ≠ 0
  /-- The support of the leading list generates `p ℤ`. -/
  x_zero_gen : AddSubgroup.closure (support (x 0)) = AddSubgroup.zmultiples p
  /-- There is an active pair of the leading list strictly inside (the two-loss exit disposes of
  the other case). -/
  interior : ∃ a, q < a ∧ a < N - q ∧ x 0 a ≠ 0
  /-- The normalization of the coordinates: `X'_{N-q,q+u} = 0` for `0 < u < p`. -/
  x_norm : ∀ u : ℕ, 0 < u → (u : ℤ) < p → x u q = 0
  /-- `y^0_i = -G_i`, except possibly at the multiples of `p` when `H = 0`. -/
  y_zero : ∀ i, 0 ≤ i → i ≤ N → (H = 0 → ¬p ∣ i) → y 0 i = -G i
  /-- `eq:full-sum`. -/
  full_sum : ∀ (r : ℕ), (r : ℤ) ≤ p → ∀ a j k, 0 ≤ a → a ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N →
    a + j + k = N + H - r →
    ∑ u ∈ Finset.range (r + 1),
      (x u a * (y (r - u) j - y (r - u) (j + a + u))
        + x u j * (y (r - u) k - y (r - u) (k + j + u))
        + x u k * (y (r - u) a - y (r - u) (a + k + u))) = 0
  /-- The rows below a vanishing principal square vanish (`lem:principal-prefix`). -/
  prefix_rows : q = p → ∀ c : ℕ, (c : ℤ) < p →
    (∀ (u : ℕ) i, 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p → x u i = 0) →
    ∀ (u : ℕ) (l : ℤ), 0 < l → l ≤ c → x u (N - p - l) = 0

/-- `TopData` in which `d` is the least period of the profile. -/
structure TopLists (N p d H q : ℤ) (G : ℤ → K) (x y : ℕ → ℤ → K) : Prop
    extends TopData N p d H q G x y where
  G_least : ∀ s, Periodic G s → d ∣ s

/-- An interior active pair forces at least five steps of length `p`. -/
theorem TopData.five [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}
    (T : TopData N p d H q G x y) : 5 * p ≤ N := by
  have hp := T.p_pos
  have hpq := T.p_le_q
  obtain ⟨a, h1, h2, h3⟩ := T.interior
  have hodd := T.x_odd 0 a
  rw [Nat.cast_zero, sub_zero] at hodd
  have h4 : x 0 (N - a) ≠ 0 := by
    rw [hodd]
    exact neg_ne_zero.2 h3
  -- a step of at least `p` from `q` to either interior position
  have step : ∀ b, q < b → x 0 b ≠ 0 → q + p ≤ b := fun b hb h => by
    have h5 := Int.le_of_dvd (by omega) ((T.x_zero b h).sub T.p_dvd_q)
    omega
  have ha := step a h1 h3
  have hb := step (N - a) (by omega) h4
  have hne : a ≠ N - a := fun e => by
    rw [← e] at hodd
    exact h3 ((mul_eq_zero.1 (show (2 : K) * x 0 a = 0 by linear_combination hodd)).resolve_left
      two_ne_zero)
  have hdvd : p ∣ N - a - a := (T.p_dvd_N.sub (T.x_zero a h3)).sub (T.x_zero a h3)
  have : p ≤ N - a - a ∨ p ≤ -(N - a - a) := by
    rcases lt_or_gt_of_ne (show N - a - a ≠ 0 by omega) with h | h
    · exact Or.inr (Int.le_of_dvd (by omega) hdvd.neg_right)
    · exact Or.inl (Int.le_of_dvd h hdvd)
  omega

variable (N p d H q : ℤ) (x y : ℕ → ℤ → K)

/-- All regular `x^r` vanish. -/
def XRegular (r : ℕ) : Prop :=
  ∀ i, ¬d ∣ i → ¬d ∣ i + r → x r i = 0

/-- `y^r` has period `p` on the regular classes, throughout its fitted range. -/
def YRegular (r : ℕ) : Prop :=
  ∀ i, ¬d ∣ i → ¬d ∣ H - r - i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r → y r (i + p) = y r i

/-- The remaining `x^r` are on the `d`-grid in both indices, except possibly the cap pair
`eq:cap-pair`. -/
def XGrid (r : ℕ) : Prop :=
  ∀ i, x r i ≠ 0 → (d ∣ i ∧ d ∣ (r : ℤ)) ∨ (q = p ∧ (i = p - r ∨ i = N - p))

/-- The exceptional positions `eq:singular-strip`. -/
def Strip (r : ℕ) (i : ℤ) : Prop :=
  q = p ∧ ∃ m, d ∣ m ∧ 0 < m ∧ m < r - H ∧ i = N - 2 * p - m

/-- When `d ∤ r - H`, the `p`-period of `y^r` holds on the whole fitted range, except at the
starting positions of `eq:singular-strip` and their mirrors. -/
def YSingular (r : ℕ) : Prop :=
  ¬d ∣ (r : ℤ) - H → ∀ i, 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r →
    ¬Strip N p d H q r i → ¬Strip N p d H q r (N + H - r - p - i) → y r (i + p) = y r i

end SkewExistenceAyb.Top
