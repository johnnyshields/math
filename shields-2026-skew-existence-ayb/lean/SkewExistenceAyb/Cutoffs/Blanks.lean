/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges

/-!
# `eq:actual-extra`: the extra real positions above `n`

The polarized identity at `(m - Q, n + j, Q + v - j)`, at a grade `v` below the step `b`: the
entries above `n` with positive partner are read from the leading column at `Q`, and past the grade
they vanish.  These are the blank arcs of `subsec:cutoff-geometry`.
-/

namespace SkewExistenceAyb.Cutoffs

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes
  SkewExistenceAyb.History

variable {N m n : ℕ} {X₀ X Y : ℕ → ℕ → HField}

/-- `eq:polarized` by legs, for any arrays with `ArrayFacts`. -/
theorem legs_sum (H : ArrayFacts N m n X₀ X Y) {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) : legTerm X Y a b c + legTerm X Y b c a + legTerm X Y c a b = 0 := by
  have mate : ∀ x y z : ℕ, ∑ q ∈ range (x + 1), X q y * Y z (x - q)
      = ∑ q ∈ range (x + 1), X y q * Y (x - q) z := fun x y z =>
    sum_congr rfl fun q _ => by rw [H.X_skew q, H.Y_skew z]; ring
  have p := H.polarized a ha b hb c hc
  unfold polTerm at p
  rw [mate a b c, mate b c a, mate c a b] at p
  unfold legTerm
  linear_combination p

/-- The hypotheses of `eq:actual-extra` on the arrays: at the three exponents of the triple the
positive direct costs through the grade `v` are absent, the leading leg at
`m - Q` is nonzero and there is no
leading leg at `Q + v - j`. -/
structure ExtraTriple (X : ℕ → ℕ → HField) (m n Q v j : ℕ) : Prop where
  cost : ∀ z, z = m - Q ∨ z = n + j ∨ z = Q + v - j → ∀ q, m < z + q → z + q ≤ m + v → X z q = 0
  lead : X (m - Q) Q ≠ 0
  no_second : Q + v - j ≤ m → X (Q + v - j) (m - (Q + v - j)) = 0

/-- The identity on the leading column, before the two cases of `j`. -/
private theorem extra_identity (H : ArrayFacts N m n X₀ X Y) {Q v j e : ℕ}
    (T : ExtraTriple X m n Q v j) (mn : m < n) (Qm : Q ≤ m) (j1 : 1 ≤ j)
    (je : j ≤ e) (Ne : n + e ≤ N) (cN : Q + v - j ≤ N) (jQ : j ≤ Q + v) :
    Y (n + j - Q) (Q + v - j) + (if j ≤ v then Y (v - j) (n + j) else 0) = 0 := by
  have eq := legs_sum H (a := m - Q) (b := n + j) (c := Q + v - j) (by omega) (by omega) cN
  have one : ∀ c d : ℕ, m - Q + c + d = m + n + v →
      ∑ q ∈ range (c + 1), X (m - Q) q * Y (c - q) d
        = if Q ≤ c then X (m - Q) Q * Y (c - Q) d else 0 := by
    intro c d total
    have off : ∀ q ∈ range (c + 1), q ≠ Q → X (m - Q) q * Y (c - q) d = 0 := by
      intro q hq ne
      rw [mem_range] at hq
      rcases lt_or_gt_of_ne ne with l | l
      · rw [H.X_below (m - Q) q (by omega), zero_mul]
      rcases le_or_gt q (Q + v) with s | s
      · rw [T.cost _ (Or.inl rfl) q (by omega) (by omega), zero_mul]
      · rw [H.Y_below (c - q) d (by omega), mul_zero]
    split_ifs with c0
    · exact sum_eq_single_of_mem Q (mem_range.2 (by omega)) off
    · exact sum_eq_zero fun q hq => off q hq (by rw [mem_range] at hq; omega)
  have first : legTerm X Y (m - Q) (n + j) (Q + v - j)
      = X (m - Q) Q * (Y (n + j - Q) (Q + v - j) + if j ≤ v then Y (v - j) (n + j) else 0) := by
    unfold legTerm
    rw [one _ _ (by omega), one _ _ (by omega), ite_eq_left (show Q ≤ n + j by omega), mul_add]
    congr 1
    by_cases c : j ≤ v
    · rw [ite_eq_left c, ite_eq_left (show Q ≤ Q + v - j by omega),
        show Q + v - j - Q = v - j by omega]
    · rw [ite_eq_right c, ite_eq_right (show ¬Q ≤ Q + v - j by omega), mul_zero]
  have second : legTerm X Y (n + j) (Q + v - j) (m - Q) = 0 := by
    have z : ∀ c d : ℕ, c + d = m + v - j →
        ∑ q ∈ range (c + 1), X (n + j) q * Y (c - q) d = 0 := by
      intro c d total
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      by_cases s : n + j + q ≤ m + v
      · rw [T.cost _ (Or.inr (Or.inl rfl)) q (by omega) (by omega), zero_mul]
      · rw [H.Y_below (c - q) d (by omega), mul_zero]
    unfold legTerm
    rw [z _ _ (by omega), z _ _ (by omega), add_zero]
  have third : legTerm X Y (Q + v - j) (m - Q) (n + j) = 0 := by
    have z : ∀ c d : ℕ, Q + v - j + c + d = m + n + v →
        ∑ q ∈ range (c + 1), X (Q + v - j) q * Y (c - q) d = 0 := by
      intro c d total
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rcases lt_trichotomy (Q + v - j + q) m with l | l | l
      · rw [H.X_below _ q l, zero_mul]
      · have s := T.no_second (by omega)
        rw [show m - (Q + v - j) = q by omega] at s
        rw [s, zero_mul]
      by_cases s : Q + v - j + q ≤ m + v
      · rw [T.cost _ (Or.inr (Or.inr rfl)) q l (by omega), zero_mul]
      · rw [H.Y_below (c - q) d (by omega), mul_zero]
    unfold legTerm
    rw [z _ _ (by omega), z _ _ (by omega), add_zero]
  rw [first, second, third, add_zero, add_zero] at eq
  exact (mul_eq_zero.1 eq).resolve_left T.lead

/-- **`eq:actual-extra`**: `Y_{n+j, v-j} = -Y_{Q+v-j, n-Q+j}` for `j ≤ v`, `j ≤ e`,
`j ≠ v` being needed only for the absence of a second leading leg. -/
theorem actual_extra (H : ArrayFacts N m n X₀ X Y) {Q v j e : ℕ}
    (T : ExtraTriple X m n Q v j) (mn : m < n) (Qm : Q ≤ m) (j1 : 1 ≤ j)
    (je : j ≤ e) (jv : j ≤ v) (Ne : n + e ≤ N) (cN : Q + v - j ≤ N) :
    Y (n + j) (v - j) = -Y (Q + v - j) (n - Q + j) := by
  have eq := extra_identity H T mn Qm j1 je Ne cN (by omega)
  rw [ite_eq_left jv, H.Y_skew (v - j), show n + j - Q = n - Q + j by omega,
    H.Y_skew (n - Q + j)] at eq
  linear_combination -eq

/-- **The blank arcs of `subsec:cutoff-geometry`**: past the grade, `v < j ≤ e`, the entry of total
`n + v` at the first exponent `Q + v - j` vanishes.  In output indexing from `Q` these are the
positions `[v - e, -1]`, and by skewness their mates `n - Q + j`. -/
theorem actual_blank (H : ArrayFacts N m n X₀ X Y) {Q v j e : ℕ}
    (T : ExtraTriple X m n Q v j) (mn : m < n) (Qm : Q ≤ m) (vj : v < j)
    (je : j ≤ e) (Ne : n + e ≤ N) (cN : Q + v - j ≤ N) (jQ : j ≤ Q + v) :
    Y (Q + v - j) (n - Q + j) = 0 ∧ Y (n - Q + j) (Q + v - j) = 0 := by
  have eq := extra_identity H T mn Qm (by omega) je Ne cN jQ
  rw [ite_eq_right (show ¬j ≤ v by omega), add_zero, show n + j - Q = n - Q + j by omega] at eq
  exact ⟨by rw [H.Y_skew, eq, neg_zero], eq⟩

/-! ### A joint instance -/

private def wx (i j : ℕ) : ℤ := if i + j = 6 then (if i = 4 then 1 else if i = 2 then -1 else 0)
  else 0

private def wy (i j : ℕ) : ℤ := if i + j = 9 then (if i % 2 = 0 then 1 else -1) else 0

private theorem wpol (a b c : ℕ) (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) :
    let t : ℕ → ℕ → ℕ → ℤ := fun a b c => ∑ p ∈ range (b + 1), wx a p * wy (b - p) c
      + ∑ p ∈ range (a + 1), wx p b * wy c (a - p)
    t a b c + t b c a + t c a b = 0 := by
  intro t
  by_cases s : a + b + c = 15
  · have key : ∀ a ∈ range 9, ∀ b ∈ range 9, 15 - a - b ≤ 8 → a + b ≤ 15 →
        (∑ p ∈ range (b + 1), wx a p * wy (b - p) (15 - a - b)
          + ∑ p ∈ range (a + 1), wx p b * wy (15 - a - b) (a - p))
        + (∑ p ∈ range (15 - a - b + 1), wx b p * wy (15 - a - b - p) a
          + ∑ p ∈ range (b + 1), wx p (15 - a - b) * wy a (b - p))
        + (∑ p ∈ range (a + 1), wx (15 - a - b) p * wy (a - p) b
          + ∑ p ∈ range (15 - a - b + 1), wx p a * wy b (15 - a - b - p)) = 0 := by decide
    obtain rfl : c = 15 - a - b := by omega
    exact key a (mem_range.2 (by omega)) b (mem_range.2 (by omega)) hc (by omega)
  · have z : ∀ a b c : ℕ, a + b + c ≠ 15 → t a b c = 0 := by
      intro a b c s
      have one : ∑ p ∈ range (b + 1), wx a p * wy (b - p) c = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_range] at hp
        by_cases u : a + p = 6
        · rw [wy, ite_eq_right (by omega), mul_zero]
        · rw [wx, ite_eq_right u, zero_mul]
      have two : ∑ p ∈ range (a + 1), wx p b * wy c (a - p) = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_range] at hp
        by_cases u : p + b = 6
        · rw [wy, ite_eq_right (by omega), mul_zero]
        · rw [wx, ite_eq_right u, zero_mul]
      simp only [t, one, two, add_zero]
    rw [z a b c s, z b c a (by omega), z c a b (by omega), add_zero, add_zero]

/-- **`ArrayFacts` and `ExtraTriple` hold together with nonzero entries**: `N = 8`, `m = 6`,
`n = 7`, `Q = 2`, `v = 2`, `j = 1`, with `X` on the total `6` and `Y` on the total `9`.  The entry
`Y (n + j) (v - j)` of `eq:actual-extra` is `1`. -/
example : ∃ X Y : ℕ → ℕ → HField, ArrayFacts 8 6 7 X X Y ∧ ExtraTriple X 6 7 2 2 1
    ∧ Y 8 1 ≠ 0 := by
  refine ⟨fun i j => (wx i j : HField), fun i j => (wy i j : HField), ?_, ?_, ?_⟩
  · have xs : ∀ i j, wx i j = -wx j i := fun i j => by
      unfold wx
      split_ifs <;> omega
    have ys : ∀ i j, wy i j = -wy j i := fun i j => by
      unfold wy
      split_ifs <;> omega
    refine ⟨fun i j => ?_, fun i j => ?_, fun j => ?_, fun i j c => ?_, fun i j c => ?_,
      fun _ _ _ => rfl, fun a ha b hb c hc => ?_⟩
    · rw [xs, Int.cast_neg]
    · rw [ys, Int.cast_neg]
    · have : wx 0 j = 0 := by simp [wx]
      change (wx 0 j : HField) = 0
      rw [this, Int.cast_zero]
    · have : wx i j = 0 := by rw [wx, ite_eq_right (by omega)]
      change (wx i j : HField) = 0
      rw [this, Int.cast_zero]
    · have : wy i j = 0 := by rw [wy, ite_eq_right (by omega)]
      change (wy i j : HField) = 0
      rw [this, Int.cast_zero]
    · have := congrArg (Int.cast : ℤ → HField) (wpol a b c ha hb hc)
      simpa only [polTerm, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_zero] using this
  · refine ⟨fun z hz q lo hi => ?_, ?_, fun _ => ?_⟩
    · have : wx z q = 0 := by rw [wx, ite_eq_right (by omega)]
      change (wx z q : HField) = 0
      rw [this, Int.cast_zero]
    · change (wx 4 2 : HField) ≠ 0
      rw [show wx 4 2 = 1 by rfl, Int.cast_one]
      exact one_ne_zero
    · change (wx 3 3 : HField) = 0
      rw [show wx 3 3 = 0 by rfl, Int.cast_zero]
  · change (wy 8 1 : HField) ≠ 0
    rw [show wy 8 1 = 1 by rfl, Int.cast_one]
    exact one_ne_zero

end SkewExistenceAyb.Cutoffs
