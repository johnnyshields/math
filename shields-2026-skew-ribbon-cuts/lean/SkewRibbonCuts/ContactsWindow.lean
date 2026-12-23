/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.InsertionCount
import SkewRibbonCuts.FoldCount

/-!
# Three-part orders in a window

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:contacts` (`sec:insertion`).

The count of the orders of a three-part multiset in a window is `FoldCount.mult_three`.

`window_contacts_fitted` is `lem:contacts` for two windows `X, Y` with the relations of
`eq:contacts` (`WinData`): for a blank residue `r`, a colored `v` with `γ_v ≠ γ_{r+v}`
(`exists_colored`) and `r + v < d`, `h = d - r - v` give the triples `B = {i, j, h}`
(`fitB`, `eq:fitted`), `i = r + u d`, `j = m - h - i = v + (k - 1 - u) d`, whose difference
`I_Y - I_X` is a signed sum of the differences `X_i - Y_i`, `X_h - Y_h` (four finite cases,
`triple_H1`, `triple_H1'`, `triple_H2`, `triple_H2'`); a blank residue with `r + v > d` is
reflected (`class_blank_fitted`).  `window_contacts` forgets the shape of `B`.  `contacts_fitted` is
the ribbon form; it uses `insertion` to pass from `I_Y - I_X` to the whole-ribbon difference.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The count of three distinct parts, with the second stop written as `m` minus the last part. -/
lemma mult_three_distinct' {m a b c : ℕ} {W : Finset ℕ} (hW : W ⊆ Finset.Ioo 0 m) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h : a + b + c = m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mult m W {a, b, c} : ℤ) =
      bit W a * (bit W (m - c) + bit W (m - b)) + bit W b * (bit W (m - c) + bit W (m - a)) +
        bit W c * (bit W (m - b) + bit W (m - a)) := by
  rw [mult_three_int_distinct hW ha hb hc h hab hac hbc,
    show a + b = m - c by omega, show a + c = m - b by omega, show b + a = m - c by omega,
    show b + c = m - a by omega, show c + a = m - b by omega, show c + b = m - a by omega]
  ring

/-- The count of the parts `{a, a, c}`. -/
lemma mult_three_double' {m a c : ℕ} {W : Finset ℕ} (hW : W ⊆ Finset.Ioo 0 m) (ha : 0 < a)
    (hc : 0 < c) (h : a + a + c = m) (hac : a ≠ c) :
    (mult m W {a, a, c} : ℤ) =
      bit W a * bit W (m - c) + bit W a * bit W (m - a) + bit W c * bit W (m - a) := by
  rw [mult_three_int_two hW ha hc h hac, show a + a = m - c by omega, show a + c = m - a by omega,
    show c + a = m - a by omega]

/-! ### The four finite cases, as integer identities -/

lemma arith_H1 (xi xj xh xi' xj' xh' yi yj yh yi' yj' yh' g : ℤ)
    (bx : (xi = 0 ∨ xi = 1) ∧ (xj = 0 ∨ xj = 1) ∧ (xh = 0 ∨ xh = 1) ∧ (xi' = 0 ∨ xi' = 1) ∧
      (xj' = 0 ∨ xj' = 1) ∧ (xh' = 0 ∨ xh' = 1))
    (by' : (yi = 0 ∨ yi = 1) ∧ (yj = 0 ∨ yj = 1) ∧ (yh = 0 ∨ yh = 1) ∧ (yi' = 0 ∨ yi' = 1) ∧
      (yj' = 0 ∨ yj' = 1) ∧ (yh' = 0 ∨ yh' = 1))
    (hg : g = 1 ∨ g = -1) (r1 : xi = yi') (r2 : yi = xi') (r3 : xh = yh') (r4 : yh = xh')
    (r5 : xj - yj' = g) (r6 : yj - xj' = g) :
    (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = 1 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = -1 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = 2 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = -2 ∨
      xi - yi = yh - xh := by
  obtain ⟨hxi, hxj, hxh, hxi', hxj', hxh'⟩ := bx
  obtain ⟨hyi, hyj, hyh, hyi', hyj', hyh'⟩ := by'
  rcases hg with rfl | rfl <;>
  rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl <;> rcases hxh with rfl | rfl <;>
  rcases hxi' with rfl | rfl <;> rcases hxj' with rfl | rfl <;> rcases hxh' with rfl | rfl <;>
  subst r1 <;> subst r2 <;> subst r3 <;> subst r4 <;>
  rcases hyj with rfl | rfl <;> rcases hyj' with rfl | rfl <;> omega

lemma arith_H1' (xj xh xj' xh' yj yh yj' yh' g : ℤ)
    (bx : (xj = 0 ∨ xj = 1) ∧ (xh = 0 ∨ xh = 1) ∧ (xj' = 0 ∨ xj' = 1) ∧ (xh' = 0 ∨ xh' = 1))
    (by' : (yj = 0 ∨ yj = 1) ∧ (yh = 0 ∨ yh = 1) ∧ (yj' = 0 ∨ yj' = 1) ∧ (yh' = 0 ∨ yh' = 1))
    (hg : g = 1 ∨ g = -1) (r3 : xh = yh') (r4 : yh = xh') (r5 : xj - yj' = g)
    (r6 : yj - xj' = g) :
    (yh * yj' + yh * yh' + yj * yh') - (xh * xj' + xh * xh' + xj * xh') = 1 ∨
      (yh * yj' + yh * yh' + yj * yh') - (xh * xj' + xh * xh' + xj * xh') = -1 ∨
      (yh * yj' + yh * yh' + yj * yh') - (xh * xj' + xh * xh' + xj * xh') = 2 ∨
      (yh * yj' + yh * yh' + yj * yh') - (xh * xj' + xh * xh' + xj * xh') = -2 ∨
      xh - yh = 0 := by
  obtain ⟨hxj, hxh, hxj', hxh'⟩ := bx
  obtain ⟨hyj, hyh, hyj', hyh'⟩ := by'
  rcases hg with rfl | rfl <;>
  rcases hxj with rfl | rfl <;> rcases hxh with rfl | rfl <;>
  rcases hxj' with rfl | rfl <;> rcases hxh' with rfl | rfl <;>
  subst r3 <;> subst r4 <;>
  rcases hyj with rfl | rfl <;> rcases hyj' with rfl | rfl <;> omega

lemma arith_H2 (xi xj xh xi' xj' xh' yi yj yh yi' yj' yh' g : ℤ)
    (bx : (xi = 0 ∨ xi = 1) ∧ (xj = 0 ∨ xj = 1) ∧ (xh = 0 ∨ xh = 1) ∧ (xi' = 0 ∨ xi' = 1) ∧
      (xj' = 0 ∨ xj' = 1) ∧ (xh' = 0 ∨ xh' = 1))
    (by' : (yi = 0 ∨ yi = 1) ∧ (yj = 0 ∨ yj = 1) ∧ (yh = 0 ∨ yh = 1) ∧ (yi' = 0 ∨ yi' = 1) ∧
      (yj' = 0 ∨ yj' = 1) ∧ (yh' = 0 ∨ yh' = 1))
    (hg : g = 1 ∨ g = -1) (r1 : xi = yi') (r2 : yi = xi') (r3 : xh - yh' = g) (r4 : yh - xh' = g)
    (r5 : xj - yj' = g) (r6 : yj - xj' = g) :
    (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = 1 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = -1 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = 2 ∨
      (yi * (yh' + yj') + yj * (yh' + yi') + yh * (yj' + yi')) -
        (xi * (xh' + xj') + xj * (xh' + xi') + xh * (xj' + xi')) = -2 ∨
      xi - yi = 0 := by
  obtain ⟨hxi, hxj, hxh, hxi', hxj', hxh'⟩ := bx
  obtain ⟨hyi, hyj, hyh, hyi', hyj', hyh'⟩ := by'
  rcases hg with rfl | rfl <;>
  rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl <;> rcases hxh with rfl | rfl <;>
  rcases hxi' with rfl | rfl <;> rcases hxj' with rfl | rfl <;> rcases hxh' with rfl | rfl <;>
  subst r1 <;> subst r2 <;>
  rcases hyj with rfl | rfl <;> rcases hyj' with rfl | rfl <;>
  rcases hyh with rfl | rfl <;> rcases hyh' with rfl | rfl <;> omega

lemma arith_H2' (xi xj xi' xj' yi yj yi' yj' g : ℤ)
    (bx : (xi = 0 ∨ xi = 1) ∧ (xj = 0 ∨ xj = 1) ∧ (xi' = 0 ∨ xi' = 1) ∧ (xj' = 0 ∨ xj' = 1))
    (by' : (yi = 0 ∨ yi = 1) ∧ (yj = 0 ∨ yj = 1) ∧ (yi' = 0 ∨ yi' = 1) ∧ (yj' = 0 ∨ yj' = 1))
    (hg : g = 1 ∨ g = -1) (r1 : xi = yi') (r2 : yi = xi') (r5 : xj - yj' = g)
    (r6 : yj - xj' = g) :
    (yj * yi' + yj * yj' + yi * yj') - (xj * xi' + xj * xj' + xi * xj') = 1 ∨
      (yj * yi' + yj * yj' + yi * yj') - (xj * xi' + xj * xj' + xi * xj') = -1 ∨
      (yj * yi' + yj * yj' + yi * yj') - (xj * xi' + xj * xj' + xi * xj') = 2 ∨
      (yj * yi' + yj * yj' + yi * yj') - (xj * xi' + xj * xj' + xi * xj') = -2 ∨
      xi - yi = 0 := by
  obtain ⟨hxi, hxj, hxi', hxj'⟩ := bx
  obtain ⟨hyi, hyj, hyi', hyj'⟩ := by'
  rcases hg with rfl | rfl <;>
  rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl <;>
  rcases hxi' with rfl | rfl <;> rcases hxj' with rfl | rfl <;>
  subst r1 <;> subst r2 <;>
  rcases hyj with rfl | rfl <;> rcases hyj' with rfl | rfl <;> omega

/-! ### The four finite cases, for two windows -/

section Triples

variable {m i j h : ℕ} {X Y : Finset ℕ}

lemma triple_H1 (hX : X ⊆ Finset.Ioo 0 m) (hY : Y ⊆ Finset.Ioo 0 m) (hi : 0 < i) (hj : 0 < j)
    (hh : 0 < h) (hsum : i + j + h = m) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) {g : ℤ}
    (hg : g = 1 ∨ g = -1)
    (ri : bit X i - bit Y (m - i) = 0 ∧ bit Y i - bit X (m - i) = 0)
    (rh : bit X h - bit Y (m - h) = 0 ∧ bit Y h - bit X (m - h) = 0)
    (rj : bit X j - bit Y (m - j) = g ∧ bit Y j - bit X (m - j) = g) :
    let D := (mult m Y {i, j, h} : ℤ) - mult m X {i, j, h}
    D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2 ∨ bit X i - bit Y i = bit Y h - bit X h := by
  intro D
  simp only [D]
  rw [mult_three_distinct' hY hi hj hh hsum hij hih hjh,
    mult_three_distinct' hX hi hj hh hsum hij hih hjh]
  have := arith_H1 (bit X i) (bit X j) (bit X h) (bit X (m - i)) (bit X (m - j)) (bit X (m - h))
    (bit Y i) (bit Y j) (bit Y h) (bit Y (m - i)) (bit Y (m - j)) (bit Y (m - h)) g
    ⟨bit_cases X i, bit_cases X j, bit_cases X h, bit_cases X (m - i), bit_cases X (m - j),
      bit_cases X (m - h)⟩
    ⟨bit_cases Y i, bit_cases Y j, bit_cases Y h, bit_cases Y (m - i), bit_cases Y (m - j),
      bit_cases Y (m - h)⟩ hg (by linarith [ri.1]) (by linarith [ri.2]) (by linarith [rh.1])
    (by linarith [rh.2]) rj.1 rj.2
  rcases this with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

lemma triple_H1' (hX : X ⊆ Finset.Ioo 0 m) (hY : Y ⊆ Finset.Ioo 0 m) (hj : 0 < j) (hh : 0 < h)
    (hsum : j + h + h = m) (hjh : j ≠ h) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (rh : bit X h - bit Y (m - h) = 0 ∧ bit Y h - bit X (m - h) = 0)
    (rj : bit X j - bit Y (m - j) = g ∧ bit Y j - bit X (m - j) = g) :
    let D := (mult m Y {h, h, j} : ℤ) - mult m X {h, h, j}
    D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2 ∨ bit X h - bit Y h = 0 := by
  intro D
  simp only [D]
  rw [mult_three_double' hY hh hj (by omega) (Ne.symm hjh),
    mult_three_double' hX hh hj (by omega) (Ne.symm hjh)]
  have := arith_H1' (bit X j) (bit X h) (bit X (m - j)) (bit X (m - h)) (bit Y j) (bit Y h)
    (bit Y (m - j)) (bit Y (m - h)) g
    ⟨bit_cases X j, bit_cases X h, bit_cases X (m - j), bit_cases X (m - h)⟩
    ⟨bit_cases Y j, bit_cases Y h, bit_cases Y (m - j), bit_cases Y (m - h)⟩ hg
    (by linarith [rh.1]) (by linarith [rh.2]) rj.1 rj.2
  rcases this with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

lemma triple_H2 (hX : X ⊆ Finset.Ioo 0 m) (hY : Y ⊆ Finset.Ioo 0 m) (hi : 0 < i) (hj : 0 < j)
    (hh : 0 < h) (hsum : i + j + h = m) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) {g : ℤ}
    (hg : g = 1 ∨ g = -1)
    (ri : bit X i - bit Y (m - i) = 0 ∧ bit Y i - bit X (m - i) = 0)
    (rh : bit X h - bit Y (m - h) = g ∧ bit Y h - bit X (m - h) = g)
    (rj : bit X j - bit Y (m - j) = g ∧ bit Y j - bit X (m - j) = g) :
    let D := (mult m Y {i, j, h} : ℤ) - mult m X {i, j, h}
    D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2 ∨ bit X i - bit Y i = 0 := by
  intro D
  simp only [D]
  rw [mult_three_distinct' hY hi hj hh hsum hij hih hjh,
    mult_three_distinct' hX hi hj hh hsum hij hih hjh]
  have := arith_H2 (bit X i) (bit X j) (bit X h) (bit X (m - i)) (bit X (m - j)) (bit X (m - h))
    (bit Y i) (bit Y j) (bit Y h) (bit Y (m - i)) (bit Y (m - j)) (bit Y (m - h)) g
    ⟨bit_cases X i, bit_cases X j, bit_cases X h, bit_cases X (m - i), bit_cases X (m - j),
      bit_cases X (m - h)⟩
    ⟨bit_cases Y i, bit_cases Y j, bit_cases Y h, bit_cases Y (m - i), bit_cases Y (m - j),
      bit_cases Y (m - h)⟩ hg (by linarith [ri.1]) (by linarith [ri.2]) rh.1 rh.2 rj.1 rj.2
  rcases this with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

lemma triple_H2' (hX : X ⊆ Finset.Ioo 0 m) (hY : Y ⊆ Finset.Ioo 0 m) (hi : 0 < i) (hj : 0 < j)
    (hsum : i + j + j = m) (hij : i ≠ j) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (ri : bit X i - bit Y (m - i) = 0 ∧ bit Y i - bit X (m - i) = 0)
    (rj : bit X j - bit Y (m - j) = g ∧ bit Y j - bit X (m - j) = g) :
    let D := (mult m Y {j, j, i} : ℤ) - mult m X {j, j, i}
    D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2 ∨ bit X i - bit Y i = 0 := by
  intro D
  simp only [D]
  rw [mult_three_double' hY hj hi (by omega) (Ne.symm hij),
    mult_three_double' hX hj hi (by omega) (Ne.symm hij)]
  have := arith_H2' (bit X i) (bit X j) (bit X (m - i)) (bit X (m - j)) (bit Y i) (bit Y j)
    (bit Y (m - i)) (bit Y (m - j)) g
    ⟨bit_cases X i, bit_cases X j, bit_cases X (m - i), bit_cases X (m - j)⟩
    ⟨bit_cases Y i, bit_cases Y j, bit_cases Y (m - i), bit_cases Y (m - j)⟩ hg
    (by linarith [ri.1]) (by linarith [ri.2]) rj.1 rj.2
  rcases this with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

end Triples

/-! ### The odd word -/

/-- A nonzero residue is not a period of a word of least period `d`: some colored `v` has
`γ (v + r) ≠ γ v`. -/
lemma exists_colored {d : ℕ} [NeZero d] {γ : ZMod d → ℤ}
    (hper : ∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) {r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    ∃ v : ZMod d, γ v ≠ 0 ∧ γ (v + r) ≠ γ v := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ x, γ x ≠ 0 → γ (x + r) = γ x := hcon
  -- translation by `r` is a period
  have hiter : ∀ (n : ℕ) (z : ZMod d), γ z ≠ 0 → γ (z + n * r) = γ z := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have h1 := ih z hz
      have hne : γ (z + n * r) ≠ 0 := by rw [h1]; exact hz
      have := hstep _ hne
      rw [show z + ((n + 1 : ℕ) : ZMod d) * r = (z + n * r) + r by push_cast; ring, this, h1]
  obtain ⟨x, hx⟩ := hper r hr0 hrd
  by_cases hx0 : γ x = 0
  · by_cases hxr : γ (x + r) = 0
    · exact hx (by rw [hx0, hxr])
    · have := hiter (d - 1) (x + r) hxr
      rw [show x + r + ((d - 1 : ℕ) : ZMod d) * r = x by
        have : ((d - 1 : ℕ) : ZMod d) = -1 := by
          have h1 : ((d - 1 : ℕ) : ZMod d) + 1 = 0 := by
            have := congrArg (Nat.cast : ℕ → ZMod d)
              (Nat.sub_add_cancel (NeZero.pos d) : d - 1 + 1 = d)
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
            exact this
          exact eq_neg_of_add_eq_zero_left h1
        rw [this]; ring] at this
      exact hxr (by rw [← this]; exact hx0)
  · exact hx (hstep x hx0)

lemma le_pair {N : Multiset ℕ} {a b : ℕ} (h : N ≤ ({a, b} : Multiset ℕ)) :
    N = 0 ∨ N = {a} ∨ N = {b} ∨ N = {a, b} := by
  have e : ({a, b} : Multiset ℕ) = {a} + {b} := by
    rw [Multiset.insert_eq_cons, Multiset.singleton_add]
  rw [e] at h
  rcases multiset_le_add_single h with h1 | ⟨N', rfl, hN'⟩
  · rcases Multiset.le_singleton.1 h1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases Multiset.le_singleton.1 hN' with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [e])))

lemma le_three {N : Multiset ℕ} {a b c : ℕ} (h : N ≤ ({a, b, c} : Multiset ℕ)) :
    N = 0 ∨ N = {a} ∨ N = {b} ∨ N = {c} ∨ N = {a, b} ∨ N = {a, c} ∨ N = {b, c} ∨
      N = {a, b, c} := by
  have e : ({a, b, c} : Multiset ℕ) = {a, b} + {c} := by
    ext z; simp [Multiset.count_cons, Multiset.count_singleton]
  rw [e] at h
  rcases multiset_le_add_single h with h1 | ⟨N', rfl, hN'⟩
  · rcases le_pair h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rcases le_pair hN' with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [Multiset.insert_eq_cons, Multiset.singleton_add]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      rw [Multiset.insert_eq_cons, Multiset.singleton_add]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [e])))))))

/-- A three-part multiset with total `m` and singles and pair sums off the `d`-grid. -/
lemma offGridSub_three {d m a b c : ℕ} (hm : a + b + c = m) (ha : ¬ d ∣ a) (hb : ¬ d ∣ b)
    (hc : ¬ d ∣ c) (hab : ¬ d ∣ a + b) (hac : ¬ d ∣ a + c) (hbc : ¬ d ∣ b + c) :
    OffGridSub d m ({a, b, c} : Multiset ℕ) := by
  refine ⟨by simpa [Multiset.insert_eq_cons, add_assoc] using hm, ?_⟩
  intro N' hN' hne0 hneB
  rcases le_three hN' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne0
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa [Multiset.insert_eq_cons] using hab
  · simpa [Multiset.insert_eq_cons] using hac
  · simpa [Multiset.insert_eq_cons] using hbc
  · exact absurd rfl hneB

/-! ### One residue class -/

/-- The window data of `lem:contacts`: the windows `X, Y` of the sampled gap, and the odd word `γ`
with `X_i - Y_{m-i} = Y_i - X_{m-i} = γ_i` off the `d`-grid (`eq:contacts`), `m = d k`. -/
structure WinData (d k : ℕ) (γ : ZMod d → ℤ) (X Y : Finset ℕ) : Prop where
  hodd : ∀ r, γ (-r) = - γ r
  hval : ∀ r, γ r = 0 ∨ γ r = 1 ∨ γ r = -1
  hX : X ⊆ Finset.Ioo 0 (d * k)
  hY : Y ⊆ Finset.Ioo 0 (d * k)
  hC : ∀ i, 0 < i → i < d * k → ¬ d ∣ i →
    bit X i - bit Y (d * k - i) = γ (i : ZMod d) ∧ bit Y i - bit X (d * k - i) = γ (i : ZMod d)

lemma cast_add_mul (d a b : ℕ) : ((a + b * d : ℕ) : ZMod d) = (a : ZMod d) := by
  push_cast; simp

lemma not_dvd_add_mul {d a b : ℕ} (ha : 0 < a) (had : a < d) : ¬ d ∣ a + b * d := by
  intro h
  have := (Nat.dvd_add_left (Dvd.intro_left b rfl)).1 h
  have := Nat.le_of_dvd ha this
  omega

lemma mod_add_mul {d a b : ℕ} (had : a < d) : (a + b * d) % d = a := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt had]

/-- The fitted triple `{r + u d, v + (k - 1 - u) d, d - r - v}` (`eq:fitted`). -/
def fitB (d k r v u : ℕ) : Multiset ℕ := {r + u * d, v + (k - 1 - u) * d, d - r - v}

/-- A difference of two counts, which is `±1` or `±2`. -/
def Dist12 (D : ℤ) : Prop := D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2

/-- The fitted triple is off the `d`-grid and distinguishes the windows by one or two. -/
def FitGood (d k : ℕ) (X Y : Finset ℕ) (r v u : ℕ) : Prop :=
  OffGridSub d (d * k) (fitB d k r v u) ∧
    Dist12 ((mult (d * k) Y (fitB d k r v u) : ℤ) - mult (d * k) X (fitB d k r v u))

/-- A blank residue `r` and a colored `v` with `γ_{v+r} ≠ γ_v` and `r + v < d`. -/
def FitParams (d : ℕ) (γ : ZMod d → ℤ) (r v : ℕ) : Prop :=
  0 < r ∧ 0 < v ∧ r + v < d ∧ γ (r : ZMod d) = 0 ∧ γ (v : ZMod d) ≠ 0 ∧
    γ ((v : ZMod d) + r) ≠ γ (v : ZMod d)

/-- Some fitted triple distinguishes the windows. -/
def FitHit (d k : ℕ) (γ : ZMod d → ℤ) (X Y : Finset ℕ) : Prop :=
  ∃ r v u, FitParams d γ r v ∧ u < k ∧ FitGood d k X Y r v u

/-- The three lengths `i = r + u d`, `j = v + (k - 1 - u) d`, `h = d - r - v` of a fitted triple sum
to `d k`, and none of them, nor any two together, is divisible by `d`. -/
lemma fit_lengths {d k r v u i j h : ℕ} (hr0 : 0 < r) (hv0 : 0 < v) (hrv : r + v < d)
    (huk : u < k) (hi : i = r + u * d) (hj : j = v + (k - 1 - u) * d) (hh : h = d - r - v) :
    i + j + h = d * k ∧ ¬ d ∣ i ∧ ¬ d ∣ j ∧ ¬ d ∣ h ∧ ¬ d ∣ i + j ∧ ¬ d ∣ i + h ∧
      ¬ d ∣ j + h := by
  have hh0 : 0 < h := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w, w = k - 1 - u := ⟨_, rfl⟩
    have hk' : k = w + u + 1 := by omega
    have hdh : h + r + v = d := by omega
    rw [hj, ← hw, hi, hk']
    linarith
  · rw [hi]; exact not_dvd_add_mul hr0 (by omega)
  · rw [hj]; exact not_dvd_add_mul hv0 (by omega)
  · exact fun hd => by have := Nat.le_of_dvd hh0 hd; omega
  · have : i + j = (r + v) + (u + (k - 1 - u)) * d := by rw [hi, hj]; ring
    rw [this]; exact not_dvd_add_mul (by omega) hrv
  · have : i + h = (d - v) + u * d := by rw [hi, hh]; omega
    rw [this]; exact not_dvd_add_mul (by omega) (by omega)
  · have : j + h = (d - r) + (k - 1 - u) * d := by rw [hj, hh]; omega
    rw [this]; exact not_dvd_add_mul (by omega) (by omega)

/-- The colors of the three lengths: the third is the negative of `γ (v + r)`, `γ v` is `±1`, and
`γ (v + r)`, differing from it, is `0` or its negative. -/
lemma fit_colors {d : ℕ} {γ : ZMod d → ℤ} (hodd : ∀ r, γ (-r) = -γ r)
    (hval : ∀ r, γ r = 0 ∨ γ r = 1 ∨ γ r = -1) {r v h : ℕ} (hhd : h + r + v = d)
    (hγv : γ (v : ZMod d) ≠ 0) (hdiff : γ ((v : ZMod d) + r) ≠ γ (v : ZMod d)) :
    γ (h : ZMod d) = - γ ((v : ZMod d) + r) ∧ (γ (v : ZMod d) = 1 ∨ γ (v : ZMod d) = -1) ∧
      (γ ((v : ZMod d) + r) = 0 ∨ γ ((v : ZMod d) + r) = - γ (v : ZMod d)) := by
  have hg : γ (v : ZMod d) = 1 ∨ γ (v : ZMod d) = -1 := by
    rcases hval v with h1 | h1 | h1
    · exact absurd h1 hγv
    · exact Or.inl h1
    · exact Or.inr h1
  refine ⟨?_, hg, ?_⟩
  · rw [← hodd]
    congr 1
    have : ((h + r + v : ℕ) : ZMod d) = 0 := by
      rw [hhd]; exact ZMod.natCast_self d
    push_cast at this
    linear_combination this
  · rcases hval ((v : ZMod d) + r) with h1 | h1 | h1
    · exact Or.inl h1
    · right; rcases hg with hg | hg <;> first | exact absurd (h1.trans hg.symm) hdiff | linarith
    · right; rcases hg with hg | hg <;> first | exact absurd (h1.trans hg.symm) hdiff | linarith

/-- `lem:contacts`, one residue class: a fitted triple (`eq:fitted`), or a constant difference on
the residue class `r` of a blank residue, `r + v < d`, with a colored `v`, `γ (v + r) ≠ γ v`.

  **Differs from the paper's route.** Explicit integer formulas for the counts of the six orders
  of the three inserted lengths replace the bijections between the middle families. -/
lemma class_A_fitted {d k : ℕ} {γ : ZMod d → ℤ} {X Y : Finset ℕ} (W : WinData d k γ X Y)
    {r v : ℕ} (hr0 : 0 < r) (hv0 : 0 < v) (hrv : r + v < d)
    (hγr : γ (r : ZMod d) = 0) (hγv : γ (v : ZMod d) ≠ 0)
    (hdiff : γ ((v : ZMod d) + r) ≠ γ (v : ZMod d)) :
    (∃ u, u < k ∧ FitGood d k X Y r v u) ∨
    (∃ κ : ℤ, ∀ i, 0 < i → i < d * k → i % d = r → bit X i - bit Y i = κ) := by
  set h := d - r - v with hhdef
  have hh0 : 0 < h := by omega
  have hhd : h < d := by omega
  -- the colors
  obtain ⟨hγh, hg, hs⟩ := fit_colors W.hodd W.hval (by omega : h + r + v = d) hγv hdiff
  set g := γ (v : ZMod d) with hgdef
  have hrv_ne : r ≠ v := fun he => hγv (by rw [hgdef, ← he]; exact hγr)
  -- the value of the difference on the class, independent of `u`
  by_cases hex : ∃ u, u < k ∧ FitGood d k X Y r v u
  · exact Or.inl hex
  right
  refine ⟨if γ (h : ZMod d) = 0 then bit Y h - bit X h else 0, ?_⟩
  intro i hi0 hik hir
  obtain ⟨u, hu⟩ : ∃ u, i = r + u * d := ⟨i / d, by
    have := Nat.mod_add_div i d
    rw [hir] at this; linarith [Nat.mul_comm d (i / d)]⟩
  have huk : u < k := by
    by_contra hh'
    have : d * k ≤ u * d := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  set j := v + (k - 1 - u) * d with hjdef
  obtain ⟨hsum, ndi, ndj, ndh, ndij, ndih, ndjh⟩ :=
    fit_lengths hr0 hv0 hrv huk hu hjdef hhdef
  have hi0 : 0 < i := by omega
  have hj0 : 0 < j := by have : 0 < v := hv0; omega
  have hjd : j % d = v := mod_add_mul (by omega)
  have hmi : d * k - i = j + h := by omega
  have hmj : d * k - j = i + h := by omega
  have hmh : d * k - h = i + j := by omega
  have hγi : γ (i : ZMod d) = 0 := by rw [hu, cast_add_mul]; exact hγr
  have hγj : γ (j : ZMod d) = g := by rw [hjdef, cast_add_mul]
  have hij : i ≠ j := fun he => hrv_ne (by rw [← hir, he, hjd])
  have ri := W.hC i hi0 (by omega) ndi
  have rj := W.hC j hj0 (by omega) ndj
  have rh := W.hC h hh0 (by omega) ndh
  rw [hγi] at ri
  rw [hγj] at rj
  have good : ∀ B : Multiset ℕ, B = {i, j, h} → OffGridSub d (d * k) B →
      ((mult (d * k) Y B : ℤ) - mult (d * k) X B = 1 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = -1 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = 2 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = -2) → False := by
    intro B hB ho hd'
    apply hex
    have hfit : fitB d k r v u = {i, j, h} := by unfold fitB; rw [hu]
    refine ⟨u, huk, ?_⟩
    unfold FitGood
    rw [hfit, ← hB]
    exact ⟨ho, hd'⟩
  have fin : ∀ (D : ℤ) (E : Prop), (D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2 ∨ E) →
      ¬ (D = 1 ∨ D = -1 ∨ D = 2 ∨ D = -2) → E := by
    intro D E h1 h2; tauto
  by_cases hγh0 : γ (h : ZMod d) = 0
  · -- the third length is blank
    rw [ite_eq_left hγh0]
    rw [hγh0] at rh
    have hjh : j ≠ h := fun he => hγv (by
      have : v = h := by rw [← hjd, he, Nat.mod_eq_of_lt hhd]
      rw [hgdef, this]; exact hγh0)
    by_cases hih : i = h
    · -- `i = h`: the multiset `{j, h, h}`
      have hsum' : j + h + h = d * k := by omega
      have hD := triple_H1' W.hX W.hY hj0 hh0 hsum' hjh hg rh rj
      have ndhh : ¬ d ∣ h + h := by
        have e : h + h = i + h := by rw [hih]
        rw [e]; exact ndih
      have hE := fin _ _ hD (good {h, h, j}
        (by rw [hih]; ext z; simp [Multiset.count_cons, Multiset.count_singleton]; omega)
        (offGridSub_three (by omega) ndh ndh ndj ndhh (by rwa [Nat.add_comm] at ndjh)
          (by rwa [Nat.add_comm] at ndjh)))
      rw [hih]; linarith only [hE]
    · have hD := triple_H1 W.hX W.hY hi0 hj0 hh0 hsum hij hih hjh hg ri rh rj
      exact fin _ _ hD (good {i, j, h} rfl
        (offGridSub_three hsum ndi ndj ndh ndij ndih ndjh))
  · -- the third length has the color of `j`
    rw [ite_eq_right hγh0]
    have hγhg : γ (h : ZMod d) = g := by
      rcases hs with hs | hs
      · exfalso; apply hγh0; rw [hγh, hs]; simp
      · rw [hγh, hs]; ring
    rw [hγhg] at rh
    by_cases hjh : j = h
    · have hsum' : i + j + j = d * k := by omega
      have hD := triple_H2' W.hX W.hY hi0 hj0 hsum' hij hg ri rj
      have ndjj : ¬ d ∣ j + j := by
        have e : j + j = j + h := by rw [hjh]
        rw [e]; exact ndjh
      have hE := fin _ _ hD (good {j, j, i}
        (by rw [← hjh]; ext z; simp [Multiset.count_cons, Multiset.count_singleton]; omega)
        (offGridSub_three (by omega) ndj ndj ndi ndjj (by rwa [Nat.add_comm] at ndij)
        (by rwa [Nat.add_comm] at ndij)))
      linarith only [hE]
    · have hih : i ≠ h := fun he => by
        have : r = h := by rw [← hir, he, Nat.mod_eq_of_lt hhd]
        apply hγv
        have e1 : g = γ (h : ZMod d) := hγhg.symm
        rw [e1, ← this]; exact hγr
      have hD := triple_H2 W.hX W.hY hi0 hj0 hh0 hsum hij hih hjh hg ri rh rj
      have hE := fin _ _ hD (good {i, j, h} rfl
        (offGridSub_three hsum ndi ndj ndh ndij ndih ndjh))
      linarith only [hE]


/-- A fitted triple, or a constant difference on the residue class `r` of a blank residue. -/
lemma class_blank_fitted {d k : ℕ} [NeZero d] {γ : ZMod d → ℤ} {X Y : Finset ℕ}
    (W : WinData d k γ X Y)
    (hper : ∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) {r : ℕ} (hr0 : 0 < r) (hrd : r < d)
    (hγr : γ (r : ZMod d) = 0) :
    FitHit d k γ X Y ∨
    (∃ κ : ℤ, ∀ i, 0 < i → i < d * k → i % d = r → bit X i - bit Y i = κ) := by
  obtain ⟨v0, hvc, hvd⟩ := exists_colored hper hr0 hrd
  have hvcast : ((v0.val : ℕ) : ZMod d) = v0 := ZMod.natCast_zmod_val v0
  have hvlt : v0.val < d := ZMod.val_lt v0
  rw [← hvcast] at hvc hvd
  generalize v0.val = v at hvc hvd hvlt hvcast
  have hγ0 : γ 0 = 0 := by
    have := W.hodd 0
    simp at this; omega
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · exfalso; apply hvc; rw [h0]; simpa using hγ0
    · exact h0
  have hcast : ∀ a : ℕ, (((d - a : ℕ)) : ZMod d) = -(a : ZMod d) → True := fun _ _ => trivial
  have hcastneg : ∀ a : ℕ, a ≤ d → (((d - a : ℕ)) : ZMod d) = -(a : ZMod d) := by
    intro a ha
    have : (((d - a + a : ℕ)) : ZMod d) = 0 := by
      rw [Nat.sub_add_cancel ha]; exact ZMod.natCast_self d
    push_cast [Nat.cast_add] at this
    linear_combination this
  rcases lt_trichotomy (r + v) d with hlt | heq | hgt
  · rcases class_A_fitted W hr0 hv0 hlt hγr hvc hvd with ⟨u, huk, hg⟩ | hc
    · exact Or.inl ⟨r, v, u, ⟨hr0, hv0, hlt, hγr, hvc, hvd⟩, huk, hg⟩
    · exact Or.inr hc
  · exfalso
    have : (v : ZMod d) + r = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod d) (by omega : v + r = d)
      rw [Nat.cast_add, ZMod.natCast_self] at this; exact this
    have hrneg : (r : ZMod d) = -(v : ZMod d) := by linear_combination this
    apply hvc
    have := W.hodd (v : ZMod d)
    rw [← hrneg, hγr] at this
    omega
  · -- reflect: `r' = d - r`, `v' = d - v`
    have hr'0 : 0 < d - r := by omega
    have hv'0 : 0 < d - v := by omega
    have hlt' : (d - r) + (d - v) < d := by omega
    have hγr' : γ (((d - r : ℕ)) : ZMod d) = 0 := by
      rw [hcastneg r hrd.le, W.hodd, hγr]; simp
    have hγv' : γ (((d - v : ℕ)) : ZMod d) ≠ 0 := by
      rw [hcastneg v hvlt.le, W.hodd]; simpa using hvc
    have hdiff' : γ ((((d - v : ℕ)) : ZMod d) + ((d - r : ℕ) : ZMod d)) ≠
        γ (((d - v : ℕ)) : ZMod d) := by
      rw [hcastneg v hvlt.le, hcastneg r hrd.le, ← neg_add, W.hodd, W.hodd]
      intro he
      exact hvd (by linarith)
    rcases class_A_fitted W hr'0 hv'0 hlt' hγr' hγv' hdiff' with ⟨u, huk, hg⟩ | ⟨κ', hκ'⟩
    · exact Or.inl ⟨d - r, d - v, u, ⟨hr'0, hv'0, hlt', hγr', hγv', hdiff'⟩, huk, hg⟩
    · right
      refine ⟨-κ', ?_⟩
      intro i hi0 hik hir
      obtain ⟨u, hu⟩ : ∃ u, i = r + u * d := ⟨i / d, by
        have := Nat.mod_add_div i d
        rw [hir] at this; linarith [Nat.mul_comm d (i / d)]⟩
      have huk : u < k := by
        by_contra hh'
        have : d * k ≤ u * d := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hp : d * k - i = (d - r) + (k - 1 - u) * d := by
        obtain ⟨w, hw⟩ : ∃ w, w = k - 1 - u := ⟨_, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, a = d - r := ⟨_, rfl⟩
        have hk' : k = w + u + 1 := by omega
        have hda : a + r = d := by omega
        rw [← hw, ← ha]
        apply Nat.sub_eq_of_eq_add
        rw [hu, hk']
        have : d * (w + u + 1) = d * w + d * u + d := by ring
        nlinarith [Nat.mul_comm d w, Nat.mul_comm d u]
      have hp0 : 0 < d * k - i := by omega
      have hpk : d * k - i < d * k := by omega
      have hpmod : (d * k - i) % d = d - r := by rw [hp]; exact mod_add_mul (by omega)
      have hndi : ¬ d ∣ i := by rw [hu]; exact not_dvd_add_mul hr0 hrd
      have hγi : γ (i : ZMod d) = 0 := by rw [hu, cast_add_mul]; exact hγr
      obtain ⟨c1, c2⟩ := W.hC i hi0 hik hndi
      rw [hγi] at c1 c2
      have := hκ' (d * k - i) hp0 hpk hpmod
      linarith only [c1, c2, this]


/-- `lem:contacts` for two windows, with the fitted triple. -/
theorem window_contacts_fitted {d k : ℕ} [NeZero d] {γ : ZMod d → ℤ} {X Y : Finset ℕ}
    (W : WinData d k γ X Y) (hper : ∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) :
    FitHit d k γ X Y ∨
    (∀ i i', 0 < i → i < d * k → 0 < i' → i' < d * k → ¬ d ∣ i → i % d = i' % d →
      bit X i - bit Y i = bit X i' - bit Y i') := by
  by_cases hgood : FitHit d k γ X Y
  · exact Or.inl hgood
  right
  -- on each residue class the difference is constant
  have hclass : ∀ i, 0 < i → i < d * k → ¬ d ∣ i →
      ∃ c : ℤ, ∀ i', 0 < i' → i' < d * k → i' % d = i % d → bit X i' - bit Y i' = c := by
    intro i hi0 hik hndi
    have hr0 : 0 < i % d := Nat.pos_of_ne_zero (fun h => hndi (Nat.dvd_of_mod_eq_zero h))
    have hrd : i % d < d := Nat.mod_lt _ (NeZero.pos d)
    have hcastr : ∀ x : ℕ, x % d = i % d → γ (x : ZMod d) = γ ((i % d : ℕ) : ZMod d) := by
      intro x hx
      rw [← ZMod.natCast_mod x d, hx]
    by_cases hγr : γ (((i % d : ℕ)) : ZMod d) = 0
    · rcases class_blank_fitted W hper hr0 hrd hγr with hg | ⟨κ, hκ⟩
      · exact absurd hg hgood
      · exact ⟨κ, fun i' h0 h1 h2 => hκ i' h0 h1 (by rw [h2])⟩
    · refine ⟨0, fun i' h0 h1 h2 => ?_⟩
      have hnd' : ¬ d ∣ i' := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      obtain ⟨c1, c2⟩ := W.hC i' h0 h1 hnd'
      rw [hcastr i' h2] at c1 c2
      rcases W.hval (((i % d : ℕ)) : ZMod d) with h3 | h3 | h3
      · exact absurd h3 hγr
      · rw [h3] at c1 c2
        have a1 := bit_cases X i'
        have a2 := bit_cases Y i'
        have a3 := bit_cases X (d * k - i')
        have a4 := bit_cases Y (d * k - i')
        omega
      · rw [h3] at c1 c2
        have a1 := bit_cases X i'
        have a2 := bit_cases Y i'
        have a3 := bit_cases X (d * k - i')
        have a4 := bit_cases Y (d * k - i')
        omega
  intro i i' hi0 hik hi'0 hi'k hndi hmod
  obtain ⟨c, hc⟩ := hclass i hi0 hik hndi
  rw [hc i hi0 hik rfl, hc i' hi'0 hi'k hmod.symm]


/-! ### For ribbons -/

lemma bit_windowX {m i : ℕ} {F : Finset ℕ} (h0 : 0 < i) (hm : i < m) :
    bit (windowX m F) i = bit F i := by
  unfold bit windowX
  by_cases h : i ∈ F <;> simp [h, h0, hm]

lemma bit_windowY {d t m i : ℕ} {F : Finset ℕ} (h0 : 0 < i) (hm : i < m) :
    bit (windowY d t m F) i = bit F (d * t + i) := by
  unfold bit windowY
  by_cases h : d * t + i ∈ F <;> simp [h, h0, hm]


/-- The total of the fitted triple. -/
lemma fitB_sum {d k r v u : ℕ} (hrv : r + v < d) (huk : u < k) :
    (r + u * d) + (v + (k - 1 - u) * d) + (d - r - v) = d * k := by
  obtain ⟨w, hw⟩ : ∃ w, w = k - 1 - u := ⟨_, rfl⟩
  have hk' : k = w + u + 1 := by omega
  have hdh : (d - r - v) + r + v = d := by omega
  rw [← hw, hk']
  nlinarith

/-- `lem:contacts` for ribbons, with the fitted triple. -/
theorem contacts_fitted {d n : ℕ} {F H : Finset ℕ} {γ : ZMod d → ℤ} (h : LiftHyp d n F H)
    (hγ : ProfileWord d (d * n) F γ) {t : ℕ} (ht : FirstDiffBirth d n F H t) :
    (∃ r v u, FitParams d γ r v ∧ u < n - t ∧
      OffGridSub d (d * (n - t)) (fitB d (n - t) r v u) ∧
      (|(mult (d * n) F (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ)| = 1 ∨
        |(mult (d * n) F (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ)| = 2)) ∨
    (∀ i i', 0 < i → i < d * (n - t) → 0 < i' → i' < d * (n - t) → ¬ d ∣ i → i % d = i' % d →
      bit F i - bit F (d * t + i) = bit F i' - bit F (d * t + i')) := by
  have hd := h.hd
  have hn := h.hn
  have : NeZero d := ⟨hd.ne'⟩
  have htn : t ≤ n - 1 := (births_subset ht.1).2
  have hdt : d * t + d * (n - t) = d * n := by
    rw [← Nat.mul_add]; congr 1; omega
  have hval : ∀ r, γ r = 0 ∨ γ r = 1 ∨ γ r = -1 := by
    intro r
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ZMod d) = r ∧ x < d :=
      ⟨r.val, ZMod.natCast_zmod_val r, ZMod.val_lt r⟩
    rcases hx with ⟨rfl, hxd⟩
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · left; rw [h0]; simpa using hγ.zero
    · have hnd : ¬ d ∣ x := fun hdv => by have := Nat.le_of_dvd h0 hdv; omega
      have hxN : x < d * n := lt_of_lt_of_le hxd (Nat.le_mul_of_pos_right d hn)
      rw [← hγ.prof x h0 hxN hnd]
      have := bit_cases F x
      have := bit_cases F (d * n - x)
      omega
  set k := n - t with hkdef
  have W : WinData d k γ (windowX (d * k) F) (windowY d t (d * k) F) := by
    refine ⟨hγ.odd, hval, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
    intro i hi0 hik hndi
    have hmi : 0 < d * k - i := by omega
    have hmik : d * k - i < d * k := by omega
    refine ⟨?_, ?_⟩
    · rw [bit_windowX hi0 hik, bit_windowY hmi hmik]
      have e : d * t + (d * k - i) = d * n - i := by omega
      rw [e]
      exact hγ.prof i hi0 (by omega) hndi
    · have hp0 : 0 < d * t + i := by omega
      have hpN : d * t + i < d * n := by omega
      have hndp : ¬ d ∣ d * t + i := fun hdv => hndi ((Nat.dvd_add_right (Dvd.intro t rfl)).1 hdv)
      rw [bit_windowY hi0 hik, bit_windowX hmi hmik]
      have e : d * n - (d * t + i) = d * k - i := by omega
      have := hγ.prof (d * t + i) hp0 hpN hndp
      rw [e] at this
      rw [this]
      congr 1
      rw [show d * t + i = i + t * d by ring, cast_add_mul]
  rcases window_contacts_fitted W hγ.least with ⟨r, v, u, hpar, huk, hoff, hD⟩ | hconst
  · left
    refine ⟨r, v, u, hpar, huk, hoff, ?_⟩
    have hins := insertion h ht hoff
    have hε := birthData_eps (mem_births_self ht.1)
    rw [← hkdef] at hins
    rw [hins]
    unfold Dist12 at hD
    rcases hε with he | he <;> rw [he] <;> rcases hD with h1 | h1 | h1 | h1 <;>
      simp [h1]
  · right
    intro i i' hi0 hik hi'0 hi'k hndi hmod
    have := hconst i i' hi0 hik hi'0 hi'k hndi hmod
    rwa [bit_windowX hi0 hik, bit_windowY hi0 hik, bit_windowX hi'0 hi'k,
      bit_windowY hi'0 hi'k] at this


/-- `lem:contacts`, in the window form: from the fitted form `window_contacts_fitted`. -/
theorem window_contacts {d k : ℕ} [NeZero d] {γ : ZMod d → ℤ} {X Y : Finset ℕ}
    (W : WinData d k γ X Y) (hper : ∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) :
    (∃ B : Multiset ℕ, Multiset.card B = 3 ∧ OffGridSub d (d * k) B ∧
      ((mult (d * k) Y B : ℤ) - mult (d * k) X B = 1 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = -1 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = 2 ∨
        (mult (d * k) Y B : ℤ) - mult (d * k) X B = -2)) ∨
    (∀ i i', 0 < i → i < d * k → 0 < i' → i' < d * k → ¬ d ∣ i → i % d = i' % d →
      bit X i - bit Y i = bit X i' - bit Y i') := by
  rcases window_contacts_fitted W hper with ⟨r, v, u, -, -, hoff, hD⟩ | hconst
  · exact Or.inl ⟨fitB d k r v u, by simp [fitB], hoff, hD⟩
  · exact Or.inr hconst

end SkewRibbonCuts
