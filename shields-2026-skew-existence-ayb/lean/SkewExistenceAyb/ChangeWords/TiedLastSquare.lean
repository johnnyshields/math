/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.LastSquare

namespace SkewExistenceAyb.Induction
open Finset

/-- A no-history physical tied square at three safe old sites. -/
theorem Guard.tied_safe_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    {a b c : ℕ} (ha : a ≤ 98) (hb : b ≤ 98) (hc : c ≤ 98)
    (sum : a + b + c = 193)
    (za : X a (96-a) = 0) (zb : X b (96-b) = 0) (zc : X c (96-c) = 0)
    (priv : Guard.layer Y 96 0 c = 0) :
    Guard.layer Y 96 0 a * (X b (97-b) - X (97-c) c) +
      Guard.layer Y 96 0 b * (X a (97-a) - X (97-c) c) = 0 := by
  have h := pol a ha b hb c hc
  rw [G.half_all (a := a) (b := b) (c := c) (s := 1) (by omega),
    G.half_all (a := b) (b := c) (c := a) (s := 1) (by omega),
    G.half_all (a := c) (b := a) (c := b) (s := 1) (by omega)] at h
  have za' : X (96-a) a = 0 := by rw [G.skX, za, neg_zero]
  have zb' : X (96-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (96-c) c = 0 := by rw [G.skX, zc, neg_zero]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, za, zb, zc, za', zb', zc',
    sub_self, zero_mul, priv, mul_zero, add_zero] at h
  rw [G.skX c (97-c), G.skX (97-a) a] at h
  linear_combination -h

/-- The no-history square at an active old site, with the two other
old sites safe and the third leading coefficient private. -/
theorem Guard.tied_unsafe_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    {a b c : ℕ} (ha : a ≤ 96) (hb : b ≤ 96) (hc : c ≤ 96)
    (sum : a + b + c = 193)
    (active : X a (96-a) ≠ 0) (zb : X b (96-b) = 0) (zc : X c (96-c) = 0)
    (priv : Guard.layer Y 96 0 c = 0) :
    Guard.layer Y 96 0 b * (X a (97-a) - X (97-c) c) +
      X a (96-a) * (Guard.layer Y 96 1 b - Guard.layer Y 96 1 (97-c)) = 0 := by
  have old : Guard.layer Y 96 0 a = 0 :=
    (G.active_guard 0 (by norm_num) a (by omega)).1 active
  have zb' : X (96-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (96-c) c = 0 := by rw [G.skX, zc, neg_zero]
  have h := pol a (by omega) b (by omega) c (by omega)
  rw [G.half_all (a := a) (b := b) (c := c) (s := 1) (by omega),
    G.half_all (a := b) (b := c) (c := a) (s := 1) (by omega),
    G.half_all (a := c) (b := a) (c := b) (s := 1) (by omega)] at h
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, zb, zc, zb', zc', sub_self, zero_mul, priv, old, mul_zero, add_zero] at h
  have sk := G.layer_skew (s := 1) (c := c) (by omega)
  simp only [Nat.reduceAdd] at sk
  rw [G.skX c (97-c), G.skX (97-a) a, G.skX (96-a) a, sk] at h
  linear_combination -h

/-- Leading coefficients at the grid sites used for the far landing. -/
theorem Profile.tied_grid_values {X Y : ℕ → ℕ → HField} {d : ℕ} {W : ℤ → HField}
    (P : Profile Y 96 96 24 6 6 d W) (G : Guard X Y 96 96 1 24) :
    Guard.layer Y 96 0 78 = -Guard.layer Y 96 0 90 ∧
    Guard.layer Y 96 0 54 = -Guard.layer Y 96 0 90 ∧
    Guard.layer Y 96 0 42 = Guard.layer Y 96 0 90 ∧
    Guard.layer Y 96 0 84 = 0 ∧ Guard.layer Y 96 0 60 = 0 ∧
    Guard.layer Y 96 0 36 = 0 ∧ Guard.layer Y 96 0 96 = 0 := by
  have diag (j : ℕ) (pos : 0 < j) (lt : j < 96) :
      Guard.layer Y 96 0 j = W j := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), P.diag j (by omega) (by omega)]
  have h90 := diag 90 (by omega) (by omega)
  have h78 := diag 78 (by omega) (by omega)
  have h54 := diag 54 (by omega) (by omega)
  have h42 := diag 42 (by omega) (by omega)
  have h84 := diag 84 (by omega) (by omega)
  have h60 := diag 60 (by omega) (by omega)
  have h36 := diag 36 (by omega) (by omega)
  have per78 := P.per.int_mul (-3) 78
  have per90 := P.per.int_mul (-3) 90
  have per54 := P.per.int_mul (-2) 54
  have per42 := P.per.int_mul (-1) 42
  have per84 := P.per.int_mul (-3) 84
  have per60 := P.per.int_mul (-2) 60
  have per36 := P.per.int_mul (-1) 36
  norm_num at per78 per90 per54 per42 per84 per60 per36
  have odd6 := P.odd 6
  have odd12 := P.odd 12
  norm_num only [Int.reduceSub] at odd6 odd12
  have z12 : W 12 = 0 := by
    have h : (2 : HField) * W 12 = 0 := by linear_combination odd12 + per84
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have z96 : Guard.layer Y 96 0 96 = 0 := G.layer_rows (by right; norm_num)
  rw [h78, h54, h42, h84, h60, h36, h90]
  constructor
  · linear_combination -per78 + odd6
  constructor
  · linear_combination -per54 + odd6
  constructor
  · linear_combination -per42 + per90
  constructor
  · linear_combination -per84 + z12
  constructor
  · linear_combination -per60 + z12
  constructor
  · linear_combination -per36 + z12
  · exact z96

/-- Actual safe-grid landing at the far active shift, and the intermediate
sites needed by the two subsequent physical probe steps. -/
theorem Guard.tied_far_safe_grid {X Y : ℕ → ℕ → HField}
    {d : ℕ} {W : ℤ → HField} (G : Guard X Y 96 96 1 24)
    (P : Profile Y 96 96 24 6 6 d W)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (support : ∀ j, Y j (96-j) ≠ 0 → 6 ∣ j)
    (anchor : Guard.layer Y 96 0 90 ≠ 0) :
    X 66 31 = X 96 1 ∧ X 42 55 = X 96 1 ∧ X 18 79 = X 96 1 := by
  obtain ⟨c78, c54, c42, c84, c60, c36, c96⟩ := P.tied_grid_values G
  have old (j : ℕ) (hj : j ≤ 96) (off : ¬24 ∣ j) : X j (96-j) = 0 := by
    by_contra ne
    exact off (G.supp j hj ne)
  have priv (j : ℕ) (hj : j ≤ 96) (off : ¬6 ∣ j) : Guard.layer Y 96 0 j = 0 := by
    by_contra ne
    have actual : Y j (96-j) ≠ 0 := by
      unfold Guard.layer at ne
      simpa [hj] using ne
    exact off (support j actual)
  have sq (a b c : ℕ) (ha : a ≤ 96) (hb : b ≤ 96) (hc : c ≤ 96)
      (sum : a+b+c = 193) (oa : ¬24 ∣ a) (ob : ¬24 ∣ b)
      (oc : ¬24 ∣ c) (pc : ¬6 ∣ c) :=
    G.tied_safe_square pol (by omega) (by omega) (by omega) sum
      (old a ha oa) (old b hb ob) (old c hc oc) (priv c hc pc)
  have s1 := sq 90 84 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2 := sq 78 84 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 := sq 90 54 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s4 := sq 90 60 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s5 := sq 78 60 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s6 := sq 90 42 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s7 := sq 78 36 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.reduceSub, c78, c54, c42, c84, c60, c36,
    mul_zero, zero_mul, add_zero] at s1 s2 s3 s4 s5 s6 s7
  have e1 : X 84 13 = X 78 19 := sub_eq_zero.mp ((mul_eq_zero.mp s1).resolve_left anchor)
  have e2 : X 84 13 = X 66 31 := sub_eq_zero.mp ((mul_eq_zero.mp s2).resolve_left (neg_ne_zero.mpr anchor))
  have e3 : X 54 43 = X 90 7 := by
    have h : Guard.layer Y 96 0 90 * (X 54 43 - X 90 7) = 0 := by linear_combination s3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left anchor)
  have e4 : X 60 37 = X 54 43 := sub_eq_zero.mp ((mul_eq_zero.mp s4).resolve_left anchor)
  have e5 : X 60 37 = X 42 55 := sub_eq_zero.mp ((mul_eq_zero.mp s5).resolve_left (neg_ne_zero.mpr anchor))
  have e6 : X 36 61 = X 90 7 := by
    have h : Guard.layer Y 96 0 90 * (2 * (X 36 61 - X 90 7)) = 0 := by
      rw [← e5, e4, e3] at s6
      linear_combination -s6
    have h' := (mul_eq_zero.mp h).resolve_left anchor
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left two_ne_zero))
  have e7 : X 36 61 = X 18 79 := sub_eq_zero.mp ((mul_eq_zero.mp s7).resolve_left (neg_ne_zero.mpr anchor))
  have base : X 96 1 = X 90 7 := by
    have z96 : X 96 (96-96) = 0 := by rw [Nat.sub_self, G.skX, G.rowX, neg_zero]
    have raw := G.tied_safe_square pol (a := 90) (b := 96) (c := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (old 90 (by norm_num) (by norm_num)) z96
      (old 7 (by norm_num) (by norm_num)) (priv 7 (by norm_num) (by norm_num))
    norm_num only [Nat.reduceSub, c96, zero_mul, add_zero] at raw
    exact sub_eq_zero.mp ((mul_eq_zero.mp raw).resolve_left anchor)
  have e78 : X 78 19 = X 90 7 := by
    have raw := G.tied_safe_square pol (a := 90) (b := 78) (c := 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (old 90 (by norm_num) (by norm_num)) (old 78 (by norm_num) (by norm_num))
      (old 25 (by norm_num) (by norm_num)) (priv 25 (by norm_num) (by norm_num))
    norm_num only [Nat.reduceSub, c78] at raw
    have h : Guard.layer Y 96 0 90 * (X 78 19 - X 90 7) = 0 := by linear_combination raw
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left anchor)
  constructor
  · exact e2.symm.trans (e1.trans (e78.trans base.symm))
  constructor
  · exact e5.symm.trans (e4.trans (e3.trans base.symm))
  · exact e7.symm.trans (e6.trans base.symm)

/-- The far tied active square, from the original probe and the previously
paid first active step.  No positive earlier ages enter. -/
theorem Guard.tied_far_from_original_probe {X Y : ℕ → ℕ → HField}
    {d : ℕ} {W : ℤ → HField} (G : Guard X Y 96 96 1 24)
    (P : Profile Y 96 96 24 6 6 d W)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (support : ∀ j, Y j (96-j) ≠ 0 → 6 ∣ j)
    (active : X 24 72 ≠ 0) (anchor : Guard.layer Y 96 0 90 ≠ 0)
    (paid : X 72 25 = X 96 1)
    (probe : Guard.layer Y 96 1 90 = Guard.layer Y 96 1 66) :
    Guard.layer Y 96 1 90 = Guard.layer Y 96 1 18 ∧ X 24 73 = X 96 1 := by
  obtain ⟨safe66, safe42, safe18⟩ := G.tied_far_safe_grid P pol support anchor
  have old (j : ℕ) (hj : j ≤ 96) (off : ¬24 ∣ j) : X j (96-j) = 0 := by
    by_contra ne
    exact off (G.supp j hj ne)
  have priv (j : ℕ) (hj : j ≤ 96) (off : ¬6 ∣ j) : Guard.layer Y 96 0 j = 0 := by
    by_contra ne
    have actual : Y j (96-j) ≠ 0 := by
      unfold Guard.layer at ne
      simpa [hj] using ne
    exact off (support j actual)
  have active' : X 72 24 ≠ 0 := by
    rw [G.skX 72 24]
    exact neg_ne_zero.mpr active
  have s1 := G.tied_unsafe_square pol (a := 72) (b := 66) (c := 55)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using active') (old 66 (by norm_num) (by norm_num))
    (old 55 (by norm_num) (by norm_num)) (priv 55 (by norm_num) (by norm_num))
  have s2 := G.tied_unsafe_square pol (a := 72) (b := 42) (c := 79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using active') (old 42 (by norm_num) (by norm_num))
    (old 79 (by norm_num) (by norm_num)) (priv 79 (by norm_num) (by norm_num))
  norm_num only [Nat.reduceSub, paid, safe42, safe18, sub_self, mul_zero, zero_add] at s1 s2
  have p1 : Guard.layer Y 96 1 66 = Guard.layer Y 96 1 42 :=
    sub_eq_zero.mp ((mul_eq_zero.mp s1).resolve_left active')
  have p2 : Guard.layer Y 96 1 42 = Guard.layer Y 96 1 18 :=
    sub_eq_zero.mp ((mul_eq_zero.mp s2).resolve_left active')
  have long := probe.trans (p1.trans p2)
  have far := G.tied_unsafe_square pol (a := 24) (b := 90) (c := 79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using active) (old 90 (by norm_num) (by norm_num))
    (old 79 (by norm_num) (by norm_num)) (priv 79 (by norm_num) (by norm_num))
  norm_num only [Nat.reduceSub, long, safe18, sub_self, mul_zero, add_zero] at far
  exact ⟨long, sub_eq_zero.mp ((mul_eq_zero.mp far).resolve_left anchor)⟩

end SkewExistenceAyb.Induction
