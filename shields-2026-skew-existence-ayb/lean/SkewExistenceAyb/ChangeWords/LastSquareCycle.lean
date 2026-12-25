/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.LastSquare

namespace SkewExistenceAyb.Induction.Data

open Finset SkewExistenceAyb.ChangeWords

variable {X Y : ℕ → ℕ → HField}

/-- The actual leading coefficients on the two first-cycle representatives. -/
theorem positive_grid_small_lead (G : Guard X Y 96 90 1 24)
    (leading_zero : Guard.layer Y 90 0 87 = 0) {x : ℤ} (x0 : 0 ≤ x) (x2 : x < 2) :
    positiveGridC Y 0 x = 0 := by
  have xs : x = 0 ∨ x = 1 := by omega
  rcases xs with rfl | rfl
  · change Y 90 0 = 0
    rw [G.skY, G.rows 0 (by omega), neg_zero]
  · change Y 87 3 = 0
    change Y 87 3 = 0 at leading_zero
    exact leading_zero

/-- Both actual normalized grades satisfy the uniformly quantified small
square; the earlier grade uses only the actual leading-grid zeros. -/
theorem positive_grid_small_squares (G : Guard X Y 96 90 1 24)
    (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (leading_zero : Guard.layer Y 90 0 87 = 0) :
    ∀ w, 1 ≤ w → w ≤ 2 → ∀ x y : ℤ, 0 ≤ x → x < 2 → 0 ≤ y → y < 2 →
      positiveGridC Y 0 x * (positiveGridW X w y - positiveGridW X w (x + y))
        + positiveGridC Y 0 y * (positiveGridW X w x - positiveGridW X w (x + y))
        + ∑ j ∈ Ico 1 w, (positiveGridC Y j x *
            (positiveGridW X (w - j) y - positiveGridW X (w - j) (x + y + j))
          + positiveGridC Y j y *
            (positiveGridW X (w - j) x - positiveGridW X (w - j) (x + y + j))) = 0 := by
  intro w w1 w2 x y x0 x2 y0 y2
  have cases : w = 1 ∨ w = 2 := by omega
  rcases cases with rfl | rfl
  · rw [positive_grid_small_lead G leading_zero x0 x2,
      positive_grid_small_lead G leading_zero y0 y2]
    simp
  · have h := positive_grid_first_block_grade_two G L pol lower x0 x2 y0 y2
    simpa only [sum_Ico_eq_sum_range, Nat.reduceSub, sum_range_succ, sum_range_zero,
      zero_add, Nat.add_zero, Nat.cast_one] using h

/-- The corrected landing adapter applied to the actual padded physical
arrays at both earlier grades.  The only earlier cyclic input is the actual
`Per` field on the fitted grid. -/
theorem positive_grid_corrected_earlier (G : Guard X Y 96 90 1 24)
    (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (leading_zero : Guard.layer Y 90 0 87 = 0)
    (earlier : Per X 96 90 6 3 2 98 0) :
    ∀ w ≤ 2, ∀ j, 0 < j → j < w → ∀ x : ZMod 2,
      positiveGridC Y j (x.val : ℤ) ≠ 0 → ∀ g : ZMod 2,
        F X 96 90 6 3 2 0 (g + (x + j)) = F X 96 90 6 3 2 0 g := by
  let f : ℕ → ZMod 2 → HField := fun _ => F X 96 90 6 3 2 0
  have h := corrected_small_cycle_shifts (n := 30) (q := 2) (H := 2) (c := 0) (ct := 1)
    (N := 2) (positiveGridC Y) (positiveGridW X) f
    (by intro w hw wN; unfold top; omega)
    (by intro x x0 x2; exact positive_grid_small_lead G leading_zero x0 x2)
    (positive_grid_C_skew G)
    (by
      intro a w a1 aw wN z zl zt
      have aeq : a = 1 := by omega
      subst a
      have lo : -2 ≤ z := by omega
      have hi : z ≤ 29 := by
        unfold top at zt
        omega
      exact positive_grid_earlier_cycle earlier lo hi)
    (by intro a a1 act; omega)
    (by intro a a1 act; omega)
    (positive_grid_small_squares G L pol lower leading_zero)
  simpa only [f] using h

/-- The earlier mixed cycle is produced by the zero-grade induction: its
competing layer is off the modulus and vanishes. -/
theorem positive_grid_zero_grade_per (D : Data X Y 96 90 24 6 3 2 6 98) :
    Per X 96 90 6 3 2 98 0 := by
  have ih : Below X Y 96 90 6 3 2 98 0 := by
    intro w hw
    omega
  have gone : ∀ d, V Y 90 (2 + 0) d = 0 :=
    D.layer_gone (w := 0) (by norm_num) (by norm_num)
  have good : Good X Y 96 90 6 3 2 98 0 :=
    D.good_at (by norm_num) (by norm_num) ih
      (fun y qy yH yn => D.q_constant (by norm_num) (by norm_num) ih gone qy yH yn)
  exact good.1

/-- The leading second probe is zero because the actual leading support lies
on the six-grid. -/
theorem positive_grid_leading_zero (D : Data X Y 96 90 24 6 3 2 6 98) :
    Guard.layer Y 90 0 87 = 0 := by
  by_contra ne
  have physical : Y 87 3 ≠ 0 := by
    unfold Guard.layer at ne
    rw [ite_eq_left (by omega), show 90 + 0 - 87 = 3 by omega] at ne
    exact ne
  have h := D.leadq 87 (by simpa only [Nat.reduceSub] using physical)
  norm_num at h

/-- The corrected landing adapter on the actual earlier cycle, with the
preceding `Per` and leading-grid premise both produced by `Data`. -/
theorem positive_grid_corrected_from_data (D : Data X Y 96 90 24 6 3 2 6 98) :
    ∀ w ≤ 2, ∀ j, 0 < j → j < w → ∀ x : ZMod 2,
      positiveGridC Y j (x.val : ℤ) ≠ 0 → ∀ g : ZMod 2,
        F X 96 90 6 3 2 0 (g + (x + j)) = F X 96 90 6 3 2 0 g :=
  positive_grid_corrected_earlier D.guard D.gcd D.pol D.lower D.positive_grid_leading_zero
    D.positive_grid_zero_grade_per

/-- The actual terminal square uses the produced earlier cycle, including
sum-only skew completion at the true zero exponent. -/
theorem positive_grid_terminal_from_data (D : Data X Y 96 90 24 6 3 2 6 98) :
    positiveGridC Y 0 13 * (positiveGridW X 2 16 - positiveGridW X 2 29)
      + positiveGridC Y 0 16 * (positiveGridW X 2 13 - positiveGridW X 2 29)
      + positiveGridC Y 1 16 * (positiveGridW X 1 13 - positiveGridW X 1 16) = 0 :=
  positive_grid_terminal_from_earlier D.guard D.gcd D.pol D.lower D.positive_grid_zero_grade_per

end SkewExistenceAyb.Induction.Data

namespace SkewExistenceAyb.Induction

open Finset

/-- A physical grid square needs only the fitted private history at its
third leg.  No global below-`q` grid, divisibility modulus, or bound `w<q`
is used in its extraction. -/
theorem Guard.negative_square_sparse {X Y : ℕ → ℕ → HField} {m n p r w M a b c : ℕ}
    (G : Guard X Y m n 1 p)
    (private_zero : ∀ t ≤ w, Guard.layer Y n t c = 0)
    (off : X c (m - c) = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a + b + c = m + n + (r + w))
    (safe : (X a (m - a) = 0 ∧ X b (m - b) = 0) ∨ ∀ d, Guard.layer Y n (r + w) d = 0) :
    ∑ s ∈ range (w + 1),
      (Guard.layer Y n s a
          * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c)
        + Guard.layer Y n s b
          * (X a (m + r + (w - s) - a) - X (m + r + (w - s) - c) c)) = 0 := by
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have lead : ∀ d, X d (m - d) = 0 → X (m - d) d = 0 := fun d z => by
    rw [G.skX, z, neg_zero]
  have mid : ∀ u d, 0 < u → u < r → X (m + u - d) d = 0 ∧ X d (m + u - d) = 0 := by
    intro u d u0 ur
    rcases le_or_gt d (m + u) with h | h
    · exact ⟨lower _ _ (by omega) (by omega), lower _ _ (by omega) (by omega)⟩
    · rw [Nat.sub_eq_zero_of_le h.le]
      exact ⟨G.rowX _, row0 _⟩
  have dead : ∑ i ∈ range (b + 1), X a i * Y (b - i) c
      + ∑ i ∈ range (a + 1), X i b * Y c (a - i) = 0 := by
    rw [G.half_all sum]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rcases safe with ⟨safea, safeb⟩ | gone
      · rw [Nat.add_zero, lead b safeb, safea, sub_zero, zero_mul]
      · rw [Nat.sub_zero, gone c, mul_zero]
    rcases lt_or_ge u r with c1 | c1
    · rw [(mid u b u0 c1).1, (mid u a u0 c1).2, sub_zero, zero_mul]
    rw [private_zero _ (by omega), mul_zero]
  have half : ∀ a' b' c' : ℕ, a' + b' + c' = m + n + (r + w) →
      ((X a' (m - a') = 0 ∧ X b' (m - b') = 0) ∨ ∀ d, Guard.layer Y n (r + w) d = 0) →
      ∑ i ∈ range (b' + 1), X a' i * Y (b' - i) c' + ∑ i ∈ range (a' + 1), X i b' * Y c' (a' - i)
        = ∑ s ∈ range (w + 1),
          (X (m + r + (w - s) - b') b' - X a' (m + r + (w - s) - a'))
            * Guard.layer Y n s c' := by
    intro a' b' c' sum' z
    rw [G.half_all sum', show r + w + 1 = r + (w + 1) by omega, sum_range_add]
    have low : ∑ u ∈ range r, (X (m + u - b') b' - X a' (m + u - a'))
        * Guard.layer Y n (r + w - u) c' = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [mem_range] at hu
      rcases Nat.eq_zero_or_pos u with rfl | u0
      · rcases z with ⟨za, zb⟩ | gone
        · rw [Nat.add_zero, lead b' zb, za, sub_zero, zero_mul]
        · rw [Nat.sub_zero, gone c', mul_zero]
      · rw [(mid u b' u0 hu).1, (mid u a' u0 hu).2, sub_zero, zero_mul]
    rw [low, zero_add, ← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have e : w + 1 - 1 - s = w - s := by omega
    rw [e, show r + w - (r + (w - s)) = s by omega,
      show m + (r + (w - s)) = m + r + (w - s) by omega]
  have pol' := pol a aM b bM c cM
  rw [dead, zero_add, half b c a (by omega) (safe.imp (fun h => ⟨h.2, off⟩) id),
    half c a b (by omega) (safe.imp (fun h => ⟨off, h.1⟩) id),
    ← sum_add_distrib] at pol'
  rw [← neg_eq_zero, ← sum_neg_distrib, ← pol']
  refine sum_congr rfl fun s _ => ?_
  rw [G.skX a (m + r + (w - s) - a), G.skX c (m + r + (w - s) - c)]
  ring

/-- The terminal physical square with only its two fitted sparse-history
vanishing conditions.  The terminal leg is beyond every older layer, so its
private-history condition is a true zero and needs no global grid. -/
theorem Guard.noncoincident_terminal_sparse {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (sparse : ∀ s, 0 < s → s < 3 → Guard.layer Y 90 s 51 = 0 ∧ Guard.layer Y 90 s 42 = 0) :
    Guard.layer Y 90 0 51 * (X 42 59 - X 3 98)
      + Guard.layer Y 90 0 42 * (X 51 50 - X 3 98)
      + Guard.layer Y 90 3 51 * (X 42 56 - X 0 98)
      + Guard.layer Y 90 3 42 * (X 51 47 - X 0 98) = 0 := by
  have za : X 51 45 = 0 := by
    by_contra ne
    have h := G.supp 51 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have zb : X 42 54 = 0 := by
    by_contra ne
    have h := G.supp 42 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have priv : ∀ t ≤ 3, Guard.layer Y 90 t 98 = 0 := by
    intro t ht
    unfold Guard.layer
    rw [ite_eq_right (by omega)]
  have off : X 98 (96 - 98) = 0 := by
    rw [show 96 - 98 = 0 by omega, G.skX, G.rowX, neg_zero]
  have sq := G.negative_square_sparse (r := 2) (w := 3)
    (M := 98) (a := 51) (b := 42) (c := 98) priv off pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using zb⟩)
  have z1 := sparse 1 (by omega) (by omega)
  have z2 := sparse 2 (by omega) (by omega)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1.1, z1.2, z2.1, z2.2, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  linear_combination sq

/-- The completed non-tie terminal square, using only the fitted sparse
history and an earlier cyclic read at the actual site `48`. -/
theorem Guard.noncoincident_terminal_completed_sparse {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (sparse : ∀ s, 0 < s → s < 3 → Guard.layer Y 90 s 51 = 0 ∧ Guard.layer Y 90 s 42 = 0)
    (per : Data.Per X 96 90 6 3 2 98 0) :
    Data.positiveGridC Y 0 13 * (Data.positiveGridW X 2 16 - Data.positiveGridW X 2 29)
      + Data.positiveGridC Y 0 16 * (Data.positiveGridW X 2 13 - Data.positiveGridW X 2 29)
      + Data.positiveGridC Y 1 16 *
        (Data.positiveGridW X 1 13 - Data.positiveGridW X 1 16) = 0 := by
  have raw := G.noncoincident_terminal_sparse pol lower sparse
  change Y 51 39 * (X 42 59 - X 3 98) + Y 42 48 * (X 51 50 - X 3 98)
      + Y 51 42 * (X 42 56 - X 0 98) + Y 42 51 * (X 51 47 - X 0 98) = 0 at raw
  have physical :
      Data.positiveGridC Y 0 13 * (Data.positiveGridW X 2 16 - Data.positiveGridW X 2 29)
        + Data.positiveGridC Y 0 16 * (Data.positiveGridW X 2 13 - Data.positiveGridW X 2 29)
        + (Data.positiveGridC Y 1 13 * (Data.positiveGridW X 1 16 - Data.positiveGridW X 1 30)
          + Data.positiveGridC Y 1 16 *
            (Data.positiveGridW X 1 13 - Data.positiveGridW X 1 30)) = 0 := by
    change Y 51 39 * (X 42 59 - X 3 98) + Y 42 48 * (X 51 50 - X 3 98)
        + (Y 51 42 * (X 42 56 - X 0 98) + Y 42 51 * (X 51 47 - X 0 98)) = 0
    linear_combination raw
  have cycle := Data.positive_grid_earlier_cycle per (x := 16) (by omega) (by omega)
  norm_num only [Int.cast_ofNat] at cycle
  have correction := Data.positive_grid_terminal_completion G (Data.F X 96 90 6 3 2 0 (16 : ZMod 2))
  rw [correction, ← cycle, sub_self, mul_zero, zero_add] at physical
  exact physical

/-- A genuine no-positive-history tied square.  The only retained history is
the leading term; the old active coefficient is kept, and the last layer is
read at its actual skew-mate sites. -/
theorem Guard.tie_no_history_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24) (L : NegativeGcd Y 96 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (ne : X 72 24 ≠ 0) :
    Guard.layer Y 96 0 90 * (X 72 25 - X 66 31)
      + X 72 24 * (Guard.layer Y 96 1 90 - Guard.layer Y 96 1 66) = 0 := by
  have lower : ∀ i j, 96 < i + j → i + j < 96 + 1 → X i j = 0 := by
    intro i j h1 h2
    omega
  have safe : X 90 (96 - 90) = 0 := by
    by_contra h
    have d := G.supp 90 (by norm_num) h
    norm_num at d
  have old : Guard.layer Y 96 0 72 = 0 := by
    apply (G.active_guard 0 (by norm_num) 72 (by norm_num)).1
    simpa only [Nat.reduceSub] using ne
  have sq := G.unsafe_square (q := 6) (l := 3) (r := 1) (w := 0)
    (M := 98) (a := 72) (b := 90) (c := 31) L pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) safe
  have skew := G.layer_skew (s := 1) (c := 31) (by norm_num)
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at skew
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_one, old, zero_mul, zero_add] at sq
  rw [skew] at sq
  linear_combination sq

/-- The same no-history tied square from the single actual private leading
zero at its third leg, with no global grid hypothesis. -/
theorem Guard.tie_no_history_square_sparse {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (active : X 72 24 ≠ 0) (private31 : Guard.layer Y 96 0 31 = 0) :
    Guard.layer Y 96 0 90 * (X 72 25 - X 66 31)
      + X 72 24 * (Guard.layer Y 96 1 90 - Guard.layer Y 96 1 66) = 0 := by
  have z90 : X 90 6 = 0 := by
    by_contra ne
    have h := G.supp 90 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z31 : X 31 65 = 0 := by
    by_contra ne
    have h := G.supp 31 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have old : Guard.layer Y 96 0 72 = 0 := by
    apply (G.active_guard 0 (by norm_num) 72 (by norm_num)).1
    simpa only [Nat.reduceSub] using active
  have h := pol 72 (by norm_num) 90 (by norm_num) 31 (by norm_num)
  rw [G.half_all (a := 72) (b := 90) (c := 31) (s := 1) (by norm_num),
    G.half_all (a := 90) (b := 31) (c := 72) (s := 1) (by norm_num),
    G.half_all (a := 31) (b := 72) (c := 90) (s := 1) (by norm_num)] at h
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero, zero_add,
    private31, old, mul_zero, add_zero] at h
  rw [G.skX 6 90, G.skX 65 31, G.skX 24 72, G.skX 25 72, G.skX 31 66] at h
  rw [z90, z31] at h
  have skew := G.layer_skew (s := 1) (c := 31) (by norm_num)
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at skew
  rw [skew] at h
  linear_combination -h

/-- Safe landing for the concrete tied square.  The only leading-profile
inputs are the two actual active values and the midpoint zero; the three
physical squares are all at safe sites. -/
theorem Guard.tie_no_history_safe_landing {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (c6 : Guard.layer Y 96 0 90 ≠ 0) (c18 : Guard.layer Y 96 0 78 ≠ 0)
    (c12 : Guard.layer Y 96 0 84 = 0)
    (private19 : Guard.layer Y 96 0 19 = 0) (private31 : Guard.layer Y 96 0 31 = 0) :
    X 66 31 = X 96 1 := by
  have lower : ∀ i j, 96 < i + j → i + j < 96 + 1 → X i j = 0 := by
    intro i j h1 h2
    omega
  have off : ∀ a ≤ 96, ¬24 ∣ a → X a (96 - a) = 0 := by
    intro a ha na
    by_contra ne
    exact na (G.supp a ha ne)
  have z78 : X 78 (96 - 78) = 0 := off 78 (by norm_num) (by norm_num)
  have z84 : X 84 (96 - 84) = 0 := off 84 (by norm_num) (by norm_num)
  have z90 : X 90 (96 - 90) = 0 := off 90 (by norm_num) (by norm_num)
  have z96 : X 96 (96 - 96) = 0 := by
    rw [Nat.sub_self, G.skX, G.rowX, neg_zero]
  have c0 : Guard.layer Y 96 0 96 = 0 := G.layer_rows (by right; norm_num)
  have z19 : X 19 (96 - 19) = 0 := off 19 (by norm_num) (by norm_num)
  have z31 : X 31 (96 - 31) = 0 := off 31 (by norm_num) (by norm_num)
  have priv19 : ∀ t ≤ 0, Guard.layer Y 96 t 19 = 0 := by
    intro t ht
    have : t = 0 := by omega
    simpa [this] using private19
  have priv31 : ∀ t ≤ 0, Guard.layer Y 96 t 31 = 0 := by
    intro t ht
    have : t = 0 := by omega
    simpa [this] using private31
  have sq0 := G.negative_square_sparse (r := 1) (w := 0)
    (M := 98) (a := 78) (b := 96) (c := 19) priv19 z19 pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨z78, z96⟩)
  have sq1 := G.negative_square_sparse (r := 1) (w := 0)
    (M := 98) (a := 90) (b := 84) (c := 19) priv19 z19 pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨z90, z84⟩)
  have sq2 := G.negative_square_sparse (r := 1) (w := 0)
    (M := 98) (a := 78) (b := 84) (c := 31) priv31 z31 pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨z78, z84⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_one, c0, c12,
    zero_mul, add_zero, zero_add] at sq0 sq1 sq2
  have h0 : X 96 1 = X 78 19 := sub_eq_zero.1 ((mul_eq_zero.1 sq0).resolve_left c18)
  have h1 : X 84 13 = X 78 19 := sub_eq_zero.1 ((mul_eq_zero.1 sq1).resolve_left c6)
  have h2 : X 84 13 = X 66 31 := sub_eq_zero.1 ((mul_eq_zero.1 sq2).resolve_left c18)
  exact h2.symm.trans (h1.trans h0.symm)

/-- The two local leading-profile facts used by the tied safe landing follow
from the actual periodic, skew leading profile. -/
theorem Profile.tie_no_history_values {Y : ℕ → ℕ → HField} {d : ℕ} {W : ℤ → HField}
    (P : Profile Y 96 96 24 6 6 d W) (c6 : Guard.layer Y 96 0 90 ≠ 0) :
    Guard.layer Y 96 0 78 ≠ 0 ∧ Guard.layer Y 96 0 84 = 0 := by
  have c90 : Guard.layer Y 96 0 90 = W 90 := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), show 96 + 0 - 90 = 6 by omega, P.diag 90 (by omega) (by omega)]
    norm_num
  have c78 : Guard.layer Y 96 0 78 = W 78 := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), show 96 + 0 - 78 = 18 by omega, P.diag 78 (by omega) (by omega)]
    norm_num
  have c84 : Guard.layer Y 96 0 84 = W 84 := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), show 96 + 0 - 84 = 12 by omega, P.diag 84 (by omega) (by omega)]
    norm_num
  have w78 : W 78 = W 6 := by
    have h := P.per.int_mul (-3) 78
    norm_num at h
    exact h.symm
  have w84 : W 84 = W 12 := by
    have h := P.per.int_mul (-3) 84
    norm_num at h
    exact h.symm
  have odd6 := P.odd 6
  have odd12 := P.odd 12
  norm_num only [Int.reduceSub] at odd6 odd12
  have eq : W 78 = -W 90 := by linear_combination w78 + odd6
  have zero : W 84 = 0 := by
    have h : (2 : HField) * W 84 = 0 := by linear_combination w84 + odd12
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  constructor
  · rw [c78, eq]
    exact neg_ne_zero.mpr (by rwa [← c90])
  · rw [c84, zero]

/-- The no-positive-history tied square closes at the active site from the
actual probe equality.  The safe landing and leading-profile facts are
derived rather than assumed. -/
theorem Guard.tie_no_history_complete {X Y : ℕ → ℕ → HField}
    {d : ℕ} {W : ℤ → HField} (G : Guard X Y 96 96 1 24)
    (P : Profile Y 96 96 24 6 6 d W)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (active : X 72 24 ≠ 0) (anchor : Guard.layer Y 96 0 90 ≠ 0)
    (private19 : Guard.layer Y 96 0 19 = 0) (private31 : Guard.layer Y 96 0 31 = 0)
    (probe : Guard.layer Y 96 1 90 = Guard.layer Y 96 1 66) :
    X 72 25 = X 96 1 := by
  obtain ⟨c18, c12⟩ := P.tie_no_history_values anchor
  have safe := G.tie_no_history_safe_landing pol anchor c18 c12 private19 private31
  have square := G.tie_no_history_square_sparse pol active private31
  rw [probe, sub_self, mul_zero, add_zero, safe] at square
  exact sub_eq_zero.1 ((mul_eq_zero.1 square).resolve_left anchor)

/-- The leading six-grid supplies the only two private tests in the concrete
tied argument. -/
theorem tie_no_history_private_from_support {Y : ℕ → ℕ → HField}
    (support : ∀ d, Y d (96 - d) ≠ 0 → 6 ∣ d) :
    Guard.layer Y 96 0 19 = 0 ∧ Guard.layer Y 96 0 31 = 0 := by
  constructor
  · by_contra ne
    have actual : Y 19 (96 - 19) ≠ 0 := by
      unfold Guard.layer at ne
      rw [ite_eq_left (by omega)] at ne
      simpa only [Nat.add_zero] using ne
    have h := support 19 actual
    norm_num at h
  · by_contra ne
    have actual : Y 31 (96 - 31) ≠ 0 := by
      unfold Guard.layer at ne
      rw [ite_eq_left (by omega)] at ne
      simpa only [Nat.add_zero] using ne
    have h := support 31 actual
    norm_num at h

/-- The tied no-history square closed from the actual leading support and
profile, without a below-`q` grid bundle. -/
theorem Guard.tie_no_history_complete_from_support {X Y : ℕ → ℕ → HField}
    {d : ℕ} {W : ℤ → HField} (G : Guard X Y 96 96 1 24)
    (P : Profile Y 96 96 24 6 6 d W)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (support : ∀ d, Y d (96 - d) ≠ 0 → 6 ∣ d)
    (active : X 72 24 ≠ 0) (anchor : Guard.layer Y 96 0 90 ≠ 0)
    (probe : Guard.layer Y 96 1 90 = Guard.layer Y 96 1 66) :
    X 72 25 = X 96 1 := by
  obtain ⟨private19, private31⟩ := tie_no_history_private_from_support support
  exact G.tie_no_history_complete P pol active anchor private19 private31 probe

/-- The other possible active tied site exposes the exact remaining
long-probe equation; no equality of its two cost-one values is assumed. -/
theorem Guard.tie_no_history_far_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24) (L : NegativeGcd Y 96 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (active : X 24 72 ≠ 0) :
    Guard.layer Y 96 0 90 * (X 24 73 - X 18 79)
      + X 24 72 * (Guard.layer Y 96 1 90 - Guard.layer Y 96 1 18) = 0 := by
  have lower : ∀ i j, 96 < i + j → i + j < 96 + 1 → X i j = 0 := by
    intro i j h1 h2
    omega
  have safe : X 90 (96 - 90) = 0 := by
    by_contra h
    have d := G.supp 90 (by norm_num) h
    norm_num at d
  have old : Guard.layer Y 96 0 24 = 0 := by
    apply (G.active_guard 0 (by norm_num) 24 (by norm_num)).1
    simpa only [Nat.reduceSub] using active
  have sq := G.unsafe_square (q := 6) (l := 3) (r := 1) (w := 0)
    (M := 98) (a := 24) (b := 90) (c := 79) L pol lower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) safe
  have skew := G.layer_skew (s := 1) (c := 79) (by norm_num)
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at skew
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_one, old, zero_mul, zero_add] at sq
  rw [skew] at sq
  linear_combination sq

end SkewExistenceAyb.Induction
