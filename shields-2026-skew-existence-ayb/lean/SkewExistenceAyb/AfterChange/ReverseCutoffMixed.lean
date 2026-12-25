/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseCutoffPeriod

/-! # Mixed fitted reverse period at the pulse

The two gridded legs of each local equation remain linked. -/
namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb History
open SkewGluing (Diagram)
open SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- A gridded carrier leg at a score date, on its genuine reverse coordinate. -/
theorem reverse_score_read {X₀ X Y : ℕ → ℕ → HField} {N H s j y : ℕ}
    (facts : ArrayFacts N (N - H) N X₀ X Y) (hH : H ≤ N)
    (s0 : 0 < s) (sm : s ∣ N - H) (_yN : y * s ≤ N) :
    tabX X N H (j * s) ((N : ℤ) - y * s) = score X ((N - H) / s) s j y := by
  let a := (N - H) / s
  have as : a * s = N - H := Nat.div_mul_cancel sm
  unfold tabX zent score
  push_cast
  by_cases hy : y < a + j
  · have nonneg : 0 ≤ (N : ℤ) - y * s + j * s - H := by
      have hy' := Nat.mul_le_mul_right s (show y ≤ a + j by omega)
      rw [Nat.add_mul, as] at hy'
      omega
    rw [ite_eq_left ⟨by omega, nonneg⟩, ite_eq_left hy]
    have x1 : ((N : ℤ) - ((N : ℤ) - y * s)).toNat = y * s := by omega
    have x2 : ((N : ℤ) - y * s + j * s - H).toNat = (a + j - y) * s := by
      have ee : (N : ℤ) - y * s + j * s - H = (((a + j - y) * s : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : y ≤ a + j), Nat.cast_add, Nat.cast_mul]
        have as' : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
        push_cast at as'
        nlinarith
      rw [ee, Int.toNat_natCast]
    rw [x1, x2]
  · rw [ite_eq_right hy]
    by_cases heq : y = a + j
    · have sec : (N : ℤ) - y * s + j * s - H = 0 := by
        have as' : ((a * s : ℕ) : ℤ) = N - H := by exact_mod_cast as
        push_cast at as'
        rw [heq]; push_cast; nlinarith
      rw [sec]
      simp only [le_refl, and_true, Int.toNat_zero]
      split_ifs
      · rw [facts.X_skew, facts.X_row, neg_zero]
      · rfl
    · have neg : (N : ℤ) - y * s + j * s - H < 0 := by
        have hy' := Nat.mul_le_mul_right s (show a + j + 1 ≤ y by omega)
        rw [Nat.add_mul, Nat.add_mul, one_mul, as] at hy'
        omega
      rw [ite_eq_right (by omega)]

set_option maxHeartbeats 800000 in
/-- Reindex one actual before-pulse leg as a score-table sum. This identity
requires no polarization and allows either other leg to lie on the grid. -/
theorem reverse_pulse_leg {X₀ X Y : ℕ → ℕ → HField}
    {N H δ p s W v y i γ : ℕ}
    (facts : ArrayFacts N (N - H) N X₀ X Y) (hH : H ≤ N) (hδ : δ ≤ H)
    (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s) (sm : s ∣ N - H)
    (cut : H - δ = W * s + v)
    (total : y * s + i * s + γ = N + v + ((N - H) / s + W) * s)
    (yN : y * s ≤ N) :
    oldPrefixTerm X Y N H δ 0 ((N : ℤ) - y * s) ((N : ℤ) - i * s) ((N : ℤ) - γ)
    = ∑ j ∈ range (W + 1), score X ((N - H) / s) s j y *
      (table Y N v s 0 (W - j) i -
        table Y N v s 0 (W - j) ((i : ℤ) + y - ((N - H) / s : ℕ) - j)) := by
  let a := (N - H) / s
  have as : a * s = N - H := Nat.div_mul_cancel sm
  have total' : y * s + i * s + γ = N + (N - H) + (H - δ) := by
    change y * s + i * s + γ = N + v + (a + W) * s at total
    rw [Nat.add_mul, as] at total
    omega
  let g := fun w : ℕ => tabX X N H w ((N : ℤ) - y * s) *
    (tabC Y N (W * s + v - w) ((N : ℤ) - (i : ℤ) * s) +
      tabC Y N (W * s + v - w) ((N : ℤ) - γ))
  have supp : ∀ w, w < W * s + v → ¬s ∣ w → g w = 0 := by
    intro w hw off
    have z : tabX X N H w ((N : ℤ) - y * s) = 0 := by
      by_contra ne
      exact off (reverse_prefix_cost_grid hH sm facts.X_skew divisor (by omega) ne)
    simp [g, z]
  have reindex := reverse_score_reindex s0 v0 vs g supp
  unfold oldPrefixTerm
  simp only [Nat.add_zero]
  rw [cut]
  change ∑ w ∈ range (W * s + v), g w = _
  rw [reindex]
  apply sum_congr rfl
  intro j hj
  have jW : j ≤ W := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have jfit : j * s ≤ H - δ := by rw [cut]; nlinarith
  dsimp only [g]
  rw [reverse_score_read facts hH s0 sm yN]
  congr 1
  have c : ((H - δ - j * s : ℕ) : ℤ) = (W - j) * s + v := by
    rw [Nat.cast_sub jfit, cut, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    ring
  have c' : ((W * s + v - j * s : ℕ) : ℤ) = (W - j : ℕ) * s + v := by
    rw [← cut]
    simpa only [Nat.cast_sub jW] using c
  have read1 : tabC Y N (W * s + v - j * s) ((N : ℤ) - (i : ℤ) * s) =
      table Y N v s 0 (W - j) i := by
    unfold tabC table
    change zent Y _ _ = zent Y _ _
    congr 1
    · ring
    · rw [c']
      ring
  have cutZ : (H : ℤ) - δ = (W : ℤ) * s + v := by
    have e := congrArg (Nat.cast : ℕ → ℤ) cut
    simpa only [Nat.cast_sub hδ, Nat.cast_add, Nat.cast_mul] using e
  have read2 : tabC Y N (W * s + v - j * s) ((N : ℤ) - γ) =
      -table Y N v s 0 (W - j) ((i : ℤ) + y - a - j) := by
    unfold tabC table
    change zent Y _ _ = -zent Y _ _
    rw [zent_skew facts.Y_skew]
    congr 1
    congr 1
    · rw [c']
      have tt := congrArg (Nat.cast : ℕ → ℤ) total'
      push_cast [Nat.cast_sub hH, Nat.cast_sub hδ] at tt
      have aa : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
      push_cast at aa
      push_cast [Nat.cast_sub jW]
      linear_combination -tt + aa - cutZ
    · have tt := congrArg (Nat.cast : ℕ → ℤ) total'
      push_cast [Nat.cast_sub hH, Nat.cast_sub hδ] at tt
      have aa : ((a * s : ℕ) : ℤ) = (N : ℤ) - H := by exact_mod_cast as
      push_cast at aa
      push_cast [Nat.cast_sub jW]
      linear_combination tt - aa + cutZ
  rw [read1, read2]
  ring

/-- The linked mixed equation at the pulse, without separating its two legs. -/
theorem reverse_pulse_mixed_table_equation {X₀ X Y : ℕ → ℕ → HField}
    {N H δ p s W v y i γ : ℕ} {d : ℤ}
    (facts : ArrayFacts N (N - H) N X₀ X Y) (hH : H ≤ N) (hδ : δ ≤ H)
    (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s) (sm : s ∣ N - H)
    (cut : H - δ = W * s + v)
    (grid : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    (total : y * s + i * s + γ = N + v + ((N - H) / s + W) * s)
    (nγ : ¬s ∣ γ) (yN : y * s ≤ N) (iN : i * s ≤ N) (γN : γ ≤ N) :
    ∑ j ∈ range (W + 1),
      (score X ((N - H) / s) s j y * (table Y N v s 0 (W - j) i -
          table Y N v s 0 (W - j) ((i : ℤ) + y - ((N - H) / s : ℕ) - j)) +
       score X ((N - H) / s) s j i * (table Y N v s 0 (W - j) y -
          table Y N v s 0 (W - j) ((y : ℤ) + i - ((N - H) / s : ℕ) - j))) = 0 := by
  have as := Nat.div_mul_cancel sm
  have total' : y * s + i * s + γ = N + (N - H) + (H - δ) := by
    rw [Nat.add_mul, as] at total
    omega
  have eq := reverse_cutoff_mixed facts hδ grid odd period dN profile
    (i := (N : ℤ) - y * s) (j := (N : ℤ) - i * s)
    (k := (N : ℤ) - γ) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (reverse_prefix_grid_of_counted hH facts.X_skew divisor)
    (by simpa only [sub_sub_cancel] using (Int.natCast_dvd_natCast.not.mpr nγ))
  have one := reverse_pulse_leg facts hH hδ s0 v0 vs divisor sm cut total yN
  have two := reverse_pulse_leg facts hH hδ s0 v0 vs divisor sm cut (y := i) (i := y)
    (by omega : i * s + y * s + γ = N + v + ((N - H) / s + W) * s) iN
  have swap : oldPrefixTerm X Y N H δ 0 ((N : ℤ) - i * s) ((N : ℤ) - γ) ((N : ℤ) - y * s) =
      oldPrefixTerm X Y N H δ 0 ((N : ℤ) - i * s) ((N : ℤ) - y * s) ((N : ℤ) - γ) := by
    simp only [oldPrefixTerm, add_comm]
  rw [swap, one, two, ← sum_add_distrib] at eq
  exact eq

/-- Earlier fitted mixed equations use the ordinary polarized arrays; the last
equation uses the local pulse cancellation. -/
theorem reverse_all_mixed_equations
    {F B : Diagram} {N H δ Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {A : ℤ → HField}
    (data : Entry h (N - H) N Q t D q₀)
    (LD : LeadingData h (N - H) N p l A) (hH : H ≤ N)
    (pre : Prepared h (N - H) Q p X Y)
    {s v W : ℕ} (s0 : 0 < s) (v0 : 0 < v) (vs : v < s)
    (hδ : δ ≤ H) (cut : H - δ = W * s + v)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = s)
    {d : ℤ} (grid0 : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a) :
    ∀ w ≤ W, ∀ y i g : ℕ, 0 < y → 0 < i →
      y * s + i * s + g = N + v + ((N - H) / s + w) * s →
      ¬s ∣ g → y * s ≤ N → i * s ≤ N → g ≤ N →
      ∑ j ∈ range (w + 1),
        (score X ((N - H) / s) s j y * (table Y N v s 0 (w - j) i -
            table Y N v s 0 (w - j) ((i : ℤ) + y - ((N - H) / s : ℕ) - j)) +
         score X ((N - H) / s) s j i * (table Y N v s 0 (w - j) y -
            table Y N v s 0 (w - j) ((y : ℤ) + i - ((N - H) / s : ℕ) - j))) = 0 := by
  intro w wW y i g y0 i0 total ng yN iN gN
  have facts := arrayFacts data pre
  have sp : s ∣ p := by rw [← divisor]; exact Nat.gcd_dvd_left _ _
  have sm := sp.trans LD.p_dvd
  have as := Nat.div_mul_cancel sm
  by_cases last : w = W
  · subst w
    exact reverse_pulse_mixed_table_equation facts hH hδ s0 v0 vs divisor sm cut grid0
      odd period dN profile total ng yN iN gN
  · have hw : w < W := by omega
    apply partial_mixed_table_equation data pre as s0 vs y0 i0 _ total ng yN iN gN
    intro u u' fit ne
    apply directPrefixDivisor_grid facts.X_skew divisor _ ne
    have wbound : ((N - H) / s + w) * s + v < (N - H) + (H - δ) := by
      rw [Nat.add_mul, as, cut]
      have hmul := Nat.mul_lt_mul_of_pos_right hw s0
      omega
    omega

/-- The current mixed identity from a supplied equation on this fitted triple.
No global grid or polarization hypothesis is used in transferring the earlier terms. -/
theorem mixed_current_equation_of_local
    {F B : Diagram} {N m n Q t D q₀ p : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i H P R : ℕ}
    (y0 : 0 < y) (i0 : 0 < i) (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (localEq : ∑ j ∈ range (w + 1),
      (score X a s j y * (table Y n v s 0 (w - j) i -
          table Y n v s 0 (w - j) ((i : ℤ) + y - a - j)) +
       score X a s j i * (table Y n v s 0 (w - j) y -
          table Y n v s 0 (w - j) ((y : ℤ) + i - a - j))) = 0) :
    score X a s 0 y * (table Y n v s 0 w i - table Y n v s 0 w ((i : ℤ) + y - a)) +
      score X a s 0 i * (table Y n v s 0 w y - table Y n v s 0 w ((y : ℤ) + i - a)) +
      (∑ j ∈ Ico 1 (w + 1), score X a s j y *
        (mixedExt (table Y n v s 0) H P (w - j) i -
         mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j))) +
      (∑ j ∈ Ico 1 (w + 1), score X a s j i *
        (mixedExt (table Y n v s 0) H P (w - j) y -
         mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j))) = 0 := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at localEq
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at localEq
  have conv : (∑ j ∈ Ico 1 (w + 1),
      (score X a s j y * (table Y n v s 0 (w - j) i -
          table Y n v s 0 (w - j) ((i : ℤ) + y - a - j)) +
       score X a s j i * (table Y n v s 0 (w - j) y -
          table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)))) =
      ∑ j ∈ Ico 1 (w + 1),
      (score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) i -
          mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j)) +
       score X a s j i * (mixedExt (table Y n v s 0) H P (w - j) y -
          mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j))) := by
    refine sum_congr rfl fun j hj => ?_
    have j0 : 0 < j := (mem_Ico.mp hj).1
    have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
    exact mixed_fitted_pair_transfer data pre jw lo i0 y0 iR yR (agree j j0 jw)
  rw [conv, sum_add_distrib] at localEq
  simpa only [add_assoc] using localEq

/-- The inactive-square equation from a local fitted identity. The two terms at
a joint zero are transferred together, with no completed value assigned there. -/
theorem mixed_inactive_square_of_local
    {F B : Diagram} {N m n Q t D q₀ p : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i H P R : ℕ}
    (y0 : 0 < y) (i0 : 0 < i) (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (inactive_y : score X a s 0 y = 0) (inactive_i : score X a s 0 i = 0)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (localEq : ∑ j ∈ range (w + 1),
      (score X a s j y * (table Y n v s 0 (w - j) i -
          table Y n v s 0 (w - j) ((i : ℤ) + y - a - j)) +
       score X a s j i * (table Y n v s 0 (w - j) y -
          table Y n v s 0 (w - j) ((y : ℤ) + i - a - j))) = 0) :
    (∑ j ∈ Ico 1 (w + 1), score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j))) +
    (∑ j ∈ Ico 1 (w + 1), score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) y -
       mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j))) = 0 := by
  have e := mixed_current_equation_of_local data pre y0 i0 lo iR yR agree localEq
  rw [inactive_y, inactive_i, zero_mul, zero_mul, zero_add, zero_add] at e
  exact e

/-- The fitted counted-exponent step, conditional only on the separated-products
and fitted-agreement output of the mixed induction. -/
theorem mixed_counted_period_of_lists {X Y : ℕ → ℕ → HField}
    {m p s W n v H R : ℕ}
    (s0 : 0 < s) (sm : s ∣ m) (cutoff : ℕ) (cut : cutoff ≤ (W + 1) * s)
    (skew : ∀ i j, X i j = -X j i) (row : ∀ j, X 0 j = 0)
    (low : ∀ i j, i + j < m → X i j = 0)
    (divisor : directPrefixDivisor X m p cutoff = s)
    (lists : ∀ w ≤ W,
      (∀ i : ℕ, max 1 (w + H) ≤ i → i ≤ R →
        mixedExt (table Y n v s 0) H (p / s) w i = table Y n v s 0 w i) ∧
      ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y *
        (mixedExt (table Y n v s 0) H (p / s) (w - j) x -
         mixedExt (table Y n v s 0) H (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0)
    {i : ℕ} (il : max 1 H ≤ i) (ih : i + 1 ≤ R) :
    table Y n v s 0 0 (i + 1 : ℕ) = table Y n v s 0 0 i := by
  let S := prefixScoreExponents X m s W
  let V := table Y n v s 0
  have gen : (S.gcd id).gcd (p / s) = 1 :=
    prefixScoreExponents_generate s0 sm cut skew row low divisor
  have per : Function.Periodic (mixedExt V H (p / s) 0)
      ((S.gcd id).gcd (p / s) : ℕ) := by
    apply periodic_gcd (mixedExt_periodic V H (p / s) 0) S
    intro y hy x
    obtain ⟨j, jW, bound, active⟩ := mem_prefixScoreExponents.mp hy
    have z := (lists j jW).2 j le_rfl (m / s + j - y) (x + y)
    rw [Nat.sub_self] at z
    have eqx : x + y + ((m / s + j - y : ℕ) : ℤ) - (m / s : ℕ) - j = x := by
      rw [Nat.cast_sub bound]
      push_cast
      ring
    rw [eqx] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  have a := (lists 0 (Nat.zero_le W)).1
  have z := per i
  rw [← Nat.cast_add, a (i + (S.gcd id).gcd (p / s)) (by omega) (by simpa [gen] using ih),
    a i (by simpa using il) (by omega)] at z
  simpa only [gen] using z

/-- A fitted mixed table step is exactly the corresponding actual pair step;
no extension value at zero is read. -/
theorem mixed_pair_of_table_step {Y : ℕ → ℕ → HField} {N s v b c : ℕ}
    (sb : s ∣ b) (total : b + c + s = N + v)
    (step : table Y N v s 0 0 ((b / s + 1 : ℕ) : ℤ) =
      table Y N v s 0 0 ((b / s : ℕ) : ℤ)) :
    Y (b + s) c = Y b (c + s) := by
  have bs : b / s * s + 0 = b := by simpa using Nat.div_mul_cancel sb
  have bs' : (b / s + 1) * s + 0 = b + s := by
    rw [Nat.add_mul, one_mul]
    omega
  have r0 := table_eq_entry Y bs (show b + (c + s) = N + v + 0 * s by omega)
  have r1 := table_eq_entry Y bs' (show b + s + c = N + v + 0 * s by omega)
  rw [r1, r0] at step
  exact step

/-- At a mixed fitting pair, counted score generators give the actual pair step
once the arbitrary-prefix mixed induction has supplied its lists. -/
theorem mixed_pair_at_pulse_of_lists {X Y : ℕ → ℕ → HField}
    {N m p s W v C b c : ℕ} (s0 : 0 < s) (sm : s ∣ m)
    (cut : C ≤ (W + 1) * s)
    (skewX : ∀ i j, X i j = -X j i) (rowX : ∀ j, X 0 j = 0)
    (lowX : ∀ i j, i + j < m → X i j = 0)
    (divisor : directPrefixDivisor X m p C = s)
    (b0 : 0 < b) (bN : b + s ≤ N) (cN : c + s ≤ N)
    (total : b + c + s = N + v) (sb : s ∣ b)
    (lists : ∀ w ≤ W,
      let q := b / s + c / s + 1
      let H₀ := q - (N - c % s) / s
      (∀ i : ℕ, max 1 (w + H₀) ≤ i → i ≤ N / s →
        mixedExt (table Y N v s 0) H₀ (p / s) w i = table Y N v s 0 w i) ∧
      ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y *
        (mixedExt (table Y N v s 0) H₀ (p / s) (w - j) x -
         mixedExt (table Y N v s 0) H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0) :
    Y (b + s) c = Y b (c + s) := by
  let i := b / s
  let j := c / s
  let σ := c % s
  let q := i + j + 1
  have cs : j * s + σ = c := by simpa only [j, σ, Nat.mul_comm] using Nat.div_add_mod c s
  have ilo : max 1 (q - (N - σ) / s) ≤ i := by
    have jc : j + 1 ≤ (N - σ) / s := (Nat.le_div_iff_mul_le s0).2 (by
      rw [Nat.add_mul, one_mul]
      omega)
    refine max_le ?_ (Nat.sub_le_iff_le_add.mpr ?_)
    · apply Nat.one_le_iff_ne_zero.mpr
      intro iz
      have bs := Nat.div_mul_cancel sb
      change i * s = b at bs
      rw [iz, zero_mul] at bs
      omega
    · simpa only [q, Nat.add_assoc, Nat.add_comm i] using Nat.add_le_add_left jc i
  have ihi : i + 1 ≤ N / s := (Nat.le_div_iff_mul_le s0).2 (by
    rw [Nat.add_mul, one_mul]
    have bs := Nat.div_mul_cancel sb
    change i * s = b at bs
    omega)
  have step := mixed_counted_period_of_lists s0 sm C cut skewX rowX lowX divisor lists ilo ihi
  exact mixed_pair_of_table_step sb total step

/-- Fitted reverse-coordinate arithmetic and skew reflection. The pair hypothesis is
only used when the second exponent is off-grid; reflection supplies the other orientation.
No claim is made at a simultaneous pair. -/
theorem reverse_fitted_of_pair_period {Y : ℕ → ℕ → HField} {N m s v : ℕ}
    (_s0 : 0 < s) (v0 : 0 < v) (sm : s ∣ m)
    (skew : ∀ i j, Y i j = -Y j i)
    (pair : ∀ b c, 0 < b → b + s ≤ N → c + s ≤ N → b + c + s = N + v →
      ¬s ∣ c → Y (b + s) c = Y b (c + s))
    {z : ℤ} (z0 : 0 ≤ z) (zN : z + s ≤ (N : ℤ) - v)
    (proper : (s : ℤ) ∣ (N : ℤ) - m + v → ¬(s : ℤ) ∣ z - ((N : ℤ) - m)) :
    tabC Y N v (z + s) = tabC Y N v z := by
  let b := ((N : ℤ) - z - s).toNat
  let c := (z + v).toNat
  have bz : (b : ℤ) = (N : ℤ) - z - s := Int.toNat_of_nonneg (by omega)
  have cz : (c : ℤ) = z + v := Int.toNat_of_nonneg (by omega)
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have bN : b + s ≤ N := by omega
  have cN : c + s ≤ N := by omega
  have total : b + c + s = N + v := by omega
  have noJoint (db : s ∣ b) (dc : s ∣ c) : False := by
    have sum : (s : ℤ) ∣ (N : ℤ) + v := by
      exact_mod_cast (total ▸ dvd_add (dvd_add db dc) (dvd_refl s))
    have m' : (s : ℤ) ∣ (m : ℤ) := by exact_mod_cast sm
    have b' : (s : ℤ) ∣ (b : ℤ) := by exact_mod_cast db
    apply proper
    · convert sum.sub m' using 1
      ring
    · convert ((dvd_neg.mpr b').sub (dvd_refl (s : ℤ))).add m' using 1
      rw [bz]
      ring
  have eq : Y (b + s) c = Y b (c + s) := by
    by_cases dc : s ∣ c
    · have db : ¬s ∣ b := fun h => noJoint h dc
      have reflect := pair c b c0 cN bN (by omega) db
      rw [skew (b + s) c, skew b (c + s), reflect]
    · exact pair b c b0 bN cN total dc
  unfold tabC zent
  rw [show (N : ℤ) - (z + s) = b by omega, show z + s + v = (c + s : ℕ) by omega,
    show (N : ℤ) - z = (b + s : ℕ) by omega, ← cz]
  simpa only [← Nat.cast_add, Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast]
    using eq.symm

end SkewExistenceAyb.AfterChange
