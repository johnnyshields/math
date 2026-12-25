/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Regular
import SkewExistenceAyb.History.MixedArrays
import SkewExistenceAyb.History.PeriodL
import SkewExistenceAyb.Algebra.Levels
import SkewExistenceAyb.Offsets.LagStep

/-!
# Before the final change

The fitted conclusions of `subsec:pre-change` from the linked equations of
`subsec:cutoff-selection`.  The extension is used only to connect two actual entries in
its agreement interval; no value beyond a true endpoint is asserted.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.History

variable {K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
/-- A periodic extension gives a step only when both actual endpoints fit. -/
theorem fitted_step {f g : ℤ → K} {lo hi p x : ℤ}
    (agree : ∀ i, lo ≤ i → i ≤ hi → g i = f i)
    (period : Function.Periodic g p) (xl : lo ≤ x) (xh : x + p ≤ hi)
    (xp : 0 ≤ p) : f (x + p) = f x := by
  rw [← agree (x + p) (by omega) xh, ← agree x xl (by omega), period]

omit [CharZero K] in
/-- A nonzero counted coefficient pays its shift separately, at any two fitted endpoints. -/
theorem fitted_paid_shift {f g : ℤ → K} {lo hi x d : ℤ} {c : K}
    (agree : ∀ i, lo ≤ i → i ≤ hi → g i = f i)
    (paid : ∀ i, c * (g i - g (i + d)) = 0) (hc : c ≠ 0)
    (xl : lo ≤ x) (xh : x ≤ hi) (dl : lo ≤ x + d) (dh : x + d ≤ hi) :
    f (x + d) = f x := by
  have h := (mul_eq_zero.mp (paid x)).resolve_left hc
  rw [agree x xl xh, agree (x + d) dl dh] at h
  exact (sub_eq_zero.mp h).symm

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- The regular coefficient identity at an arbitrary partial terminal score.  This is the
actual normalized-array instance of `eq:cutoff-sum`; it does not equate `m/s+w` with the
quotient of the physical side. -/
theorem partial_regular_equation (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i τ g : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + (i * s + τ) + g = n + v + (a + w) * s)
    (nτ : ¬s ∣ τ) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s + τ ≤ N) (gN : g ≤ N) :
    ∑ j ∈ range (w + 1), score X a s j y
      * (table Y n v s τ (w - j) i - table Y n v s τ (w - j) ((i : ℤ) + y - a - j)) = 0 :=
  table_equation_regular (arrayFacts data pre) am s0 vs y0 grid total nτ ng yN iN gN

/-- The mixed partial terminal identity retains the two simultaneous summands as a single
canceled sum; it does not assign either one a separate zero value. -/
theorem partial_mixed_equation (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i g : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N) :
    ∑ j ∈ range (w + 1), score X a s j y
        * (atZ Y (((i * s : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) g
          - atZ Y ((i * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - y) * s))
      + ∑ j ∈ range (w + 1), score X a s j i
        * (atZ Y (((y * s : ℕ) : ℤ) - ((a : ℤ) + j - i) * s) g
          - atZ Y ((y * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - i) * s)) = 0 :=
  cutoff_sum_mixed (arrayFacts data pre) am s0 vs y0 i0 grid total ng yN iN gN

/-- The mixed partial coefficient identity in table coordinates.  Both summands are kept
when a landing is zero, exactly as in `eq:cutoff-sum`. -/
theorem partial_mixed_table_equation (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i g : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N) :
    ∑ j ∈ range (w + 1),
      (score X a s j y * (table Y n v s 0 (w - j) i
          - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
       + score X a s j i * (table Y n v s 0 (w - j) y
          - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j))) = 0 := by
  have e := partial_mixed_equation data pre am s0 vs y0 i0 grid total ng yN iN gN
  have gz : (g : ℤ) = n + v + (a + w) * s - y * s - i * s := by
    have t := congrArg (Nat.cast : ℕ → ℤ) total
    push_cast at t
    linear_combination t
  have conv : ∀ (u z : ℕ), (g : ℤ) = n + v + (a + w) * s - u * s - z * s →
      ∀ j ∈ range (w + 1),
      atZ Y (((z * s : ℕ) : ℤ) - ((a : ℤ) + j - u) * s) g
          = table Y n v s 0 (w - j) ((z : ℤ) + u - a - j) ∧
      atZ Y ((z * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - u) * s)
          = table Y n v s 0 (w - j) z := by
    intro u z gz j hj
    have jw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have c : ((w - j : ℕ) : ℤ) = w - j := Nat.cast_sub jw
    unfold table
    rw [c, gz]
    push_cast
    simp only [add_zero]
    constructor
    · congr 1
      · ring
      · ring
    · congr 1
      ring
  have one := conv y i gz
  have two := conv i y (by rw [gz]; ring)
  rw [← sum_add_distrib] at e
  apply neg_eq_zero.mp
  rw [← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun j hj => ?_) e
  rw [(one j hj).1, (one j hj).2, (two j hj).1, (two j hj).2]
  ring

/-- Every earlier mixed landing is in the lower table range.  It can be zero only
for the current score at a jointly zero landing. -/
theorem mixed_landing_lower {a w H i y j : ℕ} (jw : j ≤ w)
    (lo : a + w + H ≤ i + y) :
    w - j + H ≤ i + y - a - j ∧
      (i + y - a - j = 0 → j = w ∧ H = 0 ∧ i + y = a + w) := by
  constructor <;> omega

/-- For a non-joint lower grade, every endpoint of an active mixed summand fits:
the active score bounds its site by `a+j`, while the current equation supplies the
opposite lower bound. -/
theorem mixed_earlier_active_fits {a w H i y j R : ℕ}
    (jw : j ≤ w) (positive : j < w ∨ 0 < H)
    (lo : a + w + H ≤ i + y) (iR : i ≤ R)
    (active_y : y < a + j) :
    let z := i + y - a - j
    max 1 (w - j + H) ≤ i ∧ i ≤ R ∧ max 1 (w - j + H) ≤ z ∧ z ≤ R := by
  simp only
  omega

/-- The reflected endpoint has the same fittedness, under the other active score. -/
theorem mixed_earlier_transpose_fits {a w H i y j R : ℕ}
    (jw : j ≤ w) (positive : j < w ∨ 0 < H)
    (lo : a + w + H ≤ i + y) (yR : y ≤ R)
    (active_i : i < a + j) :
    let z := i + y - a - j
    max 1 (w - j + H) ≤ y ∧ y ≤ R ∧ max 1 (w - j + H) ≤ z ∧ z ≤ R := by
  simp only
  omega

/-- When the common landing is actually positive, an active mixed summand has both
endpoints in its lower-grade interval, including at the current score. -/
theorem mixed_positive_landing_fits {a w H i y j R : ℕ}
    (jw : j ≤ w) (lo : a + w + H ≤ i + y) (iR : i ≤ R)
    (positive : 0 < i + y - a - j) (active_y : y < a + j) :
    let z := i + y - a - j
    max 1 (w - j + H) ≤ i ∧ i ≤ R ∧ max 1 (w - j + H) ≤ z ∧ z ≤ R := by
  simp only
  omega

/-- At a joint zero landing the current two coefficients are skew mates, so the zero
table value cancels in the sum rather than being assigned a separate cyclic value. -/
theorem mixed_joint_zero (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w y i : ℕ} (y0 : 0 < y) (yw : y < a + w) (joint : i + y = a + w) :
    score X a s w y + score X a s w i = 0 := by
  have skew := score_skew (arrayFacts data pre) (s := s) (j := w) y0 yw
  have eq : a + w - y = i := by omega
  rw [eq] at skew
  rw [skew]
  ring

/-- The actual mixed summand equals its cyclic-extension summand on a fitted square.
At a joint zero the two coefficients are combined first, so no equality between the
cyclic and actual values at zero is assumed. -/
theorem mixed_fitted_pair_transfer (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v y i j H P R : ℕ}
    (jw : j ≤ w) (lo : a + w + H ≤ i + y) (i0 : 0 < i) (y0 : 0 < y)
    (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k) :
    score X a s j y * (table Y n v s 0 (w - j) i -
        table Y n v s 0 (w - j) ((i : ℤ) + y - a - j)) +
      score X a s j i * (table Y n v s 0 (w - j) y -
        table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) =
    score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) i -
        mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j)) +
      score X a s j i * (mixedExt (table Y n v s 0) H P (w - j) y -
        mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j)) := by
  let z := i + y - a - j
  have zeq : (z : ℤ) = (i : ℤ) + y - a - j := by
    dsimp [z]
    rw [Nat.cast_sub (by omega : j ≤ i + y - a), Nat.cast_sub (by omega : a ≤ i + y)]
    push_cast
    ring
  have zeq' : (z : ℤ) = (y : ℤ) + i - a - j := by rw [zeq]; ring
  rw [← zeq, ← zeq']
  by_cases zp : 0 < z
  · have one : score X a s j y * (table Y n v s 0 (w - j) i - table Y n v s 0 (w - j) z) =
        score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) i -
          mixedExt (table Y n v s 0) H P (w - j) z) := by
      by_cases c : score X a s j y = 0
      · simp [c]
      · have site : y < a + j := by
          by_contra h
          exact c (by simp [History.score, Nat.not_lt.mp h])
        obtain ⟨il, ih, zl, zh⟩ := mixed_positive_landing_fits jw lo iR zp site
        rw [agree i il ih, agree z zl zh]
    have two : score X a s j i * (table Y n v s 0 (w - j) y - table Y n v s 0 (w - j) z) =
        score X a s j i * (mixedExt (table Y n v s 0) H P (w - j) y -
          mixedExt (table Y n v s 0) H P (w - j) z) := by
      by_cases c : score X a s j i = 0
      · simp [c]
      · have site : i < a + j := by
          by_contra h
          exact c (by simp [History.score, Nat.not_lt.mp h])
        have lo' : a + w + H ≤ y + i := by omega
        have zp' : 0 < y + i - a - j := by simpa [z, add_comm] using zp
        obtain ⟨yl, yh, zl, zh⟩ := mixed_positive_landing_fits jw lo' yR zp' site
        have eqz : y + i - a - j = z := by simp [z, add_comm]
        rw [eqz] at zl zh
        rw [agree y yl yh, agree z zl zh]
    rw [one, two]
  · have zz : z = 0 := by omega
    have joint := (mixed_landing_lower jw lo).2 (by simpa [z] using zz)
    obtain ⟨hj, hH, sum⟩ := joint
    subst j
    subst H
    have skew := score_skew (arrayFacts data pre) (a := a) (s := s) (j := w) y0 (by omega)
    have eq : a + w - y = i := by omega
    rw [eq] at skew
    simp only [Nat.sub_self, Nat.zero_add, max_eq_left (by omega : 0 ≤ 1)] at agree
    have ei := agree i (by omega) iR
    have ey := agree y (by omega) yR
    simp only [Nat.sub_self] 
    rw [zz, Nat.cast_zero, skew, ← ei, ← ey]
    ring

/-- The actual polarized mixed equation supplies the cyclic skew-sum on any fitted
square whose two leading coefficients are inactive.  Joint zero is transferred only
after its two terms are combined. -/
theorem mixed_inactive_square_skew (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v y i g H P R : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N)
    (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (inactive_y : score X a s 0 y = 0) (inactive_i : score X a s 0 i = 0)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k) :
    (∑ j ∈ Ico 1 (w + 1), score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j))) +
    (∑ j ∈ Ico 1 (w + 1), score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) y -
       mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j))) = 0 := by
  have e := partial_mixed_table_equation data pre am s0 vs y0 i0 grid total ng yN iN gN
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at e
  simp only [inactive_y, inactive_i, zero_mul, add_zero, zero_add] at e
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun j hj => ?_) e
  have j0 : 0 < j := (mem_Ico.mp hj).1
  have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
  exact (mixed_fitted_pair_transfer data pre jw lo i0 y0 iR yR (agree j j0 jw)).symm

/-- The current mixed equation with every earlier positive-grade summand read on
its fitted cyclic extension.  The current leading list remains an actual table. -/
theorem mixed_current_equation (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v y i g H P R : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N)
    (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k) :
    score X a s 0 y * (table Y n v s 0 w i - table Y n v s 0 w ((i : ℤ) + y - a)) +
      score X a s 0 i * (table Y n v s 0 w y - table Y n v s 0 w ((y : ℤ) + i - a)) +
      (∑ j ∈ Ico 1 (w + 1), score X a s j y *
        (mixedExt (table Y n v s 0) H P (w - j) i -
         mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j))) +
      (∑ j ∈ Ico 1 (w + 1), score X a s j i *
        (mixedExt (table Y n v s 0) H P (w - j) y -
         mixedExt (table Y n v s 0) H P (w - j) ((y : ℤ) + i - a - j))) = 0 := by
  have e := partial_mixed_table_equation data pre am s0 vs y0 i0 grid total ng yN iN gN
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at e
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at e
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
  rw [conv, sum_add_distrib] at e
  simpa only [add_assoc] using e

/-- The last `P` positive positions of a direct score, one representative per residue. -/
def mixedLastRep (P a w : ℕ) (r : ZMod P) : ℕ :=
  let z := a + w + 1 - P
  z + (r - (z : ZMod P)).val

/-- Actual physical fits for the last-`P` mixed square.  The sole potentially
unfitted square cell is its last diagonal, which is recorded as the corner. -/
theorem mixed_last_square_geometry {s n v N a w P R l σ : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hsmall : l - (N - σ) / s ≤ 1) :
    (∀ r, 0 < mixedLastRep P a w r ∧ mixedLastRep P a w r ≤ R ∧
      (mixedLastRep P a w r : ZMod P) = r) ∧
    ∀ r t, (r, t) ≠ (((a + w : ℕ) : ZMod P), ((a + w : ℕ) : ZMod P)) → ∃ g,
      mixedLastRep P a w r * s + mixedLastRep P a w t * s + g =
        n + v + (a + w) * s ∧ ¬s ∣ g ∧
      mixedLastRep P a w r * s ≤ N ∧ mixedLastRep P a w t * s ≤ N ∧
      g ≤ N ∧ a + w + (l - (N - σ) / s) ≤
        mixedLastRep P a w r + mixedLastRep P a w t := by
  have : NeZero P := ⟨P0.ne'⟩
  let z := a + w + 1 - P
  have rng : ∀ r, z ≤ mixedLastRep P a w r ∧ mixedLastRep P a w r ≤ a + w := by
    intro r
    have h := ZMod.val_lt (r - (z : ZMod P))
    simp only [mixedLastRep]
    change z ≤ z + (r - (z : ZMod P)).val ∧ z + (r - (z : ZMod P)).val ≤ a + w
    omega
  have repr : ∀ r, (mixedLastRep P a w r : ZMod P) = r := by
    intro r
    simp only [mixedLastRep]
    change ((z + (r - (z : ZMod P)).val : ℕ) : ZMod P) = r
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  constructor
  · intro r
    have h := rng r
    exact ⟨by dsimp [z] at h; omega, by omega, repr r⟩
  · intro r t ne
    have rr := rng r
    have tt := rng t
    have corner : mixedLastRep P a w r + mixedLastRep P a w t < 2 * (a + w) := by
      by_contra bad
      have er : mixedLastRep P a w r = a + w := by omega
      have et : mixedLastRep P a w t = a + w := by omega
      apply ne
      apply Prod.ext
      · rw [← repr r, er]
      · rw [← repr t, et]
    have sumle : mixedLastRep P a w r + mixedLastRep P a w t ≤ a + w + l := by omega
    let g := (a + w + l - mixedLastRep P a w r - mixedLastRep P a w t) * s + σ
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : mixedLastRep P a w r * s + mixedLastRep P a w t * s +
          (a + w + l - mixedLastRep P a w r - mixedLastRep P a w t) * s = (a + w + l) * s := by
        rw [← add_mul, ← add_mul]
        congr 1
        omega
      dsimp [g]
      rw [add_mul (a + w)] at h
      omega
    · intro d
      have h := Nat.le_of_dvd σ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 d)
      omega
    · exact (Nat.mul_le_mul_right s (by omega : mixedLastRep P a w r ≤ R)).trans phys
    · exact (Nat.mul_le_mul_right s (by omega : mixedLastRep P a w t ≤ R)).trans phys
    · have lo : a + w + (l - (N - σ) / s) ≤
          mixedLastRep P a w r + mixedLastRep P a w t := by
        dsimp [z] at rr tt
        omega
      have le : a + w + l - mixedLastRep P a w r - mixedLastRep P a w t ≤ (N - σ) / s := by omega
      have h := (Nat.le_div_iff_mul_le s0).1 le
      dsimp [g]
      omega
    · dsimp [z] at rr tt
      omega

/-- Every integer in the last-score block is the representative of its residue. -/
theorem mixed_last_rep_of_interval {P a w x : ℕ} (P0 : 0 < P)
    (lo : a + w + 1 - P ≤ x) (hi : x ≤ a + w) :
    mixedLastRep P a w (x : ZMod P) = x := by
  have : NeZero P := ⟨P0.ne'⟩
  simp only [mixedLastRep]
  rw [← Nat.cast_sub lo, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- A point of the mixed square has an actual third exponent in the physical box
whenever its two positions satisfy the stated lower and upper square bounds. -/
theorem mixed_physical_third {s n v N a w R l σ i y : ℕ}
    (s0 : 0 < s) (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (iR : i ≤ R) (yR : y ≤ R)
    (quotient : (N - σ) / s ≤ l)
    (lo : a + w + (l - (N - σ) / s) ≤ i + y)
    (hi : i + y ≤ a + w + l) :
    ∃ g, y * s + i * s + g = n + v + (a + w) * s ∧ ¬s ∣ g ∧
      y * s ≤ N ∧ i * s ≤ N ∧ g ≤ N := by
  let g := (a + w + l - y - i) * s + σ
  refine ⟨g, ?_, ?_, (Nat.mul_le_mul_right s yR).trans phys,
    (Nat.mul_le_mul_right s iR).trans phys, ?_⟩
  · have h : y * s + i * s + (a + w + l - y - i) * s = (a + w + l) * s := by
      rw [← add_mul, ← add_mul]
      congr 1
      omega
    dsimp [g]
    rw [add_mul (a + w)] at h
    omega
  · intro d
    have h := Nat.le_of_dvd σ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 d)
    omega
  · have le : a + w + l - y - i ≤ (N - σ) / s := by omega
    have h := (Nat.le_div_iff_mul_le s0).1 le
    dsimp [g]
    omega

/-- The last `P` score sites are inactive on the leading grid. -/
theorem mixed_last_rep_inactive {s a w P : ℕ}
    (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (lead_grid : ∀ y, score X a s 0 y ≠ 0 → P ∣ y) (r : ZMod P) :
    score X a s 0 (mixedLastRep P a w r) = 0 := by
  by_contra ne
  have ya : mixedLastRep P a w r < a := by
    by_contra h
    exact ne (by simp [History.score, Nat.not_lt.mp h])
  have py := lead_grid _ ne
  have pd : P ∣ a - mixedLastRep P a w r := Nat.dvd_sub Pa py
  have plen := Nat.le_of_dvd (by omega : 0 < a - mixedLastRep P a w r) pd
  have lower : a + w + 1 - P ≤ mixedLastRep P a w r := by
    simp only [mixedLastRep]
    exact Nat.le_add_right _ _
  omega

/-- The actual inactive terminal square separates by `lem:skew-sums`.  The representative
map and its physical square fits are stated explicitly; one diagonal may be omitted.
No bound on the number of scores relative to `P` is used. -/
theorem mixed_fitted_square_separates (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R : ℕ} (P0 : 0 < P)
    (am : a * s = m) (s0 : 0 < s) (vs : v < s)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rp : ZMod P → ℕ) (repr : ∀ r, (rp r : ZMod P) = r)
    (rp0 : ∀ r, 0 < rp r) (rpR : ∀ r, rp r ≤ R)
    (inactive : ∀ r, score X a s 0 (rp r) = 0)
    (corner : ZMod P)
    (fits : ∀ r t, (r, t) ≠ (corner, corner) → ∃ g,
      rp r * s + rp t * s + g = n + v + (a + w) * s ∧ ¬s ∣ g ∧
      rp r * s ≤ N ∧ rp t * s ≤ N ∧ g ≤ N ∧ a + w + H ≤ rp r + rp t)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0) :
    ∀ r j, 0 < j → j ≤ w → ∀ x : ℤ,
      score X a s j (rp r) * (mixedExt (table Y n v s 0) H P (w - j) x -
        mixedExt (table Y n v s 0) H P (w - j) (x + rp r - a - j)) = 0 := by
  classical
  have : NeZero P := ⟨P0.ne'⟩
  let E := mixedExt (table Y n v s 0) H P
  have EP : ∀ v, Function.Periodic (E v) (P : ℤ) :=
    fun v => mixedExt_periodic _ _ _ _
  have red : ∀ v, ∀ z : ℤ, E v (((z : ZMod P)).val : ℤ) = E v z := by
    intro v z
    have p := (EP v).sub_int_mul_eq (x := z) (z / P)
    rw [Int.cast_id] at p
    rw [ZMod.val_intCast, ← p, Int.emod_def, mul_comm]
  have redn : ∀ v (n : ℕ), E v (((n : ZMod P)).val : ℤ) = E v n := fun v n => by
    rw [← red v (n : ℤ), Int.cast_natCast]
  let α : Fin (w + 1) → ZMod P → HField := fun j r => score X a s j (rp r)
  let F : Fin (w + 1) → ZMod P → HField := fun j z => E (w - j) (z.val : ℤ)
  let c : Fin (w + 1) → ZMod P := fun j => -(a : ZMod P) - (j.val : ℕ)
  have D : ∀ (j : Fin (w + 1)) (r t : ZMod P), diffMatrix (α j) (F j) (c j) r t =
      -(score X a s j (rp r) * (E (w - j) (rp t) -
        E (w - j) ((rp t : ℤ) + rp r - a - j))) := by
    intro j r t
    have e1 : t + r + c j = (((rp t : ℤ) + rp r - a - j.val : ℤ) : ZMod P) := by
      dsimp [c]
      push_cast
      rw [repr, repr]
      ring
    have e2 : F j t = E (w - j) (rp t) := by
      dsimp [F]
      rw [← redn (w - j) (rp t), repr]
    have e3 : F j (t + r + c j) = E (w - j) ((rp t : ℤ) + rp r - a - j.val) := by
      dsimp [F]
      rw [e1, red]
    rw [diffMatrix, e2, e3]
    dsimp [α]
    ring
  have full : ∀ y t : ℕ, score X a s 0 y = 0 → ∑ j : Fin (w + 1),
      score X a s j y * (E (w - j) t - E (w - j) ((t : ℤ) + y - a - j.val)) =
      ∑ j ∈ Ico 1 (w + 1), score X a s j y *
        (E (w - j) t - E (w - j) ((t : ℤ) + y - a - j)) := by
    intro y t y0
    rw [Fin.sum_univ_eq_sum_range
      (fun j => score X a s j y * (E (w - j) t - E (w - j) ((t : ℤ) + y - a - j))),
      range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), y0, zero_mul, zero_add]
  have hskew : ∀ r t, (r, t) ≠ (corner, corner) →
      ∑ j, (diffMatrix (α j) (F j) (c j) r t +
        diffMatrix (α j) (F j) (c j) t r) = 0 := by
    intro r t ne
    obtain ⟨g, total, ng, yN, iN, gN, lo⟩ := fits r t ne
    have e := mixed_inactive_square_skew data pre (H := H) (P := P) (R := R)
      (y := rp r) (i := rp t) (g := g)
      am s0 vs (rp0 r) (rp0 t) grid total ng yN iN gN (by omega) (rpR t) (rpR r)
      (inactive r) (inactive t) agree
    rw [sum_add_distrib]
    simp only [D]
    rw [sum_neg_distrib, sum_neg_distrib, full _ _ (inactive r),
      full _ _ (inactive t), ← neg_add, e, neg_zero]
  have hinv : ∀ u v : Fin (w + 1), u < v → ∀ z ∈ shiftGroup (α u) (c u), ∀ i j,
      diffMatrix (α v) (F v) (c v) i (j + z) = diffMatrix (α v) (F v) (c v) i j := by
    intro u v uv z hz i j
    have uv' : u.val < v.val := uv
    have vlt := v.isLt
    have per : ∀ z ∈ shiftGroup (α u) (c u), ∀ x, F v (x + z) = F v x := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨r, hr, rfl⟩ := hz
        intro x
        have u0 : 0 < u.val := by
          rcases Nat.eq_zero_or_pos u.val with h0 | h0
          · exact absurd (show α u r = 0 by simpa [α, h0] using inactive r) hr
          · exact h0
        obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
        have e := (mul_eq_zero.1 (earlier (w - v + u) (by omega) u (by omega) (by omega)
          (rp r) t)).resolve_left hr
        rw [show w - v.val + u.val - u.val = w - v.val by omega] at e
        have e1 : (t : ZMod P) + (r + c u) =
            ((t + rp r - a - u.val : ℤ) : ZMod P) := by
          dsimp [c]
          push_cast
          rw [repr]
          ring
        dsimp [F]
        rw [e1, red, red]
        exact (sub_eq_zero.1 e).symm
      | zero => intro x; rw [add_zero]
      | add z t _ _ hz ht => intro x; rw [← add_assoc, ht, hz]
      | neg z _ hz => intro x; rw [← hz (x + -z), neg_add_cancel_right]
    rw [diffMatrix, diffMatrix,
      show j + z + i + c v = j + i + c v + z by ring, per z hz, per z hz]
  have zero := skew_sum_eq_zero α F c corner hskew hinv
  intro r j j0 jw x
  have e := zero ⟨j, by omega⟩ r (x : ZMod P)
  have e1 : (x : ZMod P) + r + c ⟨j, by omega⟩ =
      ((x + rp r - a - j : ℤ) : ZMod P) := by
    dsimp [c]
    push_cast
    rw [repr]
    ring
  rw [diffMatrix, e1] at e
  dsimp [α, F] at e
  rw [red, red] at e
  linear_combination -e

/-- Separation on the paper's actual last-`P` mixed square, at arbitrary prefix length.
Only the final diagonal may be omitted; all other physical fits are derived. -/
theorem mixed_last_square_separates (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ y, score X a s 0 y ≠ 0 → P ∣ y)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0) :
    ∀ r j, 0 < j → j ≤ w → ∀ x : ℤ,
      score X a s j (mixedLastRep P a w r) *
        (mixedExt (table Y n v s 0) H P (w - j) x -
         mixedExt (table Y n v s 0) H P (w - j) (x + mixedLastRep P a w r - a - j)) = 0 := by
  have geom := mixed_last_square_geometry (w := w) s0 P0 large σ0 σs σN split phys hprefix
    endfit quotient (by omega : l - (N - σ) / s ≤ 1)
  apply mixed_fitted_square_separates data pre P0 am s0 vs grid (mixedLastRep P a w)
    (fun r => (geom.1 r).2.2) (fun r => (geom.1 r).1) (fun r => (geom.1 r).2.1)
    (mixed_last_rep_inactive P0 large Pa lead_grid) ((a + w : ℕ) : ZMod P) ?_ agree earlier
  intro r t ne
  have h := geom.2 r t ne
  simpa only [Hdef] using h

/-- The positive-landing strengthening fails in a physically fitting mixed square, even
in the paper's `T ≥ A` branch.  The zero is a joint landing, not an individual pad. -/
theorem mixed_joint_zero_fits_example :
    let a := 12; let W := 12; let P := 4; let H := 0; let i := 16; let y := 8
    let s := 2; let n := 51; let R := 25; let g := 51
    3 * P ≤ a ∧ P ∣ a ∧ P ∣ y ∧ 0 < y ∧ y < a ∧
    a ≤ W + H ∧ W + H ≤ i ∧ i ≤ R ∧ y ≤ R ∧
    a + W + H = i + y ∧ i + y - a - W = 0 ∧
    n = R * s + 1 ∧ y * s ≤ n ∧ i * s ≤ n ∧ g ≤ n ∧
    y * s + i * s + g = n + (a + W) * s := by
  norm_num

/-- Transfer the two already-paid lower-grade terms from the mixed cyclic extension to
their actual table entries.  Each nonzero coefficient has its own endpoint-range check. -/
theorem mixed_paid_of_fitted_extension {s a w v y i j z H P R : ℕ}
    (landing : i + y = a + j + z)
    (agree : ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (fit_y : score X a s j y ≠ 0 → max 1 (w - j + H) ≤ i ∧ i ≤ R ∧
      max 1 (w - j + H) ≤ z ∧ z ≤ R)
    (fit_i : score X a s j i ≠ 0 → max 1 (w - j + H) ≤ y ∧ y ≤ R ∧
      max 1 (w - j + H) ≤ z ∧ z ≤ R)
    (pay_y : score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) z) = 0)
    (pay_i : score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) y -
       mixedExt (table Y n v s 0) H P (w - j) z) = 0) :
    score X a s j y * (table Y n v s 0 (w - j) i
        - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
     + score X a s j i * (table Y n v s 0 (w - j) y
        - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) = 0 := by
  have zeq : (z : ℤ) = (i : ℤ) + y - a - j := by
    have h := congrArg (fun k : ℕ => (k : ℤ)) landing
    push_cast at h
    omega
  have zeq' : (z : ℤ) = (y : ℤ) + i - a - j := by omega
  rw [← zeq, ← zeq']
  have hy : score X a s j y * (table Y n v s 0 (w - j) i - table Y n v s 0 (w - j) z) = 0 := by
    by_cases c : score X a s j y = 0
    · rw [c, zero_mul]
    · obtain ⟨il, ih, zl, zh⟩ := fit_y c
      rwa [agree i il ih, agree z zl zh] at pay_y
  have hi : score X a s j i * (table Y n v s 0 (w - j) y - table Y n v s 0 (w - j) z) = 0 := by
    by_cases c : score X a s j i = 0
    · rw [c, zero_mul]
    · obtain ⟨yl, yh, zl, zh⟩ := fit_i c
      rwa [agree y yl yh, agree z zl zh] at pay_i
  rw [hy, hi, add_zero]

/-- Each strictly earlier score transfers its two lower-grade payments to the actual
mixed equation: positivity and both translated endpoint checks follow from the
current square and the support of each active score. -/
theorem mixed_earlier_paid_of_induction {s a w v y i j H P R : ℕ}
    (jw : j < w) (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (pay_y : score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) ((i + y - a - j : ℕ) : ℤ)) = 0)
    (pay_i : score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) y -
       mixedExt (table Y n v s 0) H P (w - j) ((i + y - a - j : ℕ) : ℤ)) = 0) :
    score X a s j y * (table Y n v s 0 (w - j) i
        - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
     + score X a s j i * (table Y n v s 0 (w - j) y
        - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) = 0 := by
  apply mixed_paid_of_fitted_extension (z := i + y - a - j) (H := H) (P := P) (R := R)
    (by omega) agree ?_ ?_ pay_y pay_i
  · intro ne
    have site : y < a + j := by
      by_contra c
      exact ne (by simp [History.score, Nat.not_lt.mp c])
    exact mixed_earlier_active_fits (by omega) (Or.inl jw) lo iR site
  · intro ne
    have site : i < a + j := by
      by_contra c
      exact ne (by simp [History.score, Nat.not_lt.mp c])
    exact mixed_earlier_transpose_fits (by omega) (Or.inl jw) lo yR site

/-- First-frequency separation on the actual normalized scores, followed by the
positive-fit transfer for a strictly earlier score.  Only the two named rows of the
current cyclic sum are required to vanish. -/
theorem mixed_separated_earlier_fit {s a w v y i j H P R : ℕ}
    (P0 : 0 < P) (j0 : 0 < j) (jw : j < w)
    (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (zero_y : ∀ x, ∑ b ∈ Ico 1 (w + 1), score X a s b y *
      (mixedExt (table Y n v s 0) H P (w - b) x -
       mixedExt (table Y n v s 0) H P (w - b) (x + y - a - b)) = 0)
    (zero_i : ∀ x, ∑ b ∈ Ico 1 (w + 1), score X a s b i *
      (mixedExt (table Y n v s 0) H P (w - b) x -
       mixedExt (table Y n v s 0) H P (w - b) (x + i - a - b)) = 0) :
    score X a s j y * (table Y n v s 0 (w - j) i
        - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
     + score X a s j i * (table Y n v s 0 (w - j) y
        - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) = 0 := by
  let E := mixedExt (table Y n v s 0) H P
  have sep_y := separate_terms P0 (fun j y => score X a s j y) E
    (fun t _ => mixedExt_periodic _ _ _ _) earlier y zero_y
  have sep_i := separate_terms P0 (fun j y => score X a s j y) E
    (fun t _ => mixedExt_periodic _ _ _ _) earlier i zero_i
  have py := sep_y j j0 (by omega) (i : ℤ)
  have pi := sep_i j j0 (by omega) (y : ℤ)
  have z : ((i + y - a - j : ℕ) : ℤ) = (i : ℤ) + y - a - j := by
    have h : a + j ≤ i + y := by omega
    rw [Nat.cast_sub (by omega : j ≤ i + y - a), Nat.cast_sub (by omega : a ≤ i + y)]
    push_cast
    ring
  rw [← z] at py
  have zi : (y : ℤ) + i - a - j = ((i + y - a - j : ℕ) : ℤ) := by rw [z]; ring
  rw [zi] at pi
  exact mixed_earlier_paid_of_induction jw lo iR yR agree py pi

/-- A mixed inactive row whose transpose has been cleared on `P-1` consecutive
fitted starts vanishes on the whole cycle.  The zero mean supplies the one missing
start; first-frequency separation then pays every score on that row. -/
theorem mixed_cleared_row_separates {s a w v y H P : ℕ} {lo : ℤ}
    (P0 : 0 < P)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (skew : ∀ x, lo ≤ x → x < lo + P - 1 →
      (∑ b ∈ Ico 1 (w + 1), score X a s b y *
        (mixedExt (table Y n v s 0) H P (w - b) x -
         mixedExt (table Y n v s 0) H P (w - b) (x + y - a - b))) +
      (∑ b ∈ Ico 1 (w + 1), score X a s b x.toNat *
        (mixedExt (table Y n v s 0) H P (w - b) y -
         mixedExt (table Y n v s 0) H P (w - b) ((y : ℤ) + x.toNat - a - b))) = 0)
    (cleared : ∀ x, lo ≤ x → x < lo + P - 1 →
      ∑ b ∈ Ico 1 (w + 1), score X a s b x.toNat *
        (mixedExt (table Y n v s 0) H P (w - b) y -
         mixedExt (table Y n v s 0) H P (w - b) ((y : ℤ) + x.toNat - a - b)) = 0) :
    ∀ j, 0 < j → j ≤ w → ∀ x,
      score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) x -
        mixedExt (table Y n v s 0) H P (w - j) (x + y - a - j)) = 0 := by
  let E := mixedExt (table Y n v s 0) H P
  let T : ℤ → HField := fun x => ∑ b ∈ Ico 1 (w + 1), score X a s b y *
    (E (w - b) x - E (w - b) (x + y - a - b))
  have per : Function.Periodic T (P : ℤ) := by
    intro x
    dsimp [T]
    apply sum_congr rfl
    intro b hb
    have h := mixedExt_periodic (table Y n v s 0) H P (w - b)
    change Function.Periodic (E (w - b)) (P : ℤ) at h
    change score X a s b y * (E (w - b) (x + P) -
      E (w - b) (x + P + y - a - b)) = _
    rw [h, show x + P + y - a - b = x + y - a - b + P by ring, h]
  have mean : ∀ x, ∑ m ∈ range P, T (x + m) = 0 := by
    intro x
    calc
      ∑ m ∈ range P, T (x + m) =
          ∑ b ∈ Ico 1 (w + 1), score X a s b y *
            ∑ m ∈ range P, (E (w - b) (x + m) - E (w - b) (x + m + (y - (a : ℤ) - b))) := by
              dsimp [T]
              simp only [mul_sum]
              rw [sum_comm]
              apply sum_congr rfl
              intro b hb
              apply sum_congr rfl
              intro m hm
              congr 2
              ring
      _ = 0 := by
        apply sum_eq_zero
        intro b hb
        have he : Function.Periodic (E (w - b)) (P : ℤ) :=
          mixedExt_periodic (table Y n v s 0) H P (w - b)
        rw [sum_sub_distrib, sum_range_periodic_shift _ P he, sub_self, mul_zero]
  have window : ∀ x, lo ≤ x → x < lo + P - 1 → T x = 0 := by
    intro x xl xh
    have h := skew x xl xh
    rw [cleared x xl xh, add_zero] at h
    exact h
  have all := eq_zero_of_periodic_window T P P0 per mean lo window
  exact separate_terms P0 (fun j y => score X a s j y) E
    (fun t _ => mixedExt_periodic _ _ _ _) earlier y all

/-- Every inactive row from `P` to the last score is cleared using the physically
fitted terminal square.  The conclusion is valid also for `w ≥ P`, including the
`T ≥ A` regime; no short-prefix condition is assumed. -/
theorem mixed_large_inactive_separates (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ y : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ z, score X a s 0 z ≠ 0 → P ∣ z)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (Py : P ≤ y) (yw : y < a + w) (inactive_y : score X a s 0 y = 0) :
    ∀ j, 0 < j → j ≤ w → ∀ x : ℤ,
      score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) x -
        mixedExt (table Y n v s 0) H P (w - j) (x + y - a - j)) = 0 := by
  let z := a + w + 1 - P
  have square := mixed_last_square_separates data pre s0 P0 large Pa am vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier
  apply mixed_cleared_row_separates (lo := (z : ℤ)) P0 earlier
  · intro x xl xh
    have xnonneg : 0 ≤ x := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le xnonneg
    have kl : z ≤ k := by exact_mod_cast xl
    have kh : k ≤ a + w := by dsimp [z] at kl ⊢; omega
    have rep : mixedLastRep P a w (k : ZMod P) = k :=
      mixed_last_rep_of_interval P0 kl kh
    have kR : k ≤ R := by omega
    have k0 : 0 < k := by dsimp [z] at kl; omega
    have kylo : a + w + (l - (N - σ) / s) ≤ k + y := by
      dsimp [z] at kl
      omega
    have kyhi : k + y ≤ a + w + l := by omega
    obtain ⟨g, tot, ng, yN, iN, gN⟩ :=
      mixed_physical_third s0 σ0 σs σN split phys kR (by omega) quotient kylo kyhi
    have inactive_k := mixed_last_rep_inactive (w := w) P0 large Pa lead_grid (k : ZMod P)
    rw [rep] at inactive_k
    have e := mixed_inactive_square_skew data pre (H := H) (P := P) (R := R)
      am s0 vs (by omega : 0 < y) k0 grid tot ng yN iN gN (by omega) kR (by omega)
      inactive_y inactive_k agree
    simpa using e
  · intro x xl xh
    have xnonneg : 0 ≤ x := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le xnonneg
    have kl : z ≤ k := by exact_mod_cast xl
    have kh : k ≤ a + w := by dsimp [z] at kl ⊢; omega
    have rep : mixedLastRep P a w (k : ZMod P) = k :=
      mixed_last_rep_of_interval P0 kl kh
    simp only [Int.toNat_natCast]
    apply sum_eq_zero
    intro j hj
    have j0 : 0 < j := (mem_Ico.mp hj).1
    have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
    have e := square (k : ZMod P) j j0 jw y
    rw [rep] at e
    exact e

/-- Small inactive rows are cleared by their large inactive mirrors.  Dates are
tested modulo `P`, so the argument remains valid when `w ≥ P`. -/
theorem mixed_small_inactive_separates (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ y : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ z, score X a s 0 z ≠ 0 → P ∣ z)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (y0 : 0 < y) (yP : y < P) :
    ∀ j, 0 < j → j ≤ w → ∀ x : ℤ,
      score X a s j y * (mixedExt (table Y n v s 0) H P (w - j) x -
        mixedExt (table Y n v s 0) H P (w - j) (x + y - a - j)) = 0 := by
  let E := mixedExt (table Y n v s 0) H P
  let T : ℤ → HField := fun x => ∑ j ∈ Ico 1 (w + 1), score X a s j y *
    (E (w - j) x - E (w - j) (x + y - a - j))
  have EP : ∀ v, Function.Periodic (E v) (P : ℤ) :=
    fun v => mixedExt_periodic _ _ _ _
  have Ay : score X a s 0 y = 0 := by
    by_contra z
    have h := Nat.le_of_dvd y0 (lead_grid y z)
    omega
  have each : ∀ j ∈ Ico 1 (w + 1), score X a s j y ≠ 0 →
      (∀ x : ℤ, E (w - j) x - E (w - j) (x + y - a - j) = 0)
        ∨ Function.Periodic (E (w - j)) (y : ℤ) := by
    intro j hj active
    have jj := mem_Ico.mp hj
    have yj : y < a + j := by
      by_contra h
      exact active (by simp [History.score, Nat.not_lt.mp h])
    by_cases same : (P : ℤ) ∣ (j : ℤ) - y
    · refine Or.inl fun x => sub_eq_zero.mpr ?_
      have div : (P : ℤ) ∣ (y : ℤ) - a - j := by
        have pa : (P : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr Pa
        have h := dvd_neg.mpr (same.add pa)
        convert h using 1 <;> ring_nf
      obtain ⟨k, hk⟩ := div
      have e := (EP (w - j)).int_mul k x
      rw [Int.cast_id, show k * (P : ℤ) = (y : ℤ) - a - j by rw [hk, mul_comm]] at e
      rw [show x + y - a - j = x + ((y : ℤ) - a - j) by ring, e]
    · have mirror_active : score X a s j (a + j - y) ≠ 0 := by
        rw [score_skew (arrayFacts data pre) y0 yj]
        exact neg_ne_zero.mpr active
      have mirror_off : ¬P ∣ a + j - y := by
        intro d
        have d' : (P : ℤ) ∣ (j : ℤ) - y := by
          have dd : (P : ℤ) ∣ ((a + j - y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr d
          have dd := dd.sub (Int.natCast_dvd_natCast.mpr Pa)
          rwa [Nat.cast_sub (by omega), Nat.cast_add,
            show (a : ℤ) + j - y - a = j - y by ring] at dd
        exact same d'
      have mirror_zero : score X a s 0 (a + j - y) = 0 := by
        by_contra c
        exact mirror_off (lead_grid _ c)
      have shifted := mixed_large_inactive_separates data pre s0 P0 large Pa am vs σ0 σs σN
        split phys hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier
        (y := a + j - y) (by omega) (by omega) mirror_zero j (by omega) (by omega)
      refine Or.inr fun x => ?_
      have e := shifted (x + y)
      rw [show x + y + ((a + j - y : ℕ) : ℤ) - a - j = x by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left mirror_active)
  have Ty : Function.Periodic T (y : ℤ) := fun x => by
    dsimp [T]
    refine sum_congr rfl fun j hj => ?_
    by_cases z : score X a s j y = 0
    · rw [z, zero_mul, zero_mul]
    rcases each j hj z with e | e
    · rw [e, e]
    · rw [show x + y + y - a - j = x + y - a - j + y by ring, e, e]
  have Tsum : ∀ x : ℤ, ∑ m ∈ range y, T (x + m) = 0 := fun x => by
    dsimp [T]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum]
    by_cases z : score X a s j y = 0
    · rw [z, zero_mul]
    rcases each j hj z with e | e
    · exact mul_eq_zero_of_right _ (sum_eq_zero fun m _ => e (x + m))
    rw [sum_sub_distrib,
      sum_congr rfl (fun m _ => by
        rw [show x + m + y - a - j = x + m + ((y : ℤ) - a - j) by ring] :
        ∀ m ∈ range y, E (w - j) (x + m + y - a - j)
          = E (w - j) (x + m + ((y : ℤ) - a - j))),
      sum_range_periodic_shift _ y e, sub_self, mul_zero]
  have square := mixed_last_square_separates data pre s0 P0 large Pa am vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier
  have Tzero : ∀ x, T x = 0 := eq_zero_of_periodic_window T y y0 Ty Tsum ((a : ℤ) + w + 1 - y)
    fun x xl xh => by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have kl : a + w + 1 - P ≤ k := by omega
      have kh : k ≤ a + w := by omega
      have k0 : 0 < k := by omega
      have kR : k ≤ R := by omega
      have klo : a + w + (l - (N - σ) / s) ≤ k + y := by omega
      have khi : k + y ≤ a + w + l := by omega
      obtain ⟨g, tot, ng, yN, iN, gN⟩ :=
        mixed_physical_third s0 σ0 σs σN split phys kR (by omega) quotient klo khi
      have rep := mixed_last_rep_of_interval P0 kl kh
      have Ak := mixed_last_rep_inactive (w := w) P0 large Pa lead_grid (k : ZMod P)
      rw [rep] at Ak
      have e := mixed_inactive_square_skew data pre (H := H) (P := P) (R := R)
        am s0 vs y0 k0 grid tot ng yN iN gN (by omega) kR (by omega) Ay Ak agree
      have clr : ∑ j ∈ Ico 1 (w + 1), score X a s j k *
          (E (w - j) y - E (w - j) ((y : ℤ) + k - a - j)) = 0 := by
        apply sum_eq_zero
        intro j hj
        have e := square (k : ZMod P) j (mem_Ico.mp hj).1 (by have := (mem_Ico.mp hj).2; omega) y
        rw [rep] at e
        exact e
      change T k + _ = 0 at e
      rw [clr, add_zero] at e
      exact e
  exact separate_terms P0 (fun j y => score X a s j y) E
    (fun t _ => mixedExt_periodic _ _ _ _) earlier y Tzero

/-- The higher-score transpose at every positive inactive site is zero.  Sites beyond
the current score vanish by support; all earlier inactive sites were separated by the
actual mixed square and mirror arguments. -/
theorem mixed_inactive_transpose_zero (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ i : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ z, score X a s 0 z ≠ 0 → P ∣ z)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (i0 : 0 < i) (inactive_i : score X a s 0 i = 0) (x : ℤ) :
    ∑ j ∈ Ico 1 (w + 1), score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) x -
       mixedExt (table Y n v s 0) H P (w - j) (x + i - a - j)) = 0 := by
  apply sum_eq_zero
  intro j hj
  have j0 : 0 < j := (mem_Ico.mp hj).1
  have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
  by_cases below : i < a + w
  · by_cases Pi : P ≤ i
    · exact mixed_large_inactive_separates data pre s0 P0 large Pa am vs σ0 σs σN split phys
        hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier Pi below inactive_i j j0 jw x
    · exact mixed_small_inactive_separates data pre s0 P0 large Pa am vs σ0 σs σN split phys
        hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier i0 (by omega) j j0 jw x
  · have z : score X a s j i = 0 := by
      simp [History.score, show ¬i < a + j by omega]
    rw [z, zero_mul]

/-- The period, grid, and anchor inputs for a partial mixed prefix come from the
existing leading data and normalization, not from an additional bundle. -/
theorem mixed_actual_leading_facts (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y) {s w : ℕ}
    (s0 : 0 < s) (sp : s ∣ p) (through : (m / s + w) * s ≤ N) :
    0 < p / s ∧ 0 < Q / s ∧ p / s ∣ Q / s ∧ p / s ∣ m / s ∧
      3 * (p / s) ≤ m / s ∧ Q / s < m / s ∧
      (∀ z, score X (m / s) s 0 z ≠ 0 → p / s ∣ z) ∧
      score X (m / s) s 0 (m / s - Q / s) ≠ 0 ∧
      ∀ j, 0 < j → j ≤ w → ¬p / s ∣ j →
        score X (m / s) s j (m / s - Q / s) = 0 := by
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, _, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  have Pqle : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
  have lead : ∀ y, score X (m / s) s 0 y = leadScore h m s y := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold History.score
      split_ifs
      · rw [Nat.zero_mul, (arrayFacts data pre).X_row]
      · rfl
    · exact (leadScore_eq_score (arrayFacts data pre) sm y0).symm
  refine ⟨P0, q0, Pq, Pa, by omega, by omega, ?_, ?_, ?_⟩
  · intro z nz
    exact (sites z (by rwa [← lead])).2.2
  · rw [lead]
    exact anchor
  · intro j j0 jw jP
    refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0 jP ?_
    have h := (Nat.mul_le_mul_right s (show m / s + j ≤ m / s + w by omega)).trans through
    rwa [add_mul, as] at h

/-- The score and the unchanged leading list agree at every site, including zero. -/
theorem mixed_actual_lead_score_eq (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s y : ℕ} (sm : s ∣ m) :
    score X (m / s) s 0 y = leadScore h m s y := by
  rcases Nat.eq_zero_or_pos y with rfl | y0
  · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
    rw [z]
    unfold History.score
    split_ifs
    · rw [Nat.zero_mul, (arrayFacts data pre).X_row]
    · rfl
  · exact (leadScore_eq_score (arrayFacts data pre) sm y0).symm

/-- The active anchor gives its fitted `q`-step off the `P`-grid, without `w<P`.
The lower-grade agreements and products are precisely the strong-induction inputs. -/
theorem mixed_anchor_q_step (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ q i : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (q0 : 0 < q) (qa : q < a) (Pq : P ∣ q)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ z, score X a s 0 z ≠ 0 → P ∣ z)
    (anchor : score X a s 0 (a - q) ≠ 0)
    (anchor_off : ∀ j, 0 < j → j ≤ w → ¬P ∣ j → score X a s j (a - q) = 0)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (il : max 1 (w + H) + q ≤ i) (iR : i ≤ R) (off : ¬P ∣ i) :
    table Y n v s 0 w i = table Y n v s 0 w ((i : ℤ) - q) := by
  let y := a - q
  have y0 : 0 < y := by dsimp [y]; omega
  have yR : y ≤ R := by dsimp [y]; omega
  have ilo : a + w + (l - (N - σ) / s) ≤ i + y := by dsimp [y]; omega
  have ihi : i + y ≤ a + w + l := by dsimp [y]; omega
  obtain ⟨g, total, ng, yN, iN, gN⟩ :=
    mixed_physical_third s0 σ0 σs σN split phys iR yR quotient ilo ihi
  have i0 : 0 < i := by omega
  have inactive_i : score X a s 0 i = 0 := by
    by_contra ne
    exact off (lead_grid i ne)
  have t_i := mixed_inactive_transpose_zero data pre s0 P0 large Pa am vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier i0 inactive_i y
  have t_y : (∑ j ∈ Ico 1 (w + 1), score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) ((i : ℤ) + y - a - j))) = 0 := by
    apply sum_eq_zero
    intro j hj
    have j0 : 0 < j := (mem_Ico.mp hj).1
    have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
    by_cases pj : P ∣ j
    · have div : (P : ℤ) ∣ ((q : ℤ) + j) :=
        (Int.natCast_dvd_natCast.mpr Pq).add (Int.natCast_dvd_natCast.mpr pj)
      obtain ⟨k, hk⟩ := div
      have per := (mixedExt_periodic (table Y n v s 0) H P (w - j)).int_mul (-k) i
      rw [Int.cast_id] at per
      have shift : (i : ℤ) + y - a - j = i + (-k) * P := by
        dsimp [y]
        rw [Nat.cast_sub (by omega)]
        linear_combination -hk
      rw [shift, per, sub_self, mul_zero]
    · have z := anchor_off j j0 jw pj
      change score X a s j y = 0 at z
      rw [z, zero_mul]
  have e := mixed_current_equation data pre (H := H) (P := P) (R := R)
    am s0 vs y0 i0 grid total ng yN iN gN (by omega) iR yR agree
  change score X a s 0 y * _ + score X a s 0 i * _ + _ + _ = 0 at e
  rw [inactive_i, zero_mul, add_zero, t_i, add_zero] at e
  rw [t_y, add_zero] at e
  have step : (i : ℤ) + y - a = i - q := by
    dsimp [y]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [step] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left anchor)

/-- The active mixed anchor step with its grid, anchor, and dimensions supplied by
the actual leading-data producer.  Only lower-grade induction inputs remain. -/
theorem mixed_actual_anchor_q_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (il : max 1 (w + H) + Q / s ≤ i) (iR : i ≤ R) (off : ¬p / s ∣ i) :
    table Y n v s 0 w i = table Y n v s 0 w ((i : ℤ) - Q / s) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  exact mixed_anchor_q_step data pre s0 P0 large Pa q0 qa Pq (Nat.div_mul_cancel sm) vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid lead_grid anchor anchor_off agree earlier il iR off

/-- A fitted anchor step off `P` extends the zero-completed actual table to a
`q`-periodic function.  Only the stated physical interval is identified with it. -/
theorem mixed_anchor_periodic_extension {s n v w H P q R : ℕ}
    (q0 : 0 < q) (Pq : P ∣ q)
    (step : ∀ i : ℕ, max 1 (w + H) + q ≤ i → i ≤ R → ¬P ∣ i →
      table Y n v s 0 w i = table Y n v s 0 w ((i : ℤ) - q)) :
    ∃ g : ℤ → HField, Function.Periodic g (q : ℤ) ∧
      ∀ i : ℤ, ((max 1 (w + H) : ℕ) : ℤ) ≤ i → i ≤ R →
        g i = if (P : ℤ) ∣ i then 0 else table Y n v s 0 w i := by
  let f : ℤ → HField := fun i => if (P : ℤ) ∣ i then 0 else table Y n v s 0 w i
  have Pqz : (P : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr Pq
  have qstep : ∀ i : ℤ, (max 1 (w + H) : ℕ) + (q : ℤ) ≤ i → i ≤ R →
      f i = f (i - q) := by
    intro i il ih
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    dsimp [f]
    simp only [dvd_sub_left Pqz]
    split_ifs with d
    · rfl
    · have off : ¬P ∣ k := fun c => d (Int.natCast_dvd_natCast.mpr c)
      exact step k (by omega) (by omega) off
  exact exists_periodic_extension f q q0 ((max 1 (w + H) : ℕ) : ℤ) R qstep

/-- The active-row frequency step: a periodic leading list and a charge invariant under
the trial shift cannot cancel unless the charge and leading increment both vanish. -/
theorem mixed_active_frequency {q : ℕ} (q0 : 0 < q) {c : ℤ} {A : K}
    (g T : ℤ → K) (gq : Function.Periodic g (q : ℤ))
    (Tc : Function.Periodic T c) (active : A ≠ 0)
    (equation : ∀ x, A * (g x - g (x - c)) + T x = 0) :
    (∀ x, T x = 0) ∧ Function.Periodic g c := by
  have Tzero : ∀ x, T x = 0 := by
    intro x
    have total : ∑ m ∈ range q, (A * (g (x + m * c) - g (x + m * c - c)) +
        T (x + m * c)) = 0 := sum_eq_zero fun m _ => equation _
    have tel : ∑ m ∈ range q, (g (x + m * c) - g (x + m * c - c)) = 0 := by
      have z := sum_range_sub (fun m : ℕ => g (x + m * c - c)) q
      rw [Nat.cast_zero, zero_mul, add_zero] at z
      rw [show g (x + (q : ℤ) * c - c) = g (x - c) by
        have h := gq.int_mul c (x - c)
        rw [Int.cast_id] at h
        rw [← h]
        congr 1
        ring, sub_self] at z
      refine (sum_congr rfl fun m _ => ?_).trans z
      congr 2
      push_cast
      ring
    have con : ∑ m ∈ range q, T (x + m * c) = q * T x := by
      rw [sum_congr rfl fun m _ => Tc.nat_mul m x, sum_const, card_range, nsmul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, tel, mul_zero, zero_add, con] at total
    exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr q0.ne')
  refine ⟨Tzero, fun x => ?_⟩
  have h := equation (x + c)
  rw [Tzero, add_zero, add_sub_cancel_right] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left active)

omit [CharZero K] in
/-- Zeroing the `P`-grid preserves every shift divisible by `P`. -/
theorem periodic_mask_of_dvd {P c : ℤ} {f : ℤ → K}
    (Pc : P ∣ c) (per : Function.Periodic f P) :
    Function.Periodic (fun x => if P ∣ x then 0 else f x) c := by
  obtain ⟨k, hk⟩ := Pc
  have e : Function.Periodic f c := by
    have h := per.int_mul k
    simpa only [Int.cast_id, hk, mul_comm] using h
  intro x
  simp only [dvd_add_left (show P ∣ c from ⟨k, hk⟩), e x]

/-- The active row has a full `q`-window inside the actual interval whenever its
leading site is at or beyond the anchor. -/
theorem mixed_active_window_fits {a w H q y R : ℕ}
    (Hsmall : H ≤ 1) (qy : q ≤ y) (ya : y < a) (hprefix : a + w ≤ R) :
    max 1 (w + H) + (a - y) + q - 1 ≤ R := by omega

/-- A periodic active equation needs only one fitted `q`-window.  Its two summands
then separate by the finite-cycle frequency argument. -/
theorem mixed_active_frequency_from_window {q : ℕ} (q0 : 0 < q) {c lo : ℤ} {A : K}
    (g T : ℤ → K) (gq : Function.Periodic g (q : ℤ))
    (Tq : Function.Periodic T (q : ℤ)) (Tc : Function.Periodic T c) (active : A ≠ 0)
    (window : ∀ x, lo ≤ x → x < lo + q → A * (g x - g (x - c)) + T x = 0) :
    (∀ x, T x = 0) ∧ Function.Periodic g c := by
  let F : ℤ → K := fun x => A * (g x - g (x - c)) + T x
  have Fq : Function.Periodic F (q : ℤ) := fun x => by
    dsimp [F]
    rw [show x + q - c = x - c + q by ring, gq, gq, Tq]
  have Fzero : ∀ x, F x = 0 := by
    intro x
    have qpos : (0 : ℤ) < q := by exact_mod_cast q0
    have r0 := Int.emod_nonneg (x - lo) qpos.ne'
    have r1 := Int.emod_lt_of_pos (x - lo) qpos
    have h := Fq.sub_int_mul_eq (x := x) ((x - lo) / q)
    rw [Int.cast_id, show x - (x - lo) / q * q = lo + (x - lo) % q by
      have := Int.emod_add_mul_ediv (x - lo) q
      linear_combination -this] at h
    rw [← h]
    exact window _ (by omega) (by omega)
  exact mixed_active_frequency q0 g T gq Tc active Fzero

/-- An actual active row supplies the complete fitted `q`-window.  Its off-grid
charge vanishes and the fitted `q`-extension gains the leading complementary shift. -/
theorem mixed_actual_active_row (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {s a w v H P R l σ q y : ℕ}
    (s0 : 0 < s) (P0 : 0 < P) (large : 3 * P ≤ a) (Pa : P ∣ a)
    (q0 : 0 < q) (Pq : P ∣ q) (qy : q ≤ y) (ya : y < a)
    (am : a * s = m) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l * s + σ) (phys : R * s ≤ N)
    (hprefix : a + w ≤ R) (endfit : R ≤ l + 1)
    (quotient : (N - σ) / s ≤ l) (Hdef : H = l - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lead_grid : ∀ z, score X a s 0 z ≠ 0 → P ∣ z) (active : score X a s 0 y ≠ 0)
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X a s b z * (mixedExt (table Y n v s 0) H P (t - b) x -
        mixedExt (table Y n v s 0) H P (t - b) (x + z - a - b)) = 0)
    (g : ℤ → HField) (gq : Function.Periodic g (q : ℤ))
    (gagree : ∀ x : ℤ, ((max 1 (w + H) : ℕ) : ℤ) ≤ x → x ≤ R →
      g x = if (P : ℤ) ∣ x then 0 else table Y n v s 0 w x) :
    (∀ x : ℤ, ¬(P : ℤ) ∣ x →
      ∑ j ∈ Ico 1 (w + 1), score X a s j y *
        (mixedExt (table Y n v s 0) H P (w - j) x -
         mixedExt (table Y n v s 0) H P (w - j) (x + y - a - j)) = 0) ∧
      Function.Periodic g ((a : ℤ) - y) := by
  let c : ℤ := (a : ℤ) - y
  let L : ℤ := ((max 1 (w + H) : ℕ) : ℤ)
  let E := mixedExt (table Y n v s 0) H P
  let T : ℤ → HField := fun x => ∑ j ∈ Ico 1 (w + 1), score X a s j y *
    (E (w - j) x - E (w - j) (x + y - a - j))
  let M : ℤ → HField := fun x => if (P : ℤ) ∣ x then 0 else T x
  have Pc : (P : ℤ) ∣ c := by
    dsimp [c]
    exact (Int.natCast_dvd_natCast.mpr Pa).sub (Int.natCast_dvd_natCast.mpr (lead_grid y active))
  have Pqz : (P : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr Pq
  have TP : Function.Periodic T (P : ℤ) := by
    intro x
    dsimp [T]
    refine sum_congr rfl fun j hj => ?_
    have per := mixedExt_periodic (table Y n v s 0) H P (w - j)
    change Function.Periodic (E (w - j)) (P : ℤ) at per
    rw [show x + P + y - a - j = x + y - a - j + P by ring, per, per]
  have Mq : Function.Periodic M (q : ℤ) := periodic_mask_of_dvd Pqz TP
  have Mc : Function.Periodic M c := periodic_mask_of_dvd Pc TP
  have window : ∀ x, L + c ≤ x → x < L + c + q →
      score X a s 0 y * (g x - g (x - c)) + M x = 0 := by
    intro x xl xh
    have bound := mixed_active_window_fits Hsmall qy ya hprefix
    have c0 : 0 ≤ c := by dsimp [c]; omega
    have xL : L ≤ x := by omega
    have xR : x ≤ R := by dsimp [L, c] at *; omega
    have xcl : L ≤ x - c := by omega
    have xch : x - c ≤ R := by omega
    have gx := gagree x xL xR
    have gxc := gagree (x - c) xcl xch
    by_cases d : (P : ℤ) ∣ x
    · have dc : (P : ℤ) ∣ x - c := d.sub Pc
      rw [ite_eq_left d] at gx
      rw [ite_eq_left dc] at gxc
      dsimp [M]
      rw [ite_eq_left d, gx, gxc, sub_self, mul_zero, add_zero]
    · have dc : ¬(P : ℤ) ∣ x - c := fun h => d (by
        have e := h.add Pc
        simpa using e)
      rw [ite_eq_right d] at gx
      rw [ite_eq_right dc] at gxc
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
      have iR : i ≤ R := by exact_mod_cast xR
      have i0 : 0 < i := by dsimp [L] at xL; omega
      have off : ¬P ∣ i := fun h => d (Int.natCast_dvd_natCast.mpr h)
      have inactive_i : score X a s 0 i = 0 := by
        by_contra ne
        exact off (lead_grid i ne)
      have y0 : 0 < y := by omega
      have yR : y ≤ R := by omega
      have ilo : a + w + (l - (N - σ) / s) ≤ i + y := by dsimp [L, c] at xl; omega
      have ihi : i + y ≤ a + w + l := by omega
      obtain ⟨z, total, ng, yN, iN, zN⟩ :=
        mixed_physical_third s0 σ0 σs σN split phys iR yR quotient ilo ihi
      have trans := mixed_inactive_transpose_zero data pre s0 P0 large Pa am vs σ0 σs σN
        split phys hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier i0 inactive_i y
      have e := mixed_current_equation data pre (H := H) (P := P) (R := R)
        am s0 vs y0 i0 grid total ng yN iN zN (by omega) iR yR agree
      rw [inactive_i, zero_mul, add_zero, trans, add_zero] at e
      have ix : (i : ℤ) + y - a = i - c := by dsimp [c]; ring
      rw [ix] at e
      dsimp [M]
      rw [ite_eq_right d, gx, gxc]
      dsimp [T, E]
      have shift : ∀ j : ℕ, (i : ℤ) + y - a - j = i - c - j := by
        intro j
        dsimp [c]
        ring
      simp_rw [shift]
      exact e
  have result := mixed_active_frequency_from_window q0 g M gq Mq Mc active window
  refine ⟨?_, result.2⟩
  intro x off
  have h := result.1 x
  simpa only [M, ite_eq_right off, T, E] using h

/-- The actual mixed table has a fitted `P`-periodic completion off the grid, for
arbitrary prefix length.  Lower-grade agreement and separation are the only
induction inputs; values on the grid are deliberately set to zero. -/
theorem mixed_actual_offgrid_period (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0) :
    ∃ g : ℤ → HField, Function.Periodic g ((p / s : ℕ) : ℤ) ∧
      ∀ i : ℤ, ((max 1 (w + H) : ℕ) : ℤ) ≤ i → i ≤ R →
        g i = if ((p / s : ℕ) : ℤ) ∣ i then 0 else table Y n v s 0 w i := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  have step : ∀ i : ℕ, max 1 (w + H) + Q / s ≤ i → i ≤ R → ¬p / s ∣ i →
      table Y n v s 0 w i = table Y n v s 0 w ((i : ℤ) - Q / s) := by
    intro i il iR off
    exact mixed_actual_anchor_q_step data LD pQ low mN pre s0 sp vs σ0 σs σN split phys hprefix
      endfit quotient Hdef Hsmall grid agree earlier il iR off
  obtain ⟨g, gq, gagree⟩ := mixed_anchor_periodic_extension q0 Pq step
  obtain ⟨_, _, _, _, _, sites, _, _, generate, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have gP : Function.Periodic g ((p / s : ℕ) : ℤ) := by
    apply generate (fun y y0 yq hy => absurd (leadScore_eq_zero_below data s0 sQ yq) hy) g gq
    intro y yq hy
    have site := sites y hy
    have active : score X (m / s) s 0 y ≠ 0 := by
      rw [← leadScore_eq_score (arrayFacts data pre) sm site.1]
      exact hy
    exact (mixed_actual_active_row data pre s0 P0 large Pa q0 Pq yq site.2.1
      (Nat.div_mul_cancel sm) vs σ0 σs σN split phys hprefix endfit quotient Hdef Hsmall
      grid lead_grid active agree earlier g gq gagree).2
  exact ⟨g, gP, gagree⟩

/-- A physical `P`-step of the actual mixed table off the grid, throughout the
true positive fitted interval and without a short-prefix restriction. -/
theorem mixed_actual_offgrid_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    {i : ℤ} (il : ((max 1 (w + H) : ℕ) : ℤ) ≤ i)
    (ih : i + (p / s : ℕ) ≤ R) (off : ¬((p / s : ℕ) : ℤ) ∣ i) :
    table Y n v s 0 w (i + (p / s : ℕ)) = table Y n v s 0 w i := by
  obtain ⟨g, gP, gagree⟩ := mixed_actual_offgrid_period data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
  have off' : ¬((p / s : ℕ) : ℤ) ∣ i + (p / s : ℕ) := by simpa using off
  have d0 : (0 : ℤ) ≤ (p / s : ℕ) := by positivity
  have a := gagree i il (by omega)
  have b := gagree (i + (p / s : ℕ)) (by omega) ih
  rw [ite_eq_right off] at a
  rw [ite_eq_right off'] at b
  rw [← b, gP, a]

omit [CharZero K] in
/-- A difference charge that vanishes off one residue has zero mean, hence vanishes
on that residue as well. -/
theorem mixed_charge_restore {a w P y : ℕ} (P0 : 0 < P) (A : ℕ → ℕ → K)
    (E : ℕ → ℤ → K) (per : ∀ v, Function.Periodic (E v) (P : ℤ))
    (off : ∀ x : ℤ, ¬(P : ℤ) ∣ x →
      ∑ j ∈ Ico 1 (w + 1), A j y * (E (w - j) x - E (w - j) (x + y - a - j)) = 0) :
    ∀ x, ∑ j ∈ Ico 1 (w + 1), A j y *
      (E (w - j) x - E (w - j) (x + y - a - j)) = 0 := by
  let T : ℤ → K := fun x => ∑ j ∈ Ico 1 (w + 1), A j y *
    (E (w - j) x - E (w - j) (x + y - a - j))
  have mean : ∀ x, ∑ m ∈ range P, T (x + m) = 0 := by
    intro x
    dsimp [T]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_sum, sum_sub_distrib,
      sum_congr rfl (fun m _ => by
        rw [show x + m + y - a - j = x + m + ((y : ℤ) - a - j) by ring] :
        ∀ m ∈ range P, E (w - j) (x + m + y - a - j)
          = E (w - j) (x + m + ((y : ℤ) - a - j))),
      sum_range_periodic_shift _ P (per _), sub_self, mul_zero]
  intro x
  by_cases d : (P : ℤ) ∣ x
  swap
  · exact off x d
  have h := mean x
  rw [sum_eq_single 0 (fun k hk k0 => ?_)
    (fun c => absurd (mem_range.mpr P0) c), Nat.cast_zero, add_zero] at h
  · exact h
  · apply off
    intro hkdiv
    have dk : (P : ℤ) ∣ (k : ℤ) := (Int.dvd_add_right d).mp hkdiv
    have kle := Nat.le_of_dvd (by omega : 0 < k) (Int.natCast_dvd_natCast.mp dk)
    have kr := mem_range.mp hk
    omega

/-- The full higher-score charge on an actual active row is zero: the off-grid
frequency calculation is completed at the grid residue by zero mean. -/
theorem mixed_actual_active_charge_zero (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (active : score X (m / s) s 0 y ≠ 0) :
    ∀ x : ℤ, ∑ j ∈ Ico 1 (w + 1), score X (m / s) s j y *
      (mixedExt (table Y n v s 0) H (p / s) (w - j) x -
       mixedExt (table Y n v s 0) H (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  have y0 : 0 < y := by
    by_contra c
    have e : y = 0 := by omega
    subst y
    exact active (by simp [History.score, (arrayFacts data pre).X_row])
  have hy : leadScore h m s y ≠ 0 := by
    rw [leadScore_eq_score (arrayFacts data pre) sm y0]
    exact active
  obtain ⟨_, _, _, _, _, sites, _, _, _, _⟩ := leadScore_facts data LD pQ low mN s0 sp
  have site := sites y hy
  have yq : Q / s ≤ y := by
    by_contra c
    exact hy (leadScore_eq_zero_below data s0 sQ (by omega))
  obtain ⟨g, gP, gagree⟩ := mixed_actual_offgrid_period data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
  have gq : Function.Periodic g ((Q / s : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := Pq
    have h := gP.nat_mul k
    rw [hk]
    simpa only [Nat.cast_mul, mul_comm] using h
  have off := (mixed_actual_active_row data pre s0 P0 large Pa q0 Pq yq site.2.1
    (Nat.div_mul_cancel sm) vs σ0 σs σN split phys hprefix endfit quotient Hdef Hsmall
    grid lead_grid active agree earlier g gq gagree).1
  exact mixed_charge_restore P0 (fun j y => score X (m / s) s j y)
    (mixedExt (table Y n v s 0) H (p / s)) (fun t => mixedExt_periodic _ _ _ _) off

/-- Under the lower-grade induction hypotheses, every current-score product separates
on its complete partner cycle, including active rows and the grid residue. -/
theorem mixed_actual_separate (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0) :
    ∀ j, 0 < j → j ≤ w → ∀ y x,
      score X (m / s) s j y * (mixedExt (table Y n v s 0) H (p / s) (w - j) x -
        mixedExt (table Y n v s 0) H (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  intro j j0 jw y x
  by_cases active : score X (m / s) s 0 y ≠ 0
  · have rows := mixed_actual_active_charge_zero data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier active
    exact separate_terms P0 (fun j y => score X (m / s) s j y)
      (mixedExt (table Y n v s 0) H (p / s)) (fun t _ => mixedExt_periodic _ _ _ _)
      earlier y rows j j0 jw x
  · have inactive : score X (m / s) s 0 y = 0 := by simpa using active
    by_cases y0 : y = 0
    · subst y
      simp [History.score, (arrayFacts data pre).X_row]
    · have y0' : 0 < y := Nat.pos_of_ne_zero y0
      by_cases small : y < m / s + w
      · have rows : ∀ x, ∑ b ∈ Ico 1 (w + 1), score X (m / s) s b y *
            (mixedExt (table Y n v s 0) H (p / s) (w - b) x -
             mixedExt (table Y n v s 0) H (p / s) (w - b) (x + y - (m / s : ℕ) - b)) = 0 := by
          intro x
          exact mixed_inactive_transpose_zero data pre s0 P0 large Pa (Nat.div_mul_cancel sm) vs σ0 σs σN
            split phys hprefix endfit quotient Hdef Hsmall grid lead_grid agree earlier y0' inactive x
        exact separate_terms P0 (fun j y => score X (m / s) s j y)
          (mixedExt (table Y n v s 0) H (p / s)) (fun t _ => mixedExt_periodic _ _ _ _)
          earlier y rows j j0 jw x
      · have z : score X (m / s) s j y = 0 := by
          simp [History.score, show ¬y < m / s + j by omega]
        rw [z, zero_mul]

/-- In the far regime, a fitted pure mixed equation gives every actual complementary
leading shift.  All higher products are supplied by `mixed_actual_separate`. -/
theorem mixed_actual_far_leading_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (ia : m / s ≤ i)
    (active : score X (m / s) s 0 y ≠ 0)
    (il : max 1 (w + H) + (m / s - y) ≤ i) (iR : i ≤ R) :
    table Y n v s 0 w ((i : ℤ) + y - (m / s : ℕ)) = table Y n v s 0 w i := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  have y0 : 0 < y := by
    by_contra c
    have e : y = 0 := by omega
    subst y
    exact active (by simp [History.score, (arrayFacts data pre).X_row])
  have ya : y < m / s := by
    by_contra c
    exact active (by simp [History.score, Nat.not_lt.mp c])
  have yR : y ≤ R := by omega
  have i0 : 0 < i := by omega
  have ilo : m / s + w + (l' - (N - σ) / s) ≤ i + y := by omega
  have ihi : i + y ≤ m / s + w + l' := by omega
  obtain ⟨g, total, ng, yN, iN, gN⟩ :=
    mixed_physical_third s0 σ0 σs σN split phys iR yR quotient ilo ihi
  have inactive_i : score X (m / s) s 0 i = 0 := by
    simp [History.score, show ¬i < m / s by omega]
  have separated := mixed_actual_separate data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier
  have row_y : (∑ j ∈ Ico 1 (w + 1), score X (m / s) s j y *
      (mixedExt (table Y n v s 0) H (p / s) (w - j) i -
       mixedExt (table Y n v s 0) H (p / s) (w - j) ((i : ℤ) + y - (m / s : ℕ) - j))) = 0 := by
    exact sum_eq_zero fun j hj => separated j (mem_Ico.mp hj).1
      (by have := (mem_Ico.mp hj).2; omega) y i
  have row_i : (∑ j ∈ Ico 1 (w + 1), score X (m / s) s j i *
      (mixedExt (table Y n v s 0) H (p / s) (w - j) y -
       mixedExt (table Y n v s 0) H (p / s) (w - j) ((y : ℤ) + i - (m / s : ℕ) - j))) = 0 := by
    exact sum_eq_zero fun j hj => separated j (mem_Ico.mp hj).1
      (by have := (mem_Ico.mp hj).2; omega) i y
  have e := mixed_current_equation data pre (H := H) (P := p / s) (R := R)
    (Nat.div_mul_cancel sm) s0 vs y0 i0 grid total ng yN iN gN (by omega) iR yR agree
  rw [inactive_i, zero_mul, add_zero, row_y, add_zero, row_i, add_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)).symm

omit [CharZero K] in
/-- The far pure-grid cycle: complementary fitted leading shifts generate a constant
block of length `M`, and one active shift propagates it to the true right endpoint.
This is the `T ≥ A` branch after division by the old period. -/
theorem mixed_far_grid_cycle {M T B : ℕ} (M0 : 0 < M) (W A : ℕ → K)
    (A0 : A 0 = 0)
    (symm : ∀ d, 0 < d → d < M → A d ≠ 0 → A (M - d) ≠ 0)
    (generate : AddSubgroup.closure
      {z : ZMod M | ∃ d, d < M ∧ A d ≠ 0 ∧ (d : ZMod M) = z} = ⊤)
    (room : T + M - 1 ≤ B)
    (step : ∀ d, 0 < d → d < M → A d ≠ 0 → ∀ x,
      T ≤ x → x + d ≤ B → W (x + d) = W x)
    (anchor : ∃ d, 0 < d ∧ d < M ∧ A d ≠ 0) :
    ∀ x, T ≤ x → x ≤ B → W x = W T := by
  have : NeZero M := ⟨M0.ne'⟩
  let F : ZMod M → K := fun z => W (T + z.val)
  have valadd : ∀ z : ZMod M, ∀ d : ℕ,
      (z + (d : ZMod M)).val = (z.val + d) % M := by
    intro z d
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have invariance : ∀ z ∈ {z : ZMod M | ∃ d, d < M ∧ A d ≠ 0 ∧ (d : ZMod M) = z},
      ∀ x, F (x + z) = F x := by
    intro z hz x
    obtain ⟨d, dM, ad, rfl⟩ := hz
    have d0 : 0 < d := Nat.pos_of_ne_zero fun h => ad (by rw [h, A0])
    have xv := x.val_lt
    dsimp [F]
    rw [valadd]
    by_cases h : x.val + d < M
    · rw [Nat.mod_eq_of_lt h]
      have e := step d d0 dM ad (T + x.val) (by omega) (by omega)
      simpa only [add_assoc] using e
    · have mod' : (x.val + d) % M = x.val + d - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [mod']
      have ad' := symm d d0 dM ad
      have e := step (M - d) (by omega) (by omega) ad' (T + (x.val + d - M))
        (by omega) (by omega)
      have eq : T + (x.val + d - M) + (M - d) = T + x.val := by omega
      rw [eq] at e
      exact e.symm
  have constant : ∀ x y : ZMod M, F x = F y :=
    eq_of_closure_eq_top_of_add_invariant generate invariance
  have block : ∀ x, T ≤ x → x < T + M → W x = W T := by
    intro x xl xh
    have h := constant ((x - T : ℕ) : ZMod M) 0
    dsimp [F] at h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero, add_zero] at h
    rwa [Nat.add_sub_of_le xl] at h
  obtain ⟨d, d0, dM, ad⟩ := anchor
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro xl xB
    by_cases small : x < T + M
    · exact block x xl small
    · have xd : T ≤ x - d := by omega
      have e := step d d0 dM ad (x - d) xd (by omega)
      rw [Nat.sub_add_cancel (by omega : d ≤ x)] at e
      rw [e]
      exact ih (x - d) (by omega) xd (by omega)

/-- The first positive grid index and the full `a/P`-site cycle fit the true
right endpoint.  Here `T` is exactly the ceiling in the manuscript. -/
theorem mixed_first_grid_fit {P a w H R : ℕ} (P0 : 0 < P) (Pa : P ∣ a)
    (Hsmall : H ≤ 1) (hprefix : a + w ≤ R) :
    let L := max 1 (w + H)
    let T := L ⌈/⌉ P
    L ≤ T * P ∧ T + a / P - 1 ≤ R / P := by
  let L := max 1 (w + H)
  let T := L ⌈/⌉ P
  have L0 : 0 < L := by dsimp [L]; omega
  have Lhi : L ≤ w + 1 := by dsimp [L]; omega
  have first : L ≤ T * P := by
    have e := (ceilDiv_le_iff_le_mul (a := P) (b := L) (c := T) P0).mp (le_rfl : T ≤ T)
    simpa only [mul_comm] using e
  have T0 : 0 < T := by
    by_contra h
    have : T = 0 := by omega
    rw [this, Nat.zero_mul] at first
    omega
  have prev : (T - 1) * P < L := by
    by_contra h
    have e : L ≤ P * (T - 1) := by
      rw [mul_comm]
      omega
    have t := (ceilDiv_le_iff_le_mul (a := P) (b := L) (c := T - 1) P0).mpr e
    dsimp [T] at t
    omega
  have aM : a / P * P = a := Nat.div_mul_cancel Pa
  have roommul : (T + a / P - 1) * P ≤ R := by
    have e : T + a / P - 1 = (T - 1) + a / P := by
      rw [Nat.add_comm T (a / P), Nat.add_sub_assoc T0, Nat.add_comm]
    rw [e, add_mul, aM]
    omega
  exact ⟨first, (Nat.le_div_iff_mul_le P0).mpr roommul⟩

/-- In the near case, an active grid index below `T` has a true reflected endpoint
`a+dP` inside the box. -/
theorem mixed_near_reflected_geometry {P a w H R d : ℕ}
    (P0 : 0 < P) (Pa : P ∣ a) (Hsmall : H ≤ 1) (hprefix : a + w ≤ R)
    (near : max 1 (w + H) ⌈/⌉ P < a / P)
    (dT : d < max 1 (w + H) ⌈/⌉ P) :
    d * P < max 1 (w + H) ∧ max 1 (w + H) ≤ a ∧
      d * P < a ∧ a + d * P ≤ R := by
  let L := max 1 (w + H)
  let T := L ⌈/⌉ P
  change T < a / P at near
  change d < T at dT
  have dL : d * P < L := by
    by_contra h
    have h' : L ≤ P * d := by rw [mul_comm]; omega
    have e := (ceilDiv_le_iff_le_mul (a := P) (b := L) (c := d) P0).mpr h'
    change T ≤ d at e
    omega
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  change L ≤ T * P ∧ T + a / P - 1 ≤ R / P at fits
  have TP : T * P ≤ a := by
    have t : T ≤ a / P := by omega
    have e := Nat.mul_le_mul_right P t
    rwa [Nat.div_mul_cancel Pa] at e
  have La : L ≤ a := le_trans fits.1 TP
  have Lhi : L ≤ w + 1 := by dsimp [L]; omega
  exact ⟨dL, La, by omega, by omega⟩

/-- The actual pure mixed equation after current-score separation.  The common
landing remains an actual table entry; no cyclic value is assigned to zero. -/
theorem mixed_actual_pure_equation (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (y0 : 0 < y) (i0 : 0 < i) (yR : y ≤ R) (iR : i ≤ R)
    (lo : m / s + w + H ≤ i + y) (hi : i + y ≤ m / s + w + l') :
    score X (m / s) s 0 y * (table Y n v s 0 w i -
      table Y n v s 0 w ((i : ℤ) + y - (m / s : ℕ))) +
    score X (m / s) s 0 i * (table Y n v s 0 w y -
      table Y n v s 0 w ((y : ℤ) + i - (m / s : ℕ))) = 0 := by
  have sm : s ∣ m := sp.trans LD.p_dvd
  obtain ⟨g, total, ng, yN, iN, gN⟩ :=
    mixed_physical_third s0 σ0 σs σN split phys iR yR quotient (by omega) hi
  have sep := mixed_actual_separate data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier
  have row_y : (∑ j ∈ Ico 1 (w + 1), score X (m / s) s j y *
      (mixedExt (table Y n v s 0) H (p / s) (w - j) i -
       mixedExt (table Y n v s 0) H (p / s) (w - j) ((i : ℤ) + y - (m / s : ℕ) - j))) = 0 := by
    exact sum_eq_zero fun j hj => sep j (mem_Ico.mp hj).1
      (by have := (mem_Ico.mp hj).2; omega) y i
  have row_i : (∑ j ∈ Ico 1 (w + 1), score X (m / s) s j i *
      (mixedExt (table Y n v s 0) H (p / s) (w - j) y -
       mixedExt (table Y n v s 0) H (p / s) (w - j) ((y : ℤ) + i - (m / s : ℕ) - j))) = 0 := by
    exact sum_eq_zero fun j hj => sep j (mem_Ico.mp hj).1
      (by have := (mem_Ico.mp hj).2; omega) i y
  have e := mixed_current_equation data pre (H := H) (P := p / s) (R := R)
    (Nat.div_mul_cancel sm) s0 vs y0 i0 grid total ng yN iN gN lo iR yR agree
  rw [row_y, add_zero, row_i, add_zero] at e
  exact e

/-- A pure mixed equation at an inactive current site gives an individual
leading step whenever its actual square fits. -/
theorem mixed_actual_inactive_pure_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (y0 : 0 < y) (i0 : 0 < i) (yR : y ≤ R) (iR : i ≤ R)
    (lo : m / s + w + H ≤ i + y) (hi : i + y ≤ m / s + w + l')
    (active : score X (m / s) s 0 y ≠ 0) (inactive : score X (m / s) s 0 i = 0) :
    table Y n v s 0 w ((i : ℤ) + y - (m / s : ℕ)) = table Y n v s 0 w i := by
  have e := mixed_actual_pure_equation data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier y0 i0 yR iR lo hi
  rw [inactive, zero_mul, add_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)).symm

/-- A represented near-cycle step at an inactive physical site, when its direct
landing is still in the true fitted interval. -/
theorem mixed_actual_near_inactive_direct (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (active : score X (m / s) s 0 y ≠ 0) (inactive : score X (m / s) s 0 i = 0)
    (iL : max 1 (w + H) ≤ i) (iR : i ≤ R)
    (land : max 1 (w + H) ≤ i + y - m / s) :
    table Y n v s 0 w ((i : ℤ) + y - (m / s : ℕ)) = table Y n v s 0 w i := by
  have y0 : 0 < y := by
    by_contra c
    have e : y = 0 := by omega
    subst y
    exact active (by simp [History.score, (arrayFacts data pre).X_row])
  have ya : y < m / s := by
    by_contra c
    exact active (by simp [History.score, Nat.not_lt.mp c])
  exact mixed_actual_inactive_pure_step data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier y0 (by omega) (by omega) iR
    (by omega) (by omega) active inactive

/-- When a near-cycle leading landing falls below `T`, the manuscript's reflected
test uses the true sites `i+y` and `a-y`; both fit without extending the table. -/
theorem mixed_actual_near_wrapped_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (active : score X (m / s) s 0 y ≠ 0) (iL : max 1 (w + H) ≤ i)
    (wraplo : m / s ≤ i + y) (wraphi : i + y < m / s + max 1 (w + H)) :
    table Y n v s 0 w (((i + y : ℕ) : ℤ)) = table Y n v s 0 w i := by
  have y0 : 0 < y := by
    by_contra c
    have e : y = 0 := by omega
    subst y
    exact active (by simp [History.score, (arrayFacts data pre).X_row])
  have ya : y < m / s := by
    by_contra c
    exact active (by simp [History.score, Nat.not_lt.mp c])
  have mirror : score X (m / s) s 0 (m / s - y) ≠ 0 := by
    have e := score_skew (arrayFacts data pre) (a := m / s) (s := s) (j := 0) y0 (by simpa using ya)
    simp only [Nat.add_zero] at e
    rw [e]
    exact neg_ne_zero.mpr active
  have Lhi : max 1 (w + H) ≤ w + 1 := by omega
  have iend : i + y ≤ R := by omega
  have il : max 1 (w + H) + (m / s - (m / s - y)) ≤ i + y := by
    rw [Nat.sub_sub_self ya.le]
    omega
  have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier wraplo mirror il iend
  have eq : (((i + y : ℕ) : ℤ) + ((m / s - y : ℕ) : ℤ) - (m / s : ℕ)) = i := by
    rw [Nat.cast_add, Nat.cast_sub ya.le]
    ring
  rw [eq] at e
  exact e.symm

/-- The `T ≥ A` pure-grid branch on the actual normalized array.  The stated first
grid index and its `A` representatives must fit the true physical endpoint. -/
theorem mixed_actual_far_grid (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ T : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (far : m / s / (p / s) ≤ T) (first : max 1 (w + H) ≤ T * (p / s))
    (room : T + m / s / (p / s) - 1 ≤ R / (p / s)) :
    ∀ k, T ≤ k → k ≤ R / (p / s) →
      table Y n v s 0 w ((k * (p / s) : ℕ) : ℤ) =
        table Y n v s 0 w ((T * (p / s) : ℕ) : ℤ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  set P := p / s with hP
  set a := m / s with ha
  set M := a / P with hM
  have aM : M * P = a := Nat.div_mul_cancel Pa
  have M0 : 0 < M := Nat.div_pos (by omega) P0
  let A : ℕ → HField := fun d => score X a s 0 (d * P)
  let W : ℕ → HField := fun k => table Y n v s 0 w ((k * P : ℕ) : ℤ)
  have A0 : A 0 = 0 := by
    dsimp [A]
    rw [Nat.zero_mul]
    simp [History.score, (arrayFacts data pre).X_row]
  have Asymm : ∀ d, 0 < d → d < M → A d ≠ 0 → A (M - d) ≠ 0 := by
    intro d d0 dM ad
    have dy : 0 < d * P := Nat.mul_pos d0 P0
    have da : d * P < a := by
      rw [← aM]
      exact Nat.mul_lt_mul_of_pos_right dM P0
    have eq : (M - d) * P = a - d * P := by
      rw [Nat.sub_mul, aM]
    dsimp [A] at *
    rw [eq, show score X a s 0 (a - d * P) = -score X a s 0 (d * P) by
      simpa only [Nat.add_zero] using
        (score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) dy (by simpa using da))]
    exact neg_ne_zero.mpr ad
  obtain ⟨_, _, _, _, _, _, _, _, _, generate⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have gen : AddSubgroup.closure
      {z : ZMod M | ∃ d, d < M ∧ A d ≠ 0 ∧ (d : ZMod M) = z} = ⊤ := by
    convert generate using 1
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨d, hd, hne, hz⟩ <;> refine ⟨d, hd, ?_, hz⟩
    · change score X a s 0 (d * P) ≠ 0 at hne
      rwa [← mixed_actual_lead_score_eq data pre sm]
    · change score X a s 0 (d * P) ≠ 0
      rwa [mixed_actual_lead_score_eq data pre sm]
  have step : ∀ d, 0 < d → d < M → A d ≠ 0 → ∀ x,
      T ≤ x → x + d ≤ R / P → W (x + d) = W x := by
    intro d d0 dM ad x xT xB
    have dy : 0 < d * P := Nat.mul_pos d0 P0
    have da : d * P < a := by
      rw [← aM]
      exact Nat.mul_lt_mul_of_pos_right dM P0
    have mirror : score X a s 0 (a - d * P) ≠ 0 := by
      rw [show score X a s 0 (a - d * P) = -score X a s 0 (d * P) by
        simpa only [Nat.add_zero] using
          (score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) dy (by simpa using da))]
      exact neg_ne_zero.mpr ad
    have iR : (x + d) * P ≤ R := (Nat.le_div_iff_mul_le P0).mp xB
    have ia : a ≤ (x + d) * P := by
      have h := Nat.mul_le_mul_right P (show M ≤ x + d by omega)
      rwa [aM] at h
    have il : max 1 (w + H) + (a - (a - d * P)) ≤ (x + d) * P := by
      have hx := Nat.mul_le_mul_right P xT
      have dd : a - (a - d * P) = d * P := Nat.sub_sub_self da.le
      rw [dd, add_mul]
      omega
    have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
      hprefix endfit quotient Hdef Hsmall grid agree earlier ia mirror il iR
    have pos : (((x + d) * P : ℕ) : ℤ) + ((a - d * P : ℕ) : ℤ) - a = (x * P : ℕ) := by
      rw [Nat.cast_sub da.le]
      push_cast
      ring
    rw [pos] at e
    exact e.symm
  have qP : P ∣ Q / s := Pq
  have q0' : 0 < Q / s := q0
  have dpos : 0 < (a - Q / s) / P := by
    apply Nat.div_pos
    · apply Nat.le_of_dvd (by omega : 0 < a - Q / s)
      exact Nat.dvd_sub Pa qP
    · exact P0
  have dlt : (a - Q / s) / P < M := by
    have dP := Nat.div_mul_cancel (Nat.dvd_sub Pa qP)
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    rw [dP, aM]
    omega
  have danchor : A ((a - Q / s) / P) ≠ 0 := by
    dsimp [A]
    rw [Nat.div_mul_cancel (Nat.dvd_sub Pa qP)]
    exact anchor
  have result := mixed_far_grid_cycle M0 W A A0 Asymm gen room step
    ⟨(a - Q / s) / P, dpos, dlt, danchor⟩
  exact result

/-- A single active-active pure equation cannot be divided by the sum of its
coefficients: its landing can be nonzero even when both anchor values vanish. -/
theorem mixed_one_active_placement_insufficient :
    ∃ A B x y z : ℚ, A ≠ 0 ∧ B ≠ 0 ∧ A + B = 0 ∧ x = 0 ∧ y = 0 ∧
      A * (x - z) + B * (y - z) = 0 ∧ z ≠ 0 := by
  exact ⟨1, -1, 0, 0, 1, by norm_num⟩

/-- The near active-active wrap is paid by a second actual placement, without
dividing the potentially vanishing sum of the two leading coefficients. -/
theorem mixed_actual_near_active_wrap (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ d e : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (dM : d < m / s / (p / s))
    (dT : max 1 (w + H) ⌈/⌉ (p / s) ≤ d)
    (active_d : score X (m / s) s 0 (d * (p / s)) ≠ 0)
    (active_e : score X (m / s) s 0 (e * (p / s)) ≠ 0)
    (carry : m / s / (p / s) ≤ d + e)
    (below : d + e - m / s / (p / s) < max 1 (w + H) ⌈/⌉ (p / s)) :
    table Y n v s 0 w ((((d + e) * (p / s) : ℕ) : ℤ)) =
      table Y n v s 0 w (m / s : ℕ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  have dL : max 1 (w + H) ≤ d * (p / s) :=
    le_trans fits.1 (Nat.mul_le_mul_right (p / s) dT)
  have aM : m / s / (p / s) * (p / s) = m / s := Nat.div_mul_cancel Pa
  have rawlo : m / s ≤ d * (p / s) + e * (p / s) := by
    have h := Nat.mul_le_mul_right (p / s) carry
    rw [add_mul, aM] at h
    exact h
  have geom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near below
  have rawhi : d * (p / s) + e * (p / s) < m / s + max 1 (w + H) := by
    have h : (d + e - m / s / (p / s)) * (p / s) + m / s =
        d * (p / s) + e * (p / s) := by
      have e := congrArg (fun k : ℕ => k * (p / s)) (Nat.sub_add_cancel carry)
      rw [add_mul, aM, add_mul] at e
      exact e
    omega
  have wrap := mixed_actual_near_wrapped_step data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier active_e dL rawlo rawhi
  have da : d * (p / s) < m / s := by
    have h := Nat.mul_lt_mul_of_pos_right dM P0
    rwa [aM] at h
  have anchor := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (i := m / s) (y := d * (p / s)) le_rfl active_d (by omega) (by omega)
  have ae : ((m / s : ℕ) : ℤ) + ((d * (p / s) : ℕ) : ℤ) - (m / s : ℕ) =
      (d * (p / s) : ℕ) := by ring
  rw [ae] at anchor
  rw [add_mul]
  exact wrap.trans anchor

/-- Skew leading coefficients can cancel even at two distinct active indices whose
sum is strictly below the cycle size.  This is coefficient-level arithmetic, not a
claim that the sample arises from a pair of diagrams. -/
theorem mixed_active_coefficient_sum_can_cancel :
    ∃ A : ℕ → ℚ, A 0 = 0 ∧ A 1 ≠ 0 ∧ A 2 ≠ 0 ∧ A 1 + A 2 = 0 ∧
      (∀ i, 0 < i → i < 5 → A (5 - i) = -A i) := by
  let A : ℕ → ℚ := fun i => if i = 1 ∨ i = 3 then 1 else if i = 2 ∨ i = 4 then -1 else 0
  refine ⟨A, by norm_num [A], by norm_num [A], by norm_num [A], by norm_num [A], ?_⟩
  intro i i0 i5
  interval_cases i <;> norm_num [A]

/-- One active-active pure placement plus a reflected placement at a different
endpoint does not alone identify the original landing when the two coefficients cancel.
This is a local algebraic counterexample, not a counterexample to the full square. -/
theorem mixed_two_local_placements_insufficient :
    ∃ A B x y z reflected : ℚ, A ≠ 0 ∧ B ≠ 0 ∧ A + B = 0 ∧
      x = 0 ∧ y = 0 ∧ A * (x - z) + B * (y - z) = 0 ∧
      A * (reflected - y) = 0 ∧ z ≠ 0 := by
  exact ⟨1, -1, 0, 0, 1, 0, by norm_num⟩

/-- The near-cycle representative in the first `M`-site fitted interval. -/
def mixedNearRep (M T k : ℕ) : ℕ := if k < T then M + k else k

omit [CharZero K] in
/-- Finite age propagation on the true near interval.  The represented age equations
and the fitted tail return are explicit inputs, not assertions about a padded table. -/
theorem mixed_near_grid_of_represented_age {M T B : ℕ} (M3 : 3 ≤ M) (T0 : 0 < T)
    (near : T < M) (room : T + M - 1 ≤ B) (D A : ℕ → K)
    (A0 : A 0 = 0)
    (symm : ∀ i, 0 < i → i < M → A i ≠ 0 → A (M - i) ≠ 0)
    (generate : AddSubgroup.closure
      {z : ZMod M | ∃ i, i < M ∧ A i ≠ 0 ∧ (i : ZMod M) = z} = ⊤)
    (age : ∀ i j, i + j < M →
      (A i + A j) * (D (mixedNearRep M T (i + j)) - D M) =
        A i * (D (mixedNearRep M T j) - D M) +
        A j * (D (mixedNearRep M T i) - D M))
    (tail : ∀ k, T + M ≤ k → k ≤ B →
      ∃ d, 0 < d ∧ d ≤ M ∧ T ≤ k - d ∧ D k = D (k - d)) :
    ∀ k, T ≤ k → k ≤ B → D k = D M := by
  have W0 : D (mixedNearRep M T 0) - D M = 0 := by
    simp [mixedNearRep, T0]
  have h := age_eq_zero (K := K) (A := A) (W := fun i => D (mixedNearRep M T i) - D M)
    M3 A0 W0 symm generate age
  have block : ∀ k, T ≤ k → k < T + M → D k = D M := by
    intro k kl kh
    by_cases small : k < M
    · have e := h k small
      have repr : mixedNearRep M T k = k := by
        simp [mixedNearRep, show ¬k < T by omega]
      rw [repr] at e
      exact sub_eq_zero.mp e
    · have km : k - M < M := by omega
      have e := h (k - M) km
      have repr : mixedNearRep M T (k - M) = k := by
        simp only [mixedNearRep, ite_eq_left (show k - M < T by omega)]
        omega
      rw [repr] at e
      exact sub_eq_zero.mp e
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro kl kB
    by_cases small : k < T + M
    · exact block k kl small
    · obtain ⟨d, d0, dM, kd, eq⟩ := tail k (by omega) kB
      rw [eq]
      exact ih (k - d) (by omega) kd (by omega)

/-- The reversed residue representative used by the paper's near age equation. -/
def mixedNearMirrorRep (M T i : ℕ) : ℕ :=
  if i = 0 then M else mixedNearRep M T (M - i)

omit [CharZero K] in
/-- The near age lemma in the paper's reversed chart, propagated over the actual
fitted interval by explicit tail returns. -/
theorem mixed_near_grid_of_mirror_age {M T B : ℕ} (M3 : 3 ≤ M) (T0 : 0 < T)
    (near : T < M) (room : T + M - 1 ≤ B) (D A : ℕ → K)
    (A0 : A 0 = 0)
    (symm : ∀ i, 0 < i → i < M → A i ≠ 0 → A (M - i) ≠ 0)
    (generate : AddSubgroup.closure
      {z : ZMod M | ∃ i, i < M ∧ A i ≠ 0 ∧ (i : ZMod M) = z} = ⊤)
    (age : ∀ i j, i + j < M →
      (A i + A j) * (D (mixedNearMirrorRep M T (i + j)) - D M) =
        A i * (D (mixedNearMirrorRep M T j) - D M) +
        A j * (D (mixedNearMirrorRep M T i) - D M))
    (tail : ∀ k, T + M ≤ k → k ≤ B →
      ∃ d, 0 < d ∧ d ≤ M ∧ T ≤ k - d ∧ D k = D (k - d)) :
    ∀ k, T ≤ k → k ≤ B → D k = D M := by
  have W0 : D (mixedNearMirrorRep M T 0) - D M = 0 := by simp [mixedNearMirrorRep]
  have h := age_eq_zero (K := K) (A := A) (W := fun i => D (mixedNearMirrorRep M T i) - D M)
    M3 A0 W0 symm generate age
  have block : ∀ k, T ≤ k → k < T + M → D k = D M := by
    intro k kl kh
    by_cases less : k < M
    · have idx : M - k < M := by omega
      have e := h (M - k) idx
      have repr : mixedNearMirrorRep M T (M - k) = k := by
        simp only [mixedNearMirrorRep, ite_eq_right (show M - k ≠ 0 by omega),
          Nat.sub_sub_self less.le, mixedNearRep, ite_eq_right (show ¬k < T by omega)]
      rw [repr] at e
      exact sub_eq_zero.mp e
    · by_cases eq : k = M
      · rw [eq]
      · have idx : M - (k - M) < M := by omega
        have e := h (M - (k - M)) idx
        have repr : mixedNearMirrorRep M T (M - (k - M)) = k := by
          simp only [mixedNearMirrorRep, ite_eq_right (show M - (k - M) ≠ 0 by omega),
            Nat.sub_sub_self (show k - M ≤ M by omega), mixedNearRep,
            ite_eq_left (show k - M < T by omega)]
          omega
        rw [repr] at e
        exact sub_eq_zero.mp e
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro kl kB
    by_cases small : k < T + M
    · exact block k kl small
    · obtain ⟨d, d0, dM, kd, eq⟩ := tail k (by omega) kB
      rw [eq]
      exact ih (k - d) (by omega) kd (by omega)

/-- On the actual near grid, the represented age equations are the only remaining
input needed to propagate the period to the true physical end. -/
theorem mixed_actual_near_grid_of_age (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (age : let P := p / s; let M := m / s / P; let T := max 1 (w + H) ⌈/⌉ P
      let D := fun k : ℕ => table Y n v s 0 w ((k * P : ℕ) : ℤ)
      let A := fun k : ℕ => score X (m / s) s 0 (k * P)
      ∀ i j, i + j < M →
        (A i + A j) * (D (mixedNearMirrorRep M T (i + j)) - D M) =
          A i * (D (mixedNearMirrorRep M T j) - D M) +
          A j * (D (mixedNearMirrorRep M T i) - D M)) :
    ∀ k, max 1 (w + H) ⌈/⌉ (p / s) ≤ k → k ≤ R / (p / s) →
      table Y n v s 0 w ((k * (p / s) : ℕ) : ℤ) =
        table Y n v s 0 w (m / s : ℕ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, q0, Pq, Pa, large, qa, lead_grid, anchor, anchor_off⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sm : s ∣ m := sp.trans LD.p_dvd
  set P := p / s with hP
  set a := m / s with ha
  set M := a / P with hM
  set T := max 1 (w + H) ⌈/⌉ P with hT
  have aM : M * P = a := Nat.div_mul_cancel Pa
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le P0).mpr large
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  change max 1 (w + H) ≤ T * P ∧ T + M - 1 ≤ R / P at fits
  have T0 : 0 < T := by
    by_contra c
    have : T = 0 := by omega
    rw [this, Nat.zero_mul] at fits
    omega
  let A : ℕ → HField := fun d => score X a s 0 (d * P)
  let D : ℕ → HField := fun k => table Y n v s 0 w ((k * P : ℕ) : ℤ)
  have A0 : A 0 = 0 := by
    dsimp [A]
    rw [Nat.zero_mul]
    simp [History.score, (arrayFacts data pre).X_row]
  have symm : ∀ d, 0 < d → d < M → A d ≠ 0 → A (M - d) ≠ 0 := by
    intro d d0 dM ad
    have dy : 0 < d * P := Nat.mul_pos d0 P0
    have da : d * P < a := by
      rw [← aM]
      exact Nat.mul_lt_mul_of_pos_right dM P0
    have eq : (M - d) * P = a - d * P := by rw [Nat.sub_mul, aM]
    dsimp [A] at *
    rw [eq, show score X a s 0 (a - d * P) = -score X a s 0 (d * P) by
      simpa only [Nat.add_zero] using
        (score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) dy (by simpa using da))]
    exact neg_ne_zero.mpr ad
  obtain ⟨_, _, _, _, _, _, _, _, _, generate⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have gen : AddSubgroup.closure
      {z : ZMod M | ∃ d, d < M ∧ A d ≠ 0 ∧ (d : ZMod M) = z} = ⊤ := by
    convert generate using 1
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨d, hd, hne, hz⟩ <;> refine ⟨d, hd, ?_, hz⟩
    · change score X a s 0 (d * P) ≠ 0 at hne
      rwa [← mixed_actual_lead_score_eq data pre sm]
    · change score X a s 0 (d * P) ≠ 0
      rwa [mixed_actual_lead_score_eq data pre sm]
  have qP : P ∣ Q / s := Pq
  have dP : (Q / s / P) * P = Q / s := Nat.div_mul_cancel qP
  have d0 : 0 < Q / s / P := Nat.div_pos (Nat.le_of_dvd q0 qP) P0
  have dM : Q / s / P < M := by
    have h : (Q / s / P) * P < M * P := by rw [dP, aM]; exact qa
    exact Nat.lt_of_mul_lt_mul_right h
  have tail : ∀ k, T + M ≤ k → k ≤ R / P →
      ∃ d, 0 < d ∧ d ≤ M ∧ T ≤ k - d ∧ D k = D (k - d) := by
    intro k kl kR
    refine ⟨Q / s / P, d0, by omega, by omega, ?_⟩
    have iR : k * P ≤ R := (Nat.le_div_iff_mul_le P0).mp kR
    have ia : a ≤ k * P := by
      have h := Nat.mul_le_mul_right P (show M ≤ k by omega)
      rwa [aM] at h
    have il : max 1 (w + H) + (a - (a - Q / s)) ≤ k * P := by
      have kt := Nat.mul_le_mul_right P (show T + M ≤ k by omega)
      rw [add_mul, aM] at kt
      have e : a - (a - Q / s) = Q / s := Nat.sub_sub_self qa.le
      rw [e]
      omega
    have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
      hprefix endfit quotient Hdef Hsmall grid agree earlier ia anchor il iR
    have eq : ((k * P : ℕ) : ℤ) + ((a - Q / s : ℕ) : ℤ) - a =
        (((k - Q / s / P) * P : ℕ) : ℤ) := by
      rw [Nat.cast_sub qa.le, Nat.sub_mul, dP]
      have hk : Q / s ≤ k * P := by omega
      rw [Nat.cast_sub hk]
      push_cast
      ring
    rw [eq] at e
    exact e.symm
  have result := mixed_near_grid_of_mirror_age M3 T0 near fits.2 D A A0 symm gen age tail
  intro k kl kR
  have e := result k kl kR
  dsimp [D] at e
  simp only [← Nat.cast_mul, aM] at e
  exact e

/-- The paper's `T ≥ A` pure-grid period with its exact ceiling index and no
additional endpoint assumptions. -/
theorem mixed_actual_far_grid_canonical (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (far : m / s / (p / s) ≤ max 1 (w + H) ⌈/⌉ (p / s)) :
    ∀ k, max 1 (w + H) ⌈/⌉ (p / s) ≤ k → k ≤ R / (p / s) →
      table Y n v s 0 w ((k * (p / s) : ℕ) : ℤ) =
        table Y n v s 0 w (((max 1 (w + H) ⌈/⌉ (p / s)) * (p / s) : ℕ) : ℤ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  exact mixed_actual_far_grid data LD pQ low mN pre s0 sp vs σ0 σs σN split phys hprefix
    endfit quotient Hdef Hsmall grid agree earlier far fits.1 fits.2

/-- An active leading site inside the current fitted interval is directly compared
with the true site `a`. -/
theorem mixed_actual_near_direct_anchor (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ y : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (yL : max 1 (w + H) ≤ y) (active : score X (m / s) s 0 y ≠ 0) :
    table Y n v s 0 w (y : ℤ) = table Y n v s 0 w (m / s : ℕ) := by
  have ya : y < m / s := by
    by_contra c
    exact active (by simp [History.score, Nat.not_lt.mp c])
  have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (i := m / s) (y := y) le_rfl active (by omega) (by omega)
  have eq : ((m / s : ℕ) : ℤ) + y - (m / s : ℕ) = y := by ring
  rwa [eq] at e

/-- The paper's reflected anchor test for the near case: if the active index is
below `T`, the actual positions `a+dP` and `a-dP` test the true site `a`. -/
theorem mixed_actual_near_reflected_anchor (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ d : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (dT : d < max 1 (w + H) ⌈/⌉ (p / s))
    (active : score X (m / s) s 0 (m / s - d * (p / s)) ≠ 0) :
    table Y n v s 0 w (((m / s + d * (p / s) : ℕ) : ℤ)) =
      table Y n v s 0 w (m / s : ℕ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have geom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near dT
  have il : max 1 (w + H) + (m / s - (m / s - d * (p / s))) ≤
      m / s + d * (p / s) := by
    rw [Nat.sub_sub_self geom.2.2.1.le]
    omega
  have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (i := m / s + d * (p / s)) (y := m / s - d * (p / s))
    (by omega) active il geom.2.2.2
  have eq : (((m / s + d * (p / s) : ℕ) : ℤ) + ((m / s - d * (p / s) : ℕ) : ℤ)
      - (m / s : ℕ)) = (m / s : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub geom.2.2.1.le]
    ring
  rw [eq] at e
  exact e.symm

/-- Every active near-cycle residue is anchored at `a`, using the actual direct
site at or above `T` and the reflected actual site below `T`. -/
theorem mixed_actual_near_active_rep (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ d : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (d0 : 0 < d) (dM : d < m / s / (p / s))
    (active : score X (m / s) s 0 (d * (p / s)) ≠ 0) :
    table Y n v s 0 w
      (((if d < max 1 (w + H) ⌈/⌉ (p / s) then m / s + d * (p / s)
         else d * (p / s) : ℕ) : ℤ)) = table Y n v s 0 w (m / s : ℕ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have da : d * (p / s) < m / s := by
    have h := Nat.mul_lt_mul_of_pos_right dM P0
    rwa [Nat.div_mul_cancel Pa] at h
  by_cases dT : d < max 1 (w + H) ⌈/⌉ (p / s)
  · rw [ite_eq_left dT]
    have mirror : score X (m / s) s 0 (m / s - d * (p / s)) ≠ 0 := by
      have h := score_skew (arrayFacts data pre) (a := m / s) (s := s) (j := 0)
        (Nat.mul_pos d0 P0) (by simpa using da)
      simp only [Nat.add_zero] at h
      rw [h]
      exact neg_ne_zero.mpr active
    exact mixed_actual_near_reflected_anchor data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near dT mirror
  · rw [ite_eq_right dT]
    have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
    have e := Nat.mul_le_mul_right (p / s) (show max 1 (w + H) ⌈/⌉ (p / s) ≤ d by omega)
    have yL : max 1 (w + H) ≤ d * (p / s) := le_trans fits.1 e
    exact mixed_actual_near_direct_anchor data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier yL active

/-- When the carried residue itself is at or above `T`, the actual pure equation
already is the represented two-coefficient equation.  It is kept intact even when
the coefficient sum vanishes. -/
theorem mixed_actual_near_carried_equation (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ d e : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (dM : d < m / s / (p / s)) (eM : e < m / s / (p / s))
    (carry : m / s / (p / s) + (max 1 (w + H) ⌈/⌉ (p / s)) ≤ d + e) :
    score X (m / s) s 0 (e * (p / s)) *
      (table Y n v s 0 w (((d * (p / s) : ℕ) : ℤ)) -
       table Y n v s 0 w ((((d + e - m / s / (p / s)) * (p / s) : ℕ) : ℤ))) +
    score X (m / s) s 0 (d * (p / s)) *
      (table Y n v s 0 w (((e * (p / s) : ℕ) : ℤ)) -
       table Y n v s 0 w ((((d + e - m / s / (p / s)) * (p / s) : ℕ) : ℤ))) = 0 := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  have aM : m / s / (p / s) * (p / s) = m / s := Nat.div_mul_cancel Pa
  have d0 : 0 < d := by omega
  have e0 : 0 < e := by omega
  have da : d * (p / s) < m / s := by
    have h := Nat.mul_lt_mul_of_pos_right dM P0
    rwa [aM] at h
  have ea : e * (p / s) < m / s := by
    have h := Nat.mul_lt_mul_of_pos_right eM P0
    rwa [aM] at h
  have lower : m / s + w + H ≤ d * (p / s) + e * (p / s) := by
    have h := Nat.mul_le_mul_right (p / s) carry
    rw [add_mul, aM, add_mul] at h
    omega
  have upper : d * (p / s) + e * (p / s) ≤ m / s + w + l' := by omega
  have eq : (((d * (p / s) : ℕ) : ℤ) + ((e * (p / s) : ℕ) : ℤ) - (m / s : ℕ)) =
      (((d + e - m / s / (p / s)) * (p / s) : ℕ) : ℤ) := by
    have dm : m / s / (p / s) ≤ d + e := by omega
    have mul := Nat.mul_le_mul_right (p / s) dm
    rw [aM] at mul
    rw [Nat.sub_mul, aM, Nat.cast_sub mul]
    push_cast
    ring
  have eq' : (((e * (p / s) : ℕ) : ℤ) + ((d * (p / s) : ℕ) : ℤ) - (m / s : ℕ)) =
      (((d + e - m / s / (p / s)) * (p / s) : ℕ) : ℤ) := by rw [← eq]; ring
  have pure := mixed_actual_pure_equation data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (y := e * (p / s)) (i := d * (p / s))
    (Nat.mul_pos e0 P0) (Nat.mul_pos d0 P0) (by omega) (by omega) lower upper
  rw [eq, eq'] at pure
  exact pure

/-- The represented age equation when its reversed landing is already at or above
`T`.  This uses the actual carried mixed equation and never divides a coefficient sum. -/
theorem mixed_actual_near_age_interior (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ i j : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (i0 : 0 < i) (j0 : 0 < j) (ij : i + j < m / s / (p / s))
    (inner : max 1 (w + H) ⌈/⌉ (p / s) ≤ m / s / (p / s) - (i + j)) :
    let P := p / s; let M := m / s / P
    let D := fun k : ℕ => table Y n v s 0 w ((k * P : ℕ) : ℤ)
    let A := fun k : ℕ => score X (m / s) s 0 (k * P)
    (A i + A j) * (D (M - (i + j)) - D M) =
      A i * (D (M - j) - D M) + A j * (D (M - i) - D M) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  set P := p / s
  set a := m / s
  set M := a / P
  change i + j < M at ij
  change max 1 (w + H) ⌈/⌉ P ≤ M - (i + j) at inner
  have aM : M * P = a := Nat.div_mul_cancel Pa
  have ip : 0 < i * P := Nat.mul_pos i0 P0
  have jp : 0 < j * P := Nat.mul_pos j0 P0
  have ia : i * P < a := by
    have h := Nat.mul_lt_mul_of_pos_right (show i < M by omega) P0
    rwa [aM] at h
  have ja : j * P < a := by
    have h := Nat.mul_lt_mul_of_pos_right (show j < M by omega) P0
    rwa [aM] at h
  have si := score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) ip (by simpa using ia)
  have sj := score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) jp (by simpa using ja)
  simp only [Nat.add_zero] at si sj
  have di : (M - i) * P = a - i * P := by rw [Nat.sub_mul, aM]
  have dj : (M - j) * P = a - j * P := by rw [Nat.sub_mul, aM]
  have dr : ((M - i) + (M - j) - M) * P = (M - (i + j)) * P := by
    congr 1
    omega
  have dM' : M - i < m / s / (p / s) := by change M - i < M; omega
  have eM' : M - j < m / s / (p / s) := by change M - j < M; omega
  have carry' : m / s / (p / s) + (max 1 (w + H) ⌈/⌉ (p / s)) ≤ (M - i) + (M - j) := by
    change M + (max 1 (w + H) ⌈/⌉ P) ≤ (M - i) + (M - j)
    omega
  have pure := mixed_actual_near_carried_equation data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (d := M - i) (e := M - j) dM' eM' carry'
  change score X a s 0 ((M - j) * P) * (table Y n v s 0 w (((M - i) * P : ℕ) : ℤ) -
      table Y n v s 0 w (((M - i + (M - j) - M) * P : ℕ) : ℤ)) +
    score X a s 0 ((M - i) * P) * (table Y n v s 0 w (((M - j) * P : ℕ) : ℤ) -
      table Y n v s 0 w (((M - i + (M - j) - M) * P : ℕ) : ℤ)) = 0 at pure
  rw [di, dj, dr, si, sj] at pure
  change (score X a s 0 (i * P) + score X a s 0 (j * P)) *
      (table Y n v s 0 w (((M - (i + j)) * P : ℕ) : ℤ) -
        table Y n v s 0 w (((M * P : ℕ) : ℤ))) =
    score X a s 0 (i * P) * (table Y n v s 0 w (((M - j) * P : ℕ) : ℤ) -
      table Y n v s 0 w (((M * P : ℕ) : ℤ))) +
    score X a s 0 (j * P) * (table Y n v s 0 w (((M - i) * P : ℕ) : ℤ) -
      table Y n v s 0 w (((M * P : ℕ) : ℤ)))
  rw [aM, di, dj]
  linear_combination pure

/-- For a represented near landing below `T`, each active coefficient separately
pays the edge to that landing by the paper's direct or reflected physical placement. -/
theorem mixed_actual_near_low_edge (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ i j : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (i0 : 0 < i) (j0 : 0 < j) (ij : i + j < m / s / (p / s))
    (outer : m / s / (p / s) - (i + j) < max 1 (w + H) ⌈/⌉ (p / s))
    (active : score X (m / s) s 0 (i * (p / s)) ≠ 0) :
    let P := p / s; let M := m / s / P; let T := max 1 (w + H) ⌈/⌉ P
    table Y n v s 0 w (((mixedNearMirrorRep M T j * P : ℕ) : ℤ)) =
      table Y n v s 0 w (((mixedNearMirrorRep M T (i + j) * P : ℕ) : ℤ)) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  set P := p / s
  set a := m / s
  set M := a / P
  set T := max 1 (w + H) ⌈/⌉ P
  change T < M at near
  change i + j < M at ij
  change M - (i + j) < T at outer
  let r := M - (i + j)
  let d := M - j
  have r0 : 0 < r := by dsimp [r]; omega
  have d0 : 0 < d := by dsimp [d]; omega
  have dr : r + i = d := by dsimp [r, d]; omega
  have aM : M * P = a := Nat.div_mul_cancel Pa
  have ip : 0 < i * P := Nat.mul_pos i0 P0
  have ia : i * P < a := by
    have h := Nat.mul_lt_mul_of_pos_right (show i < M by omega) P0
    rwa [aM] at h
  have rgeom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near outer
  have fit := mixed_first_grid_fit P0 Pa Hsmall hprefix
  change max 1 (w + H) ≤ T * P ∧ T + M - 1 ≤ R / P at fit
  by_cases dT : T ≤ d
  · have dL : max 1 (w + H) ≤ d * P :=
      le_trans fit.1 (Nat.mul_le_mul_right P dT)
    have il : max 1 (w + H) + (a - i * P) ≤ a + r * P := by
      have h := congrArg (fun k : ℕ => k * P) dr
      rw [add_mul] at h
      omega
    have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
      (i := a + r * P) (y := i * P) (by omega) active il rgeom.2.2.2
    have eq : (((a + r * P : ℕ) : ℤ) + ((i * P : ℕ) : ℤ) - a) = ((d * P : ℕ) : ℤ) := by
      have h := congrArg (fun k : ℕ => k * P) dr
      rw [add_mul] at h
      push_cast
      omega
    rw [eq] at e
    change table Y n v s 0 w (((mixedNearMirrorRep M T j * P : ℕ) : ℤ)) =
      table Y n v s 0 w (((mixedNearMirrorRep M T (i + j) * P : ℕ) : ℤ))
    have djT : ¬M - j < T := by change ¬d < T; omega
    simp only [mixedNearMirrorRep, ite_eq_right (by omega : j ≠ 0),
      ite_eq_right (by omega : i + j ≠ 0), mixedNearRep, ite_eq_right djT, ite_eq_left outer]
    change table Y n v s 0 w (((d * P : ℕ) : ℤ)) =
      table Y n v s 0 w ((((M + r) * P : ℕ) : ℤ))
    rw [add_mul, aM]
    exact e
  · have dlt : d < T := by omega
    have dgeom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near dlt
    have mirror : score X a s 0 (a - i * P) ≠ 0 := by
      have e := score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) ip (by simpa using ia)
      simp only [Nat.add_zero] at e
      rw [e]
      exact neg_ne_zero.mpr active
    have il : max 1 (w + H) + (a - (a - i * P)) ≤ a + d * P := by
      rw [Nat.sub_sub_self ia.le]
      have h := congrArg (fun k : ℕ => k * P) dr
      rw [add_mul] at h
      omega
    have e := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
      (i := a + d * P) (y := a - i * P) (by omega) mirror il dgeom.2.2.2
    have eq : (((a + d * P : ℕ) : ℤ) + ((a - i * P : ℕ) : ℤ) - a) =
        (((a + r * P : ℕ) : ℤ)) := by
      have h := congrArg (fun k : ℕ => k * P) dr
      rw [add_mul] at h
      rw [Nat.cast_add, Nat.cast_sub ia.le, Nat.cast_add]
      push_cast
      omega
    rw [eq] at e
    change table Y n v s 0 w (((mixedNearMirrorRep M T j * P : ℕ) : ℤ)) =
      table Y n v s 0 w (((mixedNearMirrorRep M T (i + j) * P : ℕ) : ℤ))
    have djT : M - j < T := by change d < T; exact dlt
    simp only [mixedNearMirrorRep, ite_eq_right (by omega : j ≠ 0),
      ite_eq_right (by omega : i + j ≠ 0), mixedNearRep, ite_eq_left djT, ite_eq_left outer]
    change table Y n v s 0 w ((((M + d) * P : ℕ) : ℤ)) =
      table Y n v s 0 w ((((M + r) * P : ℕ) : ℤ))
    rw [add_mul, add_mul, aM]
    exact e.symm

/-- A leading score pays its own reversed near representative by the direct or
reflected actual anchor test. -/
theorem mixed_actual_near_mirror_anchor (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ i : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (iM : i < m / s / (p / s)) :
    let P := p / s; let M := m / s / P; let T := max 1 (w + H) ⌈/⌉ P
    score X (m / s) s 0 (i * P) *
      (table Y n v s 0 w ((mixedNearMirrorRep M T i * P : ℕ) : ℤ) -
       table Y n v s 0 w ((M * P : ℕ) : ℤ)) = 0 := by
  by_cases z : score X (m / s) s 0 (i * (p / s)) = 0
  · simp only [z, zero_mul]
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  set P := p / s
  set a := m / s
  set M := a / P
  set T := max 1 (w + H) ⌈/⌉ P
  change i < M at iM
  have i0 : 0 < i := by
    by_contra h
    have : i = 0 := by omega
    subst i
    exact z (by simp [History.score, (arrayFacts data pre).X_row])
  have aM : M * P = a := Nat.div_mul_cancel Pa
  have ip : 0 < i * P := Nat.mul_pos i0 P0
  have ia : i * P < a := by
    have h := Nat.mul_lt_mul_of_pos_right iM P0
    rwa [aM] at h
  have mirror : score X a s 0 ((M - i) * P) ≠ 0 := by
    have eq : (M - i) * P = a - i * P := by rw [Nat.sub_mul, aM]
    rw [eq]
    have h := score_skew (arrayFacts data pre) (a := a) (s := s) (j := 0) ip (by simpa using ia)
    simp only [Nat.add_zero] at h
    rw [h]
    exact neg_ne_zero.mpr z
  have dn0 : 0 < M - i := by omega
  have dnM : M - i < m / s / (p / s) := by change M - i < M; omega
  have rep := mixed_actual_near_active_rep data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near
    (d := M - i) dn0 dnM mirror
  change table Y n v s 0 w (((if M - i < T then a + (M - i) * P else (M - i) * P : ℕ) : ℤ)) =
    table Y n v s 0 w (a : ℕ) at rep
  change score X a s 0 (i * P) *
    (table Y n v s 0 w ((mixedNearMirrorRep M T i * P : ℕ) : ℤ) -
      table Y n v s 0 w ((M * P : ℕ) : ℤ)) = 0
  rw [aM]
  simp only [mixedNearMirrorRep, ite_eq_right (by omega : i ≠ 0), mixedNearRep]
  by_cases h : M - i < T
  · simp only [ite_eq_left h, add_mul, aM]
    rw [ite_eq_left h] at rep
    rw [rep, sub_self, mul_zero]
  · simp only [ite_eq_right h]
    rw [ite_eq_right h] at rep
    rw [rep, sub_self, mul_zero]

/-- All represented near age equations follow from the actual mixed equations.
The interior uses the intact two-coefficient equation; a landing below `T` is
paid one active coefficient at a time by actual direct/reflected placements. -/
theorem mixed_actual_near_mirror_age (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s)) :
    let P := p / s; let M := m / s / P; let T := max 1 (w + H) ⌈/⌉ P
    let D := fun k : ℕ => table Y n v s 0 w ((k * P : ℕ) : ℤ)
    let A := fun k : ℕ => score X (m / s) s 0 (k * P)
    ∀ i j, i + j < M →
      (A i + A j) * (D (mixedNearMirrorRep M T (i + j)) - D M) =
        A i * (D (mixedNearMirrorRep M T j) - D M) +
        A j * (D (mixedNearMirrorRep M T i) - D M) := by
  dsimp only
  intro i j ij
  have A0 : score X (m / s) s 0 0 = 0 := by
    simp [History.score, (arrayFacts data pre).X_row]
  by_cases i0 : i = 0
  · subst i
    have h := mixed_actual_near_mirror_anchor data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near (i := j) (by omega)
    simpa only [Nat.zero_add, Nat.zero_mul, A0, zero_add, zero_mul, mixedNearMirrorRep,
      ite_true, sub_self, mul_zero, add_zero] using h
  by_cases j0 : j = 0
  · subst j
    have h := mixed_actual_near_mirror_anchor data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near (i := i) (by omega)
    simpa only [Nat.add_zero, Nat.zero_mul, A0, add_zero, zero_mul, mixedNearMirrorRep,
      ite_true, sub_self, mul_zero] using h
  have ip : 0 < i := Nat.pos_of_ne_zero i0
  have jp : 0 < j := Nat.pos_of_ne_zero j0
  by_cases inner : max 1 (w + H) ⌈/⌉ (p / s) ≤ m / s / (p / s) - (i + j)
  · have eq := mixed_actual_near_age_interior data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys hprefix endfit quotient Hdef Hsmall grid agree earlier ip jp ij inner
    have ij0 : i + j ≠ 0 := by omega
    have leftfit : max 1 (w + H) ⌈/⌉ (p / s) ≤ m / s / (p / s) - i := by omega
    have rightfit : max 1 (w + H) ⌈/⌉ (p / s) ≤ m / s / (p / s) - j := by omega
    simpa only [mixedNearMirrorRep, ite_eq_right i0, ite_eq_right j0, ite_eq_right ij0,
      mixedNearRep, ite_eq_right (show ¬m / s / (p / s) - i < max 1 (w + H) ⌈/⌉ (p / s) by omega),
      ite_eq_right (show ¬m / s / (p / s) - j < max 1 (w + H) ⌈/⌉ (p / s) by omega),
      ite_eq_right (show ¬m / s / (p / s) - (i + j) < max 1 (w + H) ⌈/⌉ (p / s) by omega)] using eq
  · have outer : m / s / (p / s) - (i + j) < max 1 (w + H) ⌈/⌉ (p / s) := by omega
    have ei : score X (m / s) s 0 (i * (p / s)) *
        (table Y n v s 0 w ((mixedNearMirrorRep (m / s / (p / s))
            (max 1 (w + H) ⌈/⌉ (p / s)) j * (p / s) : ℕ) : ℤ) -
         table Y n v s 0 w ((mixedNearMirrorRep (m / s / (p / s))
            (max 1 (w + H) ⌈/⌉ (p / s)) (i + j) * (p / s) : ℕ) : ℤ)) = 0 := by
      by_cases active : score X (m / s) s 0 (i * (p / s)) = 0
      · rw [active, zero_mul]
      · have edge := mixed_actual_near_low_edge data LD pQ low mN pre s0 sp vs σ0 σs σN
          split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near ip jp ij outer active
        rw [edge, sub_self, mul_zero]
    have ej : score X (m / s) s 0 (j * (p / s)) *
        (table Y n v s 0 w ((mixedNearMirrorRep (m / s / (p / s))
            (max 1 (w + H) ⌈/⌉ (p / s)) i * (p / s) : ℕ) : ℤ) -
         table Y n v s 0 w ((mixedNearMirrorRep (m / s / (p / s))
            (max 1 (w + H) ⌈/⌉ (p / s)) (i + j) * (p / s) : ℕ) : ℤ)) = 0 := by
      by_cases active : score X (m / s) s 0 (j * (p / s)) = 0
      · rw [active, zero_mul]
      · have edge := mixed_actual_near_low_edge data LD pQ low mN pre s0 sp vs σ0 σs σN
          split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near jp ip (by omega)
          (by omega) active
        rw [Nat.add_comm j i] at edge
        rw [edge, sub_self, mul_zero]
    linear_combination -ei - ej

/-- The complete near pure-grid branch on the actual array, through the physical
right endpoint; no represented-age premise remains. -/
theorem mixed_actual_near_grid (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s)) :
    ∀ k, max 1 (w + H) ⌈/⌉ (p / s) ≤ k → k ≤ R / (p / s) →
      table Y n v s 0 w ((k * (p / s) : ℕ) : ℤ) =
        table Y n v s 0 w (m / s : ℕ) := by
  exact mixed_actual_near_grid_of_age data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier near
    (mixed_actual_near_mirror_age data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
      hprefix endfit quotient Hdef Hsmall grid agree earlier near)

/-- The near and far pure-grid branches agree on their true first grid position. -/
theorem mixed_actual_grid_constant (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0) :
    ∀ k, max 1 (w + H) ⌈/⌉ (p / s) ≤ k → k ≤ R / (p / s) →
      table Y n v s 0 w ((k * (p / s) : ℕ) : ℤ) =
        table Y n v s 0 w (((max 1 (w + H) ⌈/⌉ (p / s)) * (p / s) : ℕ) : ℤ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, large, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have M0 : 0 < m / s / (p / s) := Nat.div_pos (by omega) P0
  have fits := mixed_first_grid_fit P0 Pa Hsmall hprefix
  have firstR : max 1 (w + H) ⌈/⌉ (p / s) ≤ R / (p / s) := by omega
  intro k kl kR
  by_cases near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s)
  · have h := mixed_actual_near_grid data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
      hprefix endfit quotient Hdef Hsmall grid agree earlier near
    exact (h k kl kR).trans (h _ le_rfl firstR).symm
  · exact mixed_actual_far_grid_canonical data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
      hprefix endfit quotient Hdef Hsmall grid agree earlier (by omega) k kl kR

/-- A genuinely periodic completion that agrees through the physical endpoint agrees
with the canonical mixed extension at every fitted positive lift. -/
theorem mixed_ext_agree_of_completion {K : Type*} [Field K] {V : ℕ → ℤ → K}
    {H P w R : ℕ} (P0 : 0 < P)
    (room : max 1 (w + H) + P - 1 ≤ R) (U : ℤ → K)
    (Uper : Function.Periodic U (P : ℤ))
    (UV : ∀ n : ℕ, max 1 (w + H) ≤ n → n ≤ R → U n = V w n) :
    ∀ n : ℕ, max 1 (w + H) ≤ n → n ≤ R →
      mixedExt V H P w n = V w n := by
  intro n nl nR
  let L : ℤ := ((max 1 (w + H) : ℕ) : ℤ)
  have P0' : (0 : ℤ) < P := by exact_mod_cast P0
  have r0 := Int.emod_nonneg ((n : ℤ) - L) P0'.ne'
  have r1 := Int.emod_lt_of_pos ((n : ℤ) - L) P0'
  have red : U (L + ((n : ℤ) - L) % P) = U n := by
    have h := Uper.sub_int_mul_eq (x := (n : ℤ)) (((n : ℤ) - L) / P)
    rw [Int.cast_id] at h
    rw [← h]
    congr 1
    have e := Int.emod_add_mul_ediv ((n : ℤ) - L) P
    linear_combination e
  dsimp [L] at r0 r1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = L + ((n : ℤ) - L) % P :=
    ⟨(L + ((n : ℤ) - L) % P).toNat, Int.toNat_of_nonneg (by dsimp [L]; omega)⟩
  have kl : max 1 (w + H) ≤ k := by dsimp [L] at hk; omega
  have kR : k ≤ R := by dsimp [L] at hk; omega
  change V w (L + ((n : ℤ) - L) % P) = V w n
  calc
    V w (L + ((n : ℤ) - L) % P) = U (L + ((n : ℤ) - L) % P) := by
      rw [← hk]
      exact (UV k kl kR).symm
    _ = U n := red
    _ = V w n := UV n nl nR

/-- One full mixed induction step: the current canonical extension agrees on all
positive fitted lifts through the physical endpoint, with no `w<P` restriction. -/
theorem mixed_actual_current_agreement (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0) :
    ∀ i : ℕ, max 1 (w + H) ≤ i → i ≤ R →
      mixedExt (table Y n v s 0) H (p / s) w i = table Y n v s 0 w i := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, large, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  obtain ⟨g, gP, gagree⟩ := mixed_actual_offgrid_period data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
  have grid_const := mixed_actual_grid_constant data LD pQ low mN pre s0 sp vs σ0 σs σN split phys
    hprefix endfit quotient Hdef Hsmall grid agree earlier
  let P := p / s
  let L := max 1 (w + H)
  let T := L ⌈/⌉ P
  let U : ℤ → HField := fun x => if (P : ℤ) ∣ x then table Y n v s 0 w (((T * P : ℕ) : ℤ)) else g x
  have Uper : Function.Periodic U (P : ℤ) := by
    have gP' : Function.Periodic g (P : ℤ) := gP
    intro x
    dsimp [U]
    simp only [dvd_add_left (dvd_refl (P : ℤ)), gP' x]
  have UV : ∀ i : ℕ, L ≤ i → i ≤ R → U i = table Y n v s 0 w i := by
    intro i il iR
    by_cases d : (P : ℤ) ∣ i
    · have dn : P ∣ i := Int.natCast_dvd_natCast.mp d
      have iP : i / P * P = i := Nat.div_mul_cancel dn
      have kL : T ≤ i / P := by
        apply (ceilDiv_le_iff_le_mul (a := P) (b := L) (c := i / P) P0).mpr
        rw [Nat.mul_comm, iP]
        exact il
      have kR : i / P ≤ R / P := Nat.div_le_div_right iR
      have h := grid_const (i / P) kL kR
      change table Y n v s 0 w (((i / P * P : ℕ) : ℤ)) =
        table Y n v s 0 w (((T * P : ℕ) : ℤ)) at h
      rw [iP] at h
      dsimp [U]
      rw [ite_eq_left d]
      exact h.symm
    · have h := gagree i (by exact_mod_cast il) (by exact_mod_cast iR)
      rw [ite_eq_right d] at h
      dsimp [U]
      rw [ite_eq_right d]
      exact h
  have room : L + P - 1 ≤ R := by dsimp [L, P]; omega
  exact mixed_ext_agree_of_completion P0 room U Uper UV

/-- The mixed linked equations for an arbitrary direct-score prefix.  Strong induction
supplies the lower-grade agreements and separated products, with the actual physical
quotient `R` and no `W < p/s` restriction. -/
theorem mixed_lists_of_arbitrary_prefix_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W,
      let H₀ := l' - (N - σ) / s
      let V := table Y n v s 0
      (∀ i : ℕ, max 1 (w + H₀) ≤ i → i ≤ R → mixedExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y *
          (mixedExt V H₀ (p / s) (w - j) x -
           mixedExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  obtain ⟨P0, q0, _, Pa, large, _, _, _, _, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have a0 : 0 < m / s := by omega
  have R0 : 0 < R := by omega
  have phys : R * s ≤ N := by omega
  have σN : σ ≤ N := by
    have hs : s ≤ (m / s) * s := Nat.le_mul_of_pos_left _ a0
    have hp := Nat.mul_le_mul_right s hprefix
    have ha := Nat.mul_le_mul_right s (show m / s ≤ m / s + W by omega)
    have hsR : s ≤ R * s := hs.trans (ha.trans hp)
    omega
  have bounds := mixed_bounds vs es γs total split σ0 σs R0
  rw [nN] at bounds
  let H := l' - (N - σ) / s
  have Hsmall : H ≤ 1 := by dsimp [H]; omega
  have endfit : R ≤ l' + 1 := bounds.1
  have quotient : (N - σ) / s ≤ l' := by exact_mod_cast bounds.2.1
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨_, _, _, _, _, _, lead_grid, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro wW
    have prefix_w : m / s + w ≤ R := by omega
    have grid_w : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
      intro u u' h ne
      apply grid u u' _ ne
      have e := Nat.mul_le_mul_right s (show m / s + w ≤ m / s + W by omega)
      omega
    have agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
        mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k := by
      intro j j0 jw
      exact (ih (w - j) (by omega) (by omega)).1
    have earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
        score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
          mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0 := by
      intro t tw b b0 bt z x
      exact (ih t tw (by omega)).2 b bt z x
    have current := mixed_actual_current_agreement data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys prefix_w endfit quotient rfl Hsmall grid_w agree earlier
    have sep := mixed_actual_separate data LD pQ low mN pre s0 sp vs σ0 σs σN
      split phys prefix_w endfit quotient rfl Hsmall grid_w agree earlier
    refine ⟨current, ?_⟩
    intro j jw y x
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
      by_cases active : score X (m / s) s 0 y = 0
      · rw [active, zero_mul]
      · have Py := lead_grid y active
        have div : ((p / s : ℕ) : ℤ) ∣ (y : ℤ) - (m / s : ℕ) :=
          (Int.natCast_dvd_natCast.mpr Py).sub (Int.natCast_dvd_natCast.mpr Pa)
        obtain ⟨k, hk⟩ := div
        have per := (mixedExt_periodic (table Y n v s 0) H (p / s) w).int_mul k x
        rw [Int.cast_id] at per
        have shift : x + y - (m / s : ℕ) = x + k * ((p / s : ℕ) : ℤ) := by
          linear_combination hk
        rw [shift, per, sub_self, mul_zero]
    · exact sep j j0 jw y x

/-- The arbitrary-prefix mixed `p`-step at two positive lifts that both fit the
true physical quotient. -/
theorem mixed_arbitrary_prefix_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w i : ℕ} (wW : w ≤ W) (il : max 1 (w + (l' - (N - σ) / s)) ≤ i)
    (ih : i + p / s ≤ R) :
    table Y n v s 0 w (i + p / s : ℕ) = table Y n v s 0 w i := by
  have a := (mixed_lists_of_arbitrary_prefix_arrays data LD pQ low mN pre s0 sp vs es γs nN total
    split σ0 σs hprefix grid w wW).1
  have e := mixedExt_periodic (table Y n v s 0) (l' - (N - σ) / s) (p / s) w i
  rw [← Nat.cast_add, a (i + p / s) (il.trans (Nat.le_add_right i _)) ih,
    a i il ((Nat.le_add_right i _).trans ih)] at e
  exact e

/-- Every actual counted score pays its separate shift on two positive fitted lifts
through the true physical quotient, for an arbitrary prefix. -/
theorem mixed_arbitrary_prefix_paid (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w j y i i' : ℕ} (wW : w ≤ W) (jw : j ≤ w)
    (active : score X (m / s) s j y ≠ 0)
    (il : max 1 (w - j + (l' - (N - σ) / s)) ≤ i) (ih : i ≤ R)
    (i'l : max 1 (w - j + (l' - (N - σ) / s)) ≤ i') (i'h : i' ≤ R)
    (shift : (i' : ℤ) = (i : ℤ) + y - (m / s : ℕ) - j) :
    table Y n v s 0 (w - j) i' = table Y n v s 0 (w - j) i := by
  have a := (mixed_lists_of_arbitrary_prefix_arrays data LD pQ low mN pre s0 sp vs es γs nN total
    split σ0 σs hprefix grid (w - j) (by omega)).1
  have b := (mixed_lists_of_arbitrary_prefix_arrays data LD pQ low mN pre s0 sp vs es γs nN total
    split σ0 σs hprefix grid w wW).2 j jw y i
  rw [← shift, a i il ih, a i' i'l i'h] at b
  exact (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left active)).symm

/-- The counted-exponent gcd acts on the first mixed grade at positive fitted lifts
for an arbitrary direct-score prefix. -/
theorem mixed_arbitrary_prefix_gcd (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    {i : ℕ} (il : max 1 (l' - (N - σ) / s) ≤ i)
    (ih : i + (S.gcd id).gcd (p / s) ≤ R) :
    table Y n v s 0 0 (i + (S.gcd id).gcd (p / s) : ℕ) = table Y n v s 0 0 i := by
  let H := l' - (N - σ) / s
  let V := table Y n v s 0
  have per : Function.Periodic (mixedExt V H (p / s) 0)
      ((S.gcd id).gcd (p / s) : ℕ) := by
    apply periodic_gcd (mixedExt_periodic V H (p / s) 0) S
    intro y hy x
    obtain ⟨j, jW, bound, active⟩ := sites y hy
    have z := (mixed_lists_of_arbitrary_prefix_arrays data LD pQ low mN pre s0 sp vs es γs nN total
      split σ0 σs hprefix grid j jW).2 j le_rfl (m / s + j - y) (x + y)
    rw [Nat.sub_self] at z
    have eqx : x + y + ((m / s + j - y : ℕ) : ℤ) - (m / s : ℕ) - j = x := by
      rw [Nat.cast_sub bound]
      push_cast
      ring
    rw [eqx] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  have a := (mixed_lists_of_arbitrary_prefix_arrays data LD pQ low mN pre s0 sp vs es γs nN total
    split σ0 σs hprefix grid 0 (Nat.zero_le W)).1
  have z := per i
  rw [← Nat.cast_add, a (i + (S.gcd id).gcd (p / s)) (by omega) ih,
    a i (by simpa using il) (by omega)] at z
  exact z

/-- A second active placement resolves the near active-active case when both the
first residue and the sum lie below `T`.  Only actual reflected endpoints are used. -/
theorem mixed_actual_near_active_low_sum (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s w v H R l' σ d e : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s)
    (σ0 : 0 < σ) (σs : σ < s) (σN : σ ≤ N)
    (split : n + v = l' * s + σ) (phys : R * s ≤ N)
    (hprefix : m / s + w ≤ R) (endfit : R ≤ l' + 1)
    (quotient : (N - σ) / s ≤ l') (Hdef : H = l' - (N - σ) / s) (Hsmall : H ≤ 1)
    (grid : ∀ u u', u + u' ≤ (m / s + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (agree : ∀ j, 0 < j → j ≤ w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H (p / s) (w - j) k = table Y n v s 0 (w - j) k)
    (earlier : ∀ t < w, ∀ b, 0 < b → b ≤ t → ∀ z x,
      score X (m / s) s b z * (mixedExt (table Y n v s 0) H (p / s) (t - b) x -
        mixedExt (table Y n v s 0) H (p / s) (t - b) (x + z - (m / s : ℕ) - b)) = 0)
    (near : max 1 (w + H) ⌈/⌉ (p / s) < m / s / (p / s))
    (d0 : 0 < d) (e0 : 0 < e)
    (sumT : d + e < max 1 (w + H) ⌈/⌉ (p / s))
    (active_d : score X (m / s) s 0 (d * (p / s)) ≠ 0)
    (active_e : score X (m / s) s 0 (e * (p / s)) ≠ 0) :
    table Y n v s 0 w (((m / s + (d + e) * (p / s) : ℕ) : ℤ)) =
      table Y n v s 0 w (m / s : ℕ) := by
  have through := (Nat.mul_le_mul_right s hprefix).trans phys
  obtain ⟨P0, _, _, Pa, _, _, _, _, _⟩ :=
    mixed_actual_leading_facts data LD pQ low mN pre s0 sp through
  have sumgeom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near sumT
  have dgeom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near (by omega : d < _)
  have egeom := mixed_near_reflected_geometry P0 Pa Hsmall hprefix near (by omega : e < _)
  have md : score X (m / s) s 0 (m / s - d * (p / s)) ≠ 0 := by
    have z := score_skew (arrayFacts data pre) (a := m / s) (s := s) (j := 0)
      (Nat.mul_pos d0 P0) (by simpa using dgeom.2.2.1)
    simp only [Nat.add_zero] at z
    rw [z]
    exact neg_ne_zero.mpr active_d
  have me : score X (m / s) s 0 (m / s - e * (p / s)) ≠ 0 := by
    have z := score_skew (arrayFacts data pre) (a := m / s) (s := s) (j := 0)
      (Nat.mul_pos e0 P0) (by simpa using egeom.2.2.1)
    simp only [Nat.add_zero] at z
    rw [z]
    exact neg_ne_zero.mpr active_e
  have il : max 1 (w + H) + (m / s - (m / s - e * (p / s))) ≤
      m / s + (d + e) * (p / s) := by
    rw [Nat.sub_sub_self egeom.2.2.1.le, add_mul]
    omega
  have z := mixed_actual_far_leading_step data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier
    (i := m / s + (d + e) * (p / s)) (y := m / s - e * (p / s))
    (by omega) me il sumgeom.2.2.2
  have eq : (((m / s + (d + e) * (p / s) : ℕ) : ℤ) +
      ((m / s - e * (p / s) : ℕ) : ℤ) - (m / s : ℕ)) =
      ((m / s + d * (p / s) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub egeom.2.2.1.le, Nat.cast_add]
    push_cast
    ring
  rw [eq] at z
  have anchor := mixed_actual_near_reflected_anchor data LD pQ low mN pre s0 sp vs σ0 σs σN
    split phys hprefix endfit quotient Hdef Hsmall grid agree earlier near (by omega : d < _) md
  exact z.symm.trans anchor

/-- At a joint zero landing, skewness removes the shared zero value but leaves a
genuine comparison of the two actual leading entries. -/
theorem mixed_joint_zero_reduction (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w y i v : ℕ}
    (y0 : 0 < y) (yw : y < a + w) (joint : i + y = a + w) :
    score X a s w y * (table Y n v s 0 0 i - table Y n v s 0 0 0) +
      score X a s w i * (table Y n v s 0 0 y - table Y n v s 0 0 0) =
    score X a s w y * (table Y n v s 0 0 i - table Y n v s 0 0 y) := by
  have skew := mixed_joint_zero data pre (s := s) y0 yw joint
  linear_combination skew * table Y n v s 0 0 y - skew * table Y n v s 0 0 0

/-- At a physically fitting joint zero, cancel the shared zero as a pair.  The actual
mixed equation then couples the current leading shift to a comparison of the two
grade-zero entries; neither term is asserted zero separately. -/
theorem partial_mixed_joint_equation (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i g : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (w0 : 0 < w) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N)
    (ia : a ≤ i) (joint : i + y = a + w)
    (paid : ∀ j, 0 < j → j < w →
      score X a s j y * (table Y n v s 0 (w - j) i
          - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
       + score X a s j i * (table Y n v s 0 (w - j) y
          - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) = 0) :
    score X a s 0 y * (table Y n v s 0 w i - table Y n v s 0 w w) +
      score X a s w y * (table Y n v s 0 0 i - table Y n v s 0 0 y) = 0 := by
  have e := partial_mixed_table_equation data pre am s0 vs y0 i0 grid total ng yN iN gN
  rw [sum_range_succ, sum_eq_single 0
    (fun j hj j0 => paid j (by omega) (mem_range.mp hj))
    (fun h => absurd (mem_range.mpr w0) h)] at e
  have zi : score X a s 0 i = 0 := by
    unfold History.score
    simp only [Nat.add_zero]
    exact ite_eq_right (by omega)
  have iw : (i : ℤ) + y - a = w := by
    have h := congrArg (fun k : ℕ => (k : ℤ)) joint
    push_cast at h
    omega
  have yi0 : (y : ℤ) + i - a - w = 0 := by omega
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, sub_zero, zi, zero_mul, add_zero] at e
  rw [iw, sub_self, yi0] at e
  rw [mixed_joint_zero_reduction data pre (s := s) (v := v) y0 (by omega) joint] at e
  exact e

/-- The joint-zero producer with its strictly earlier summands supplied by the
lower-grade induction, using their actual positive endpoint ranges. -/
theorem partial_mixed_joint_of_induction (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i g H P R : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (w0 : 0 < w) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N)
    (ia : a ≤ i) (joint : i + y = a + w)
    (lo : a + w + H ≤ i + y) (iR : i ≤ R) (yR : y ≤ R)
    (agree : ∀ j, 0 < j → j < w → ∀ k : ℕ, max 1 (w - j + H) ≤ k → k ≤ R →
      mixedExt (table Y n v s 0) H P (w - j) k = table Y n v s 0 (w - j) k)
    (pay_y : ∀ j, 0 < j → j < w → score X a s j y *
      (mixedExt (table Y n v s 0) H P (w - j) i -
       mixedExt (table Y n v s 0) H P (w - j) ((i + y - a - j : ℕ) : ℤ)) = 0)
    (pay_i : ∀ j, 0 < j → j < w → score X a s j i *
      (mixedExt (table Y n v s 0) H P (w - j) y -
       mixedExt (table Y n v s 0) H P (w - j) ((i + y - a - j : ℕ) : ℤ)) = 0) :
    score X a s 0 y * (table Y n v s 0 w i - table Y n v s 0 w w) +
      score X a s w y * (table Y n v s 0 0 i - table Y n v s 0 0 y) = 0 := by
  apply partial_mixed_joint_equation data pre am s0 vs w0 y0 i0 grid total ng yN iN gN ia joint
  intro j j0 jw
  exact mixed_earlier_paid_of_induction jw lo iR yR (agree j j0 jw) (pay_y j j0 jw) (pay_i j j0 jw)

/-- The `T ≥ A` far-site replacement for the unavailable test at `a`: on an
inactive larger site, one actual mixed equation gives the complementary leading shift.
The earlier terms are paid separately on the two actual partners. -/
theorem partial_mixed_far_step (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s a w v y i g : ℕ}
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y) (i0 : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + g = n + v + (a + w) * s) (ng : ¬s ∣ g)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (gN : g ≤ N)
    (ia : a ≤ i) (active : score X a s 0 y ≠ 0)
    (paid : ∀ j, 0 < j → j ≤ w →
      score X a s j y * (table Y n v s 0 (w - j) i
          - table Y n v s 0 (w - j) ((i : ℤ) + y - a - j))
       + score X a s j i * (table Y n v s 0 (w - j) y
          - table Y n v s 0 (w - j) ((y : ℤ) + i - a - j)) = 0) :
    table Y n v s 0 w ((i : ℤ) + y - a) = table Y n v s 0 w i := by
  have e := partial_mixed_table_equation data pre am s0 vs y0 i0 grid total ng yN iN gN
  rw [sum_eq_single 0 (fun j hj j0 => paid j (by omega) (by have := mem_range.mp hj; omega))
    (fun h => absurd (mem_range.mpr (by omega)) h)] at e
  have zi : score X a s 0 i = 0 := by
    unfold History.score
    simp only [Nat.add_zero]
    exact ite_eq_right (by omega)
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, zi, zero_mul, add_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)).symm

/-- The fitted intervals for a partial prefix.  `R` is the physical quotient in the split,
whereas `a+W` is only the last counted score.  No equality between them is needed. -/
theorem partial_regular_bounds {s n' e v l' τ σ R γ : ℤ} {a W : ℕ}
    (split : RegularSplit s n' e v l' τ σ R γ) (hprefix : (a + W : ℕ) ≤ R) :
    -1 ≤ l' - (n' + e - σ) / s ∧
    l' - (n' + e - σ) / s ≤ 1 ∧
    (n' + e - τ) / s ≤ l' + 1 ∧
    ((a + W : ℕ) : ℤ) - 1 ≤
      (n' + e - τ) / s - (l' - (n' + e - σ) / s) + 1 ∧
    ((a + W : ℕ) : ℤ) * s ≤ n' + e := by
  have bounds := regular_bounds split
  have hmul := mul_le_mul_of_nonneg_right hprefix split.s_pos.le
  have total := split.total
  have gamma := split.γ0
  exact ⟨bounds.1, bounds.2.1, bounds.2.2.1, by omega, by omega⟩

/-- The linked regular equations on an arbitrary physical prefix. The equation input is
restricted to the actual fitted triples used by the linked-list induction. -/
theorem regular_lists_of_fitted_equations (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (equation : ∀ w ≤ W, ∀ y, 0 < y → y < m / s + w → ∀ i : ℤ, 0 ≤ i →
      (m / s : ℕ) + w + (l' - ((N : ℤ) - σ) / s) - y ≤ i →
      i ≤ ((N : ℤ) - τ) / s → i ≤ (m / s : ℕ) + w + l' - y →
      ∑ j ∈ range (w + 1), score X (m / s) s j y *
        (table Y n v s τ (w - j) i - table Y n v s τ (w - j) (i + y - (m / s : ℕ) - j)) = 0) :
    ∀ w ≤ W,
      let H₀ := l' - ((N : ℤ) - σ) / s
      let V := table Y n v s τ
      (∀ i, H₀ + w ≤ i → i ≤ ((N : ℤ) - τ) / s → tableExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y
          * (tableExt V H₀ (p / s) (w - j) x
            - tableExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  set A : ℕ → ℕ → HField := fun j y => if j ≤ W then score X a s j y else 0 with hA
  have lead : ∀ y, A 0 y = leadScore h m s y := by
    intro y
    simp only [hA, ite_eq_left (Nat.zero_le W)]
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold History.score
      split_ifs
      · rw [Nat.zero_mul, H.X_row]
      · rfl
    · exact (leadScore_eq_score H sm y0).symm
  have inA : ∀ j y, A j y ≠ 0 → j ≤ W ∧ y < a + j ∧ score X a s j y ≠ 0 := by
    intro j y ne
    simp only [hA] at ne
    split_ifs at ne with c
    · refine ⟨c, ?_, ne⟩
      by_contra big
      exact ne (ite_eq_right big)
    · exact absurd rfl ne
  have pos : ∀ j y, score X a s j y ≠ 0 → 0 < y := by
    intro j y ne
    refine Nat.pos_of_ne_zero fun c => ne ?_
    subst c
    unfold History.score
    split_ifs
    · rw [Nat.zero_mul, H.X_row]
    · rfl
  have bounds := partial_regular_bounds (a := a) (W := W) split hprefix
  have en : (n : ℤ) + ((N : ℤ) - n) = N := by ring
  rw [en] at bounds
  have RN : (a + W) * s ≤ N := by
    have : (((a + W) * s : ℕ) : ℤ) ≤ N := by
      rw [Nat.cast_mul]
      exact bounds.2.2.2.2
    exact_mod_cast this
  have L : LinkedLists a (Q / s) (p / s) (a + W) W (l' - ((N : ℤ) - σ) / s)
      (((N : ℤ) - τ) / s) l' A (table Y n v s τ) := by
    refine
      { P_pos := P0, q_pos := q0, P_dvd := Pq, large := large, total := rfl
        H_lo := bounds.1, H_hi := bounds.2.1, B_le := bounds.2.2.1, length := bounds.2.2.2.1
        sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
        mirror := fun j y _ _ ne => ?_
        anchor := by rw [lead]; exact anchor
        anchor_only := fun j j0 jP => ?_
        repeats := fun y _ yq ne => absurd (by
          rw [lead]
          exact leadScore_eq_zero_below data s0 sQ yq) ne
        generate := fun f fq act => generate (fun y _ yq ne => absurd
          (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
            act y qy (by rwa [lead])
        equation := fun w wW y y0 yw i i0 il iB iu => ?_ }
    · obtain ⟨jW, yj, sc⟩ := inA j y ne
      simp only [hA, ite_eq_left jW]
      rw [score_skew H (pos j y sc) yj]
      exact neg_ne_zero.2 sc
    · simp only [hA]
      split_ifs with jW
      · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0 jP ?_
        have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
        rw [add_mul, as] at this
        omega
      · rfl
    · have e := equation w wW y y0 yw i i0 il iB iu
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) e
      have : j ≤ W := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans wW
      simp only [hA, ite_eq_left this]
  intro w wW
  have concl := linked_lists L w wW
  refine ⟨concl.1, fun j jw y x => ?_⟩
  have e := concl.2 j jw y x
  simp only [hA, ite_eq_left (jw.trans wW)] at e
  exact e

/-- A local score equation on each physical regular triple supplies the linked
equations used by the fitted induction. -/
theorem regular_fitted_equations_of_local (_data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (_pQ : p ∣ Q) (_low : 2 * Q + p ≤ m)
    (_mN : m ≤ N) (_pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (localEq : ∀ w ≤ W, ∀ y i g : ℕ, 0 < y →
      y * s + (i * s + τ) + g = n + v + (m / s + w) * s →
      ¬s ∣ τ → ¬s ∣ g → y * s ≤ N → i * s + τ ≤ N → g ≤ N →
      ∑ j ∈ range (w + 1), score X (m / s) s j y *
        (table Y n v s τ (w - j) i -
          table Y n v s τ (w - j) ((i : ℤ) + y - (m / s : ℕ) - j)) = 0) :
    ∀ w ≤ W, ∀ y, 0 < y → y < m / s + w → ∀ i : ℤ, 0 ≤ i →
      (m / s : ℕ) + w + (l' - ((N : ℤ) - σ) / s) - y ≤ i →
      i ≤ ((N : ℤ) - τ) / s → i ≤ (m / s : ℕ) + w + l' - y →
      ∑ j ∈ range (w + 1), score X (m / s) s j y *
        (table Y n v s τ (w - j) i - table Y n v s τ (w - j) (i + y - (m / s : ℕ) - j)) = 0 := by
  intro w wW y y0 yw i i0 il iB iu
  have sm : s ∣ m := sp.trans LD.p_dvd
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have bounds := partial_regular_bounds (a := a) (W := W) split hprefix
  have en : (n : ℤ) + ((N : ℤ) - n) = N := by ring
  rw [en] at bounds
  have RN : (a + W) * s ≤ N := by
    have : (((a + W) * s : ℕ) : ℤ) ≤ N := by
      rw [Nat.cast_mul]
      exact bounds.2.2.2.2
    exact_mod_cast this
  obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, (Int.toNat_of_nonneg i0).symm⟩
  have sz : (0 : ℤ) < s := by exact_mod_cast s0
  have τ0 := split.τ0
  have σ0 := split.σ0
  have γeq : ∃ g : ℕ, y * s + (i * s + τ) + g = n + v + (a + w) * s ∧
      (g : ℤ) = ((a : ℤ) + w + l' - y - i) * s + σ := by
    have nn : 0 ≤ ((a : ℤ) + w + l' - y - i) * s + σ :=
      add_nonneg (mul_nonneg (by omega) sz.le) σ0.le
    refine ⟨(((a : ℤ) + w + l' - y - i) * s + σ).toNat, ?_, Int.toNat_of_nonneg nn⟩
    have : ((y * s + (i * s + τ)
        + (((a : ℤ) + w + l' - y - i) * s + σ).toNat : ℕ) : ℤ)
        = ((n + v + (a + w) * s : ℕ) : ℤ) := by
      push_cast [Int.toNat_of_nonneg nn]
      linear_combination -split.split
    exact_mod_cast this
  obtain ⟨g, total, gz⟩ := γeq
  have gσ : ¬s ∣ g := by
    intro d
    have d' : (s : ℤ) ∣ (σ : ℤ) := by
      have c : (s : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 d
      rw [gz] at c
      exact (Int.dvd_add_right (dvd_mul_left _ _)).1 c
    have := Int.le_of_dvd σ0 d'
    have := split.σs
    omega
  have nτ : ¬s ∣ τ := fun d => by
    have := Nat.le_of_dvd (by exact_mod_cast τ0) d
    have : τ < s := by exact_mod_cast split.τs
    omega
  have yN : y * s ≤ N :=
    (Nat.mul_le_mul_right s (show y ≤ a + W by omega)).trans RN
  have βN : i * s + τ ≤ N := by
    have := (Int.le_ediv_iff_mul_le sz).1 iB
    have : ((i * s + τ : ℕ) : ℤ) ≤ N := by
      push_cast
      omega
    exact_mod_cast this
  have gN : g ≤ N := by
    have le : (a : ℤ) + w + l' - y - i ≤ ((N : ℤ) - σ) / s := by omega
    have := (Int.le_ediv_iff_mul_le sz).1 le
    have : (g : ℤ) ≤ N := by
      rw [gz]
      omega
    exact_mod_cast this
  exact localEq w wW y i g y0 total nτ gσ yN βN gN

/-- The ordinary polarized-array path supplies the same local fitted equations. -/
theorem regular_fitted_equations_of_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W, ∀ y, 0 < y → y < m / s + w → ∀ i : ℤ, 0 ≤ i →
      (m / s : ℕ) + w + (l' - ((N : ℤ) - σ) / s) - y ≤ i →
      i ≤ ((N : ℤ) - τ) / s → i ≤ (m / s : ℕ) + w + l' - y →
      ∑ j ∈ range (w + 1), score X (m / s) s j y *
        (table Y n v s τ (w - j) i - table Y n v s τ (w - j) (i + y - (m / s : ℕ) - j)) = 0 := by
  apply regular_fitted_equations_of_local data LD pQ low mN pre s0 sp split hprefix
  intro w wW y i g y0 total nτ ng yN iN gN
  have H := arrayFacts data pre
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have vs : v < s := by exact_mod_cast split.vs
  exact table_equation_regular H as s0 vs y0 (fun u u' le => grid u u' (le.trans (by
    have := Nat.mul_le_mul_right s (show m / s + w ≤ m / s + W by omega)
    omega))) total nτ ng yN iN gN

/-- The original polarized-array producer, with the same public interface. -/
theorem regular_lists_of_partial_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W,
      let H₀ := l' - ((N : ℤ) - σ) / s
      let V := table Y n v s τ
      (∀ i, H₀ + w ≤ i → i ≤ ((N : ℤ) - τ) / s → tableExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y
          * (tableExt V H₀ (p / s) (w - j) x
            - tableExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 :=
  regular_lists_of_fitted_equations data LD pQ low mN pre s0 sp split hprefix
    (regular_fitted_equations_of_arrays data LD pQ low mN pre s0 sp split hprefix grid)

omit [CharZero K] in
/-- On the anchor row, a score whose date is a multiple of the old period pays
itself by the already established periodicity of its partner. -/
theorem mixed_anchor_multiple {p q j : ℕ} {c : K} {f : ℤ → K}
    (fq : p ∣ q) (fj : p ∣ j) (per : Function.Periodic f (p : ℤ)) (x : ℤ) :
    c * (f x - f (x - q - j)) = 0 := by
  have d : (p : ℤ) ∣ ((q : ℤ) + j) := by
    exact (Int.natCast_dvd_natCast.mpr fq).add (Int.natCast_dvd_natCast.mpr fj)
  obtain ⟨k, hk⟩ := d
  have e := per.int_mul (-k) x
  simp only [Int.cast_id] at e
  have eq : x - q - j = x + (-k) * (p : ℤ) := by linear_combination -hk
  rw [eq, e, sub_self, mul_zero]

omit [CharZero K] in
/-- The whole mixed anchor sum vanishes without restricting the number of scores to
less than one period.  Nonmultiples vanish by the anchor and multiples by the
period of their earlier partners. -/
theorem mixed_anchor_sum {a q P w : ℕ} {A : ℕ → ℕ → K} {E : ℕ → ℤ → K}
    (qa : q ≤ a) (Pq : P ∣ q)
    (anchor : ∀ j, 0 < j → ¬P ∣ j → A j (a - q) = 0)
    (period : ∀ j, 0 < j → j ≤ w → Function.Periodic (E (w - j)) (P : ℤ)) (x : ℤ) :
    ∑ j ∈ Ico 1 (w + 1), A j (a - q) *
      (E (w - j) x - E (w - j) (x + (a - q : ℕ) - a - j)) = 0 := by
  apply sum_eq_zero
  intro j hj
  have j0 : 0 < j := (mem_Ico.mp hj).1
  have jw : j ≤ w := by have := (mem_Ico.mp hj).2; omega
  by_cases pj : P ∣ j
  · have eq : x + ((a - q : ℕ) : ℤ) - a - j = x - q - j := by
      rw [Nat.cast_sub qa]
      ring
    rw [eq]
    exact mixed_anchor_multiple Pq pj (period j j0 jw) x
  · rw [anchor j j0 pj, zero_mul]

/-- Strict and open band arithmetic with the cutoff layer excluded. -/
theorem band_last_score {s S v : ℕ} (s0 : 0 < s) (div : s ∣ S)
    (S0 : 0 < S) (vs : v < s) :
    (S / s - 1) * s + s = S ∧ (S / s - 1) * s + v < S := by
  have h : 1 ≤ S / s := Nat.div_pos (Nat.le_of_dvd S0 div) s0
  have eq : S / s * s = S := Nat.div_mul_cancel div
  have sub : (S / s - 1) * s + s = S := by
    have z := Nat.sub_add_cancel h
    calc
      (S / s - 1) * s + s = ((S / s - 1) + 1) * s := by ring
      _ = S / s * s := by rw [z]
      _ = S := eq
  exact ⟨sub, by omega⟩

/-- Mixed linked equations with independent physical and counted-score quotients.
The positive lifts returned here end at `m/s+W`; no assertion is made past that endpoint. -/
theorem mixed_lists_of_partial_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (hprefix : m / s + W ≤ R) (WP : W < p / s)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W,
      let H₀ := l' - (N - σ) / s
      let V := table Y n v s 0
      (∀ i : ℕ, max 1 (w + H₀) ≤ i → i ≤ m / s + W → mixedExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y
          * (mixedExt V H₀ (p / s) (w - j) x
            - mixedExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, gdiv⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  set A : ℕ → ℕ → HField := fun j y => if j ≤ W then score X a s j y else 0 with hA
  have lead : ∀ y, A 0 y = leadScore h m s y := by
    intro y
    simp only [hA, ite_eq_left (Nat.zero_le W)]
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold History.score
      split_ifs
      · rw [Nat.zero_mul, H.X_row]
      · rfl
    · exact (leadScore_eq_score H sm y0).symm
  have inA : ∀ j y, A j y ≠ 0 → j ≤ W ∧ y < a + j ∧ score X a s j y ≠ 0 := by
    intro j y ne
    simp only [hA] at ne
    split_ifs at ne with c
    · refine ⟨c, ?_, ne⟩
      by_contra big
      exact ne (ite_eq_right big)
    · exact absurd rfl ne
  have pos : ∀ j y, score X a s j y ≠ 0 → 0 < y := by
    intro j y ne
    refine Nat.pos_of_ne_zero fun c => ne ?_
    subst c
    unfold History.score
    split_ifs
    · rw [Nat.zero_mul, H.X_row]
    · rfl
  have RN : (a + W) * s ≤ N := by
    have hm := Nat.mul_le_mul_right s hprefix
    omega
  have R0 : 0 < R := by omega
  have bounds := mixed_bounds vs es γs total split σ0 σs R0
  rw [nN] at bounds
  have L : MixedLists a (Q / s) (p / s) (a + W) W (l' - (N - σ) / s) l' A (table Y n v s 0) := by
    refine
      { P_pos := P0, q_pos := q0, P_dvd := Pq, P_dvd_a := Pa, large := large, total := rfl
        W_lt := WP, H_le := by omega, l_ge := by omega
        sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
        skew := fun j y y0 yj => ?_
        lead_dvd := fun y ne => (sites y (by rwa [← lead])).2.2
        anchor := by rw [lead]; exact anchor
        anchor_only := fun j j0 jP => ?_
        repeats := fun y _ yq ne => absurd (by
          rw [lead]
          exact leadScore_eq_zero_below data s0 sQ yq) ne
        generate := fun f fq act => generate (fun y _ yq ne => absurd
          (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
            act y qy (by rwa [lead])
        generate_div := by simpa only [lead] using gdiv
        equation := fun w wW i y i1 iR y1 yR lo hi => ?_ }
    · simp only [hA]
      split_ifs
      · exact score_skew H y0 yj
      · rw [neg_zero]
    · simp only [hA]
      split_ifs with jW
      · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0
          (fun d => absurd (Nat.le_of_dvd j0 d) (by omega)) ?_
        have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
        rw [add_mul, as] at this
        omega
      · rfl
    · set g : ℕ := (a + w + l' - y - i) * s + σ with hg
      have gtot : y * s + i * s + g = n + v + (a + w) * s := by
        have : y * s + i * s + (a + w + l' - y - i) * s = (a + w + l') * s := by
          rw [← add_mul, ← add_mul]
          congr 1
          omega
        rw [add_mul (a + w)] at this
        omega
      have gσ : ¬s ∣ g := by
        intro d
        have := Nat.le_of_dvd σ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 d)
        omega
      have yN : y * s ≤ N := (Nat.mul_le_mul_right s yR).trans RN
      have iN : i * s ≤ N := (Nat.mul_le_mul_right s iR).trans RN
      have gN : g ≤ N := by
        have le : a + w + l' - y - i ≤ (N - σ) / s := by
          have := bounds.2.1
          have : (N - σ) / s ≤ l' := by exact_mod_cast this
          omega
        have := (Nat.le_div_iff_mul_le s0).1 le
        have σN : σ ≤ N := by
          have : s ≤ a * s := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
      have e := cutoff_sum_mixed (a := a) (w := w) (v := v) (s := s) (y := y) (i := i) (γ := g)
        H as s0 vs (by omega) (by omega) (fun u u' le => grid u u' (le.trans (by
          have := Nat.mul_le_mul_right s (show a + w ≤ a + W by omega)
          omega))) gtot gσ yN iN gN
      have gz : (g : ℤ) = n + v + (a + w) * s - y * s - i * s := by
        have := congrArg (Nat.cast : ℕ → ℤ) gtot
        push_cast at this
        linear_combination this
      have conv : ∀ (y i : ℕ), (g : ℤ) = n + v + (a + w) * s - y * s - i * s →
          ∀ j ∈ range (w + 1),
          atZ Y (((i * s : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) g
              = table Y n v s 0 (w - j) ((i : ℤ) + y - a - j) ∧
            atZ Y ((i * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - y) * s)
              = table Y n v s 0 (w - j) i := by
        intro y i gz j hj
        have jw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have c : ((w - j : ℕ) : ℤ) = w - j := Nat.cast_sub jw
        unfold table
        rw [c, gz]
        push_cast
        simp only [add_zero]
        constructor
        · congr 1
          · ring
          · ring
        · congr 1
          ring
      have one := conv y i gz
      have two := conv i y (by rw [gz]; ring)
      rw [sum_add_distrib, ← neg_eq_zero, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
      refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_)
        (sum_congr rfl fun j hj => ?_)) e
      · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
        rw [(one j hj).1, (one j hj).2]
        simp only [hA, ite_eq_left jW]
        ring
      · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
        rw [(two j hj).1, (two j hj).2]
        simp only [hA, ite_eq_left jW]
        ring
  intro w wW
  have concl := mixed_lists L w wW
  refine ⟨concl.1, fun j jw y x => ?_⟩
  have e := concl.2 j jw y x
  simp only [hA, ite_eq_left (jw.trans wW)] at e
  exact e

/-- Regular classes of the direct-score prefix, with the actual fitted endpoints. -/
theorem regular_prefix_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w : ℕ} (wW : w ≤ W) {i : ℤ}
    (il : l' - ((N : ℤ) - σ) / s + w ≤ i)
    (ih : i + (p / s : ℕ) ≤ ((N : ℤ) - τ) / s) :
    table Y n v s τ w (i + (p / s : ℕ)) = table Y n v s τ w i := by
  apply fitted_step (agree := (regular_lists_of_partial_arrays data LD pQ low mN pre s0 sp split hprefix grid w wW).1)
    (period := tableExt_periodic _ _ _ _) il ih
  positivity

/-- Every nonzero direct score separately pays its shift on the fitted regular partner list. -/
theorem regular_prefix_paid (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w j y : ℕ} (wW : w ≤ W) (jw : j ≤ w) (active : score X (m / s) s j y ≠ 0)
    {i : ℤ} (il : l' - ((N : ℤ) - σ) / s + (w - j : ℕ) ≤ i)
    (ih : i ≤ ((N : ℤ) - τ) / s)
    (dl : l' - ((N : ℤ) - σ) / s + (w - j : ℕ) ≤ i + y - (m / s : ℕ) - j)
    (dh : i + y - (m / s : ℕ) - j ≤ ((N : ℤ) - τ) / s) :
    table Y n v s τ (w - j) (i + y - (m / s : ℕ) - j) =
      table Y n v s τ (w - j) i := by
  have a := (regular_lists_of_partial_arrays data LD pQ low mN pre s0 sp split hprefix grid (w - j) (by omega)).1
  have b := (regular_lists_of_partial_arrays data LD pQ low mN pre s0 sp split hprefix grid w wW).2 j jw y
  have shift : i + ((y : ℤ) - (m / s : ℕ) - j) = i + y - (m / s : ℕ) - j := by ring
  rw [← shift] at dl dh ⊢
  apply fitted_paid_shift a (d := (y : ℤ) - (m / s : ℕ) - j) (c := score X (m / s) s j y) ?_ active il ih
  · exact dl
  · exact dh
  · intro x
    simpa only [sub_eq_add_neg, add_assoc] using b x

/-- The gcd of all counted regular score exponents acts on the actual first-grade table,
provided both endpoints fit.  The nonzero mirror counts the indicated exponent. -/
theorem regular_prefix_gcd (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    {i : ℤ} (il : l' - ((N : ℤ) - σ) / s ≤ i)
    (ih : i + ((S.gcd id).gcd (p / s) : ℕ) ≤ ((N : ℤ) - τ) / s) :
    table Y n v s τ 0 (i + ((S.gcd id).gcd (p / s) : ℕ)) = table Y n v s τ 0 i := by
  let H := l' - ((N : ℤ) - σ) / s
  let V := table Y n v s τ
  have per : Function.Periodic (tableExt V H (p / s) 0)
      ((S.gcd id).gcd (p / s) : ℕ) := by
    apply periodic_gcd (tableExt_periodic V H (p / s) 0) S
    intro y hy x
    obtain ⟨j, jW, bound, active⟩ := sites y hy
    have z := (regular_lists_of_partial_arrays data LD pQ low mN pre s0 sp split hprefix grid j jW).2
      j le_rfl (m / s + j - y) (x + y)
    rw [Nat.sub_self] at z
    have eqx : x + y + ((m / s + j - y : ℕ) : ℤ) - (m / s : ℕ) - j = x := by
      rw [Nat.cast_sub bound]
      push_cast
      ring
    rw [eqx] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  have agree := (regular_lists_of_partial_arrays data LD pQ low mN pre s0 sp split hprefix grid 0 (Nat.zero_le W)).1
  exact fitted_step agree per (by simpa using il) ih (by positivity)

/-- In a strict band the final fitted total remains strictly below the excluded cost. -/
theorem strict_band_fits {s w v S : ℕ} (vs : v < s) (cut : w * s + s = S) :
    w * s + v < S := by omega

/-- When the modulus divides `H`, a positive grade below the modulus is not simultaneous. -/
theorem positive_grade_not_simultaneous {s H v : ℕ} (sH : s ∣ H)
    (v0 : 0 < v) (vs : v < s) : ¬s ∣ H + v := by
  intro hv
  have sv : s ∣ v := (Nat.dvd_add_right sH).mp hv
  exact (not_le_of_gt vs) (Nat.le_of_dvd v0 sv)

/-- A margin beyond the last counted cost places every small positive grade before the change. -/
theorem pre_change_margin {U r₀ a v : ℕ} (margin : U + a ≤ r₀) (vs : v < a) :
    U + v < r₀ := by omega

/-- A table value at a fitting pair is the actual normalized array coefficient. -/
theorem table_eq_entry (Y : ℕ → ℕ → HField) {n v s τ w i x y : ℕ}
    (first : i * s + τ = x) (total : x + y = n + v + w * s) :
    table Y n v s τ w i = Y x y := by
  unfold table atZ
  have a : ((i : ℤ) * s + τ) = x := by exact_mod_cast first
  have b : (n : ℤ) + v + w * s - ((i : ℤ) * s + τ) = y := by
    rw [a]
    have e : (x : ℤ) + y = (n : ℤ) + v + w * s := by exact_mod_cast total
    omega
  rw [a] at b ⊢
  rw [b]
  simp

/-- A table equality yields an equality of actual array coefficients only when each
specified pair is a genuine natural pair at the relevant total. -/
theorem table_step_actual_pairs (Y : ℕ → ℕ → HField) {n v s τ w i i' x y x' y' : ℕ}
    (first : i * s + τ = x) (total : x + y = n + v + w * s)
    (first' : i' * s + τ = x') (total' : x' + y' = n + v + w * s)
    (step : table Y n v s τ w i' = table Y n v s τ w i) :
    Y x' y' = Y x y := by
  rw [table_eq_entry Y first' total', table_eq_entry Y first total] at step
  exact step

/-- The mixed class retains its positive starting index, excluding a simultaneous pair. -/
theorem mixed_prefix_step (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R) (WP : W < p / s)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w i : ℕ} (wW : w ≤ W) (il : max 1 (w + (l' - (N - σ) / s)) ≤ i)
    (ih : i + p / s ≤ m / s + W) :
    table Y n v s 0 w (i + p / s : ℕ) = table Y n v s 0 w i := by
  have a := (mixed_lists_of_partial_arrays data LD pQ low mN pre s0 sp vs es γs nN total split σ0 σs hprefix WP
    grid w wW).1
  have e := mixedExt_periodic (table Y n v s 0) (l' - (N - σ) / s) (p / s) w i
  rw [← Nat.cast_add, a (i + p / s) (by omega) ih, a i il (by omega)] at e
  exact e

/-- Every active mixed score pays its own shift wherever both positive lifts fit. -/
theorem mixed_prefix_paid (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R) (WP : W < p / s)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    {w j y i i' : ℕ} (wW : w ≤ W) (jw : j ≤ w)
    (active : score X (m / s) s j y ≠ 0)
    (il : max 1 (w - j + (l' - (N - σ) / s)) ≤ i)
    (ih : i ≤ m / s + W)
    (i'l : max 1 (w - j + (l' - (N - σ) / s)) ≤ i')
    (i'h : i' ≤ m / s + W)
    (shift : (i' : ℤ) = (i : ℤ) + y - (m / s : ℕ) - j) :
    table Y n v s 0 (w - j) i' = table Y n v s 0 (w - j) i := by
  have a := (mixed_lists_of_partial_arrays data LD pQ low mN pre s0 sp vs es γs nN total split σ0 σs hprefix WP
    grid (w - j) (by omega)).1
  have b := (mixed_lists_of_partial_arrays data LD pQ low mN pre s0 sp vs es γs nN total split σ0 σs hprefix WP
    grid w wW).2 j jw y i
  rw [← shift, a i il ih, a i' i'l i'h] at b
  exact (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left active)).symm

/-- The counted-exponent gcd on the mixed first-grade list, at its positive fitted lifts. -/
theorem mixed_prefix_gcd (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R) (WP : W < p / s)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    {i : ℕ} (il : max 1 (l' - (N - σ) / s) ≤ i)
    (ih : i + (S.gcd id).gcd (p / s) ≤ m / s + W) :
    table Y n v s 0 0 (i + (S.gcd id).gcd (p / s) : ℕ) = table Y n v s 0 0 i := by
  let H := l' - (N - σ) / s
  let V := table Y n v s 0
  have per : Function.Periodic (mixedExt V H (p / s) 0)
      ((S.gcd id).gcd (p / s) : ℕ) := by
    apply periodic_gcd (mixedExt_periodic V H (p / s) 0) S
    intro y hy x
    obtain ⟨j, jW, bound, active⟩ := sites y hy
    have z := (mixed_lists_of_partial_arrays data LD pQ low mN pre s0 sp vs es γs nN total split σ0 σs hprefix WP
      grid j jW).2 j le_rfl (m / s + j - y) (x + y)
    rw [Nat.sub_self] at z
    have eqx : x + y + ((m / s + j - y : ℕ) : ℤ) - (m / s : ℕ) - j = x := by
      rw [Nat.cast_sub bound]
      push_cast
      ring
    rw [eqx] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  have a := (mixed_lists_of_partial_arrays data LD pQ low mN pre s0 sp vs es γs nN total split σ0 σs hprefix WP
    grid 0 (Nat.zero_le W)).1
  have z := per i
  rw [← Nat.cast_add, a (i + (S.gcd id).gcd (p / s)) (by omega) ih,
    a i (by simpa using il) (by omega)] at z
  exact z

/-- The reverse-clock list read directly from the normalized opposite array, padded only
at a negative exponent. -/
noncomputable def reverseArray (Y : ℕ → ℕ → HField) (n v : ℕ) (i : ℤ) : HField :=
  atZ Y i ((n : ℤ) + v - i)

/-- A unit step of a residue table is the physical step `s` of the actual reverse-clock
array list.  The fittedness remains exactly the one established for the input table step. -/
theorem reverse_array_step_of_table {Y : ℕ → ℕ → HField} {n v s τ : ℕ} {i : ℤ}
    (h : table Y n v s τ 0 (i + 1) = table Y n v s τ 0 i) :
    reverseArray Y n v (i * s + τ + s) = reverseArray Y n v (i * s + τ) := by
  unfold table reverseArray at *
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  have eq : (i + 1) * (s : ℤ) + τ = i * s + τ + s := by ring
  rw [eq] at h
  exact h

/-- The reverse-clock reading in the actual paper's order
`W_i^r = Y'_{N-i,i+r}`, with negative exponents padded by their true zero. -/
noncomputable def reverseClockArray (Y : ℕ → ℕ → HField) (N r : ℕ) (i : ℤ) : HField :=
  atZ Y ((N : ℤ) - i) (i + r)

/-- The padded normalized array remains skew, including at the true negative pads. -/
theorem atZ_skew_of_arrays (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    (x z : ℤ) : atZ Y x z = -atZ Y z x := by
  unfold atZ
  by_cases hx : 0 ≤ x
  · by_cases hz : 0 ≤ z
    · rw [ite_eq_left ⟨hx, hz⟩, ite_eq_left ⟨hz, hx⟩]
      exact (arrayFacts data pre).Y_skew _ _
    · simp [hx, hz]
  · simp [hx]

/-- Reflection of the paper's reverse-clock list, with its actual padded ends. -/
theorem reverse_clock_skew (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    (r : ℕ) (i : ℤ) :
    reverseClockArray Y N r i = -reverseClockArray Y N r ((N : ℤ) - r - i) := by
  unfold reverseClockArray
  have a : (N : ℤ) - (N - r - i) = i + r := by ring
  have b : (N : ℤ) - r - i + r = N - i := by ring
  rw [a, b]
  exact atZ_skew_of_arrays data pre _ _

/-- The other mixed residue follows by reflection only when its reflected step has
actually been proved; this does not extend the step across an omitted pair. -/
theorem reverse_clock_reflect_step (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y)
    {r : ℕ} {i s : ℤ}
    (step : reverseClockArray Y N r ((N : ℤ) - r - i) =
      reverseClockArray Y N r ((N : ℤ) - r - i - s)) :
    reverseClockArray Y N r (i + s) = reverseClockArray Y N r i := by
  rw [reverse_clock_skew data pre r (i + s), reverse_clock_skew data pre r i]
  have eq : (N : ℤ) - r - (i + s) = N - r - i - s := by ring
  rw [eq, ← step]

/-- A fitted residue-table step produces precisely the same physical step in the
reverse-clock reading.  This statement makes no assertion at an omitted pair. -/
theorem reverse_clock_step_of_table (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s τ r : ℕ} {i k : ℤ}
    (location : i + r = k * s + τ)
    (step : table Y N r s τ 0 (k + 1) = table Y N r s τ 0 k) :
    reverseClockArray Y N r (i + s) = reverseClockArray Y N r i := by
  have read : ∀ x, reverseClockArray Y N r x = -reverseArray Y N r (x + r) := by
    intro x
    unfold reverseClockArray reverseArray
    have c : (N : ℤ) + r - (x + r) = N - x := by ring
    rw [c, atZ_skew_of_arrays data pre]
  rw [read, read]
  have e := reverse_array_step_of_table step
  rw [← location] at e
  have eq : i + (s : ℤ) + r = i + r + s := by ring
  rw [eq]
  exact congrArg Neg.neg e

/-- The strict/open-band regular period, once its counted exponents generate the
band step.  The comparison total lies strictly below the uncounted cutoff. -/
theorem strict_open_regular_period (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ C : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (cut : W * s + s = C) (vs : v < s) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    (generates : (S.gcd id).gcd (p / s) = 1)
    {i : ℤ} (il : l' - ((N : ℤ) - σ) / s ≤ i)
    (ih : i + 1 ≤ ((N : ℤ) - τ) / s) :
    W * s + v < C ∧ table Y n v s τ 0 (i + 1) = table Y n v s τ 0 i := by
  refine ⟨strict_band_fits vs cut, ?_⟩
  have h := regular_prefix_gcd data LD pQ low mN pre s0 sp split hprefix grid S sites
    (i := i) il (by simpa [generates] using ih)
  simpa [generates] using h

/-- The regular strict/open-band step on the paper's actual reverse-clock array.
The residue split is regular, so this does not fill in a simultaneous mixed omission. -/
theorem strict_open_reverse_regular (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y) (nN : n = N)
    {s r W τ σ C : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ R : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) r l' τ σ R γ)
    (hprefix : ((m / s + W : ℕ) : ℤ) ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + r → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (cut : W * s + s = C) (rs : r < s) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    (generates : (S.gcd id).gcd (p / s) = 1)
    {i k : ℤ} (location : i + r = k * s + τ)
    (kl : l' - ((N : ℤ) - σ) / s ≤ k)
    (kh : k + 1 ≤ ((N : ℤ) - τ) / s) :
    W * s + r < C ∧ reverseClockArray Y N r (i + s) = reverseClockArray Y N r i := by
  have h := strict_open_regular_period data LD pQ low mN pre s0 sp split hprefix grid cut rs S sites
    generates (i := k) kl kh
  refine ⟨h.1, ?_⟩
  apply reverse_clock_step_of_table data pre location
  simpa only [nN] using h.2

/-- The strict/open-band mixed period on positive fitted lifts through the physical endpoint.
A simultaneous pair is not assigned a separate value. -/
theorem strict_open_mixed_period (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ R C : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = R * s + γ)
    (split : n + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (cut : W * s + s = C) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    (generates : (S.gcd id).gcd (p / s) = 1)
    {i : ℕ} (il : max 1 (l' - (N - σ) / s) ≤ i)
    (ih : i + 1 ≤ R) :
    W * s + v < C ∧ table Y n v s 0 0 (i + 1 : ℕ) = table Y n v s 0 0 i := by
  refine ⟨strict_band_fits vs cut, ?_⟩
  have h := mixed_arbitrary_prefix_gcd data LD pQ low mN pre s0 sp vs es γs
    nN total split σ0 σs hprefix grid S sites (i := i) il (by simpa [generates] using ih)
  simpa [generates] using h

/-- The mixed strict/open-band step on the actual reverse-clock array at positive
fitted lifts, assuming literal direct-array grid support through the counted prefix. -/
theorem strict_open_reverse_mixed (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (mN : m ≤ N) (pre : Prepared h m Q p X Y) (nN : n = N)
    {s r W e l' σ γ R C : ℕ} (s0 : 0 < s) (sp : s ∣ p)
    (rs : r < s) (es : e < s) (γs : γ < s)
    (nE : n + e = N) (total : n + e = R * s + γ)
    (split : n + r = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (hprefix : m / s + W ≤ R)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + r → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (cut : W * s + s = C) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, y ≤ m / s + j ∧
      score X (m / s) s j (m / s + j - y) ≠ 0)
    (generates : (S.gcd id).gcd (p / s) = 1)
    {i : ℤ} {k : ℕ} (location : i + r = (k : ℤ) * s)
    (kl : max 1 (l' - (N - σ) / s) ≤ k) (kh : k + 1 ≤ R) :
    W * s + r < C ∧ reverseClockArray Y N r (i + s) = reverseClockArray Y N r i := by
  have h := strict_open_mixed_period data LD pQ low mN pre s0 sp rs es γs nE total split σ0 σs
    hprefix grid cut S sites generates (i := k) kl kh
  refine ⟨h.1, ?_⟩
  apply reverse_clock_step_of_table data pre (τ := 0) (k := k) (by simpa using location)
  simpa only [nN, Nat.cast_add, Nat.cast_one] using h.2

end SkewExistenceAyb.AfterChange
