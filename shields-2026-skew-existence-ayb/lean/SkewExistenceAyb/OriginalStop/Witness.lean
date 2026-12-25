/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Support
import SkewExistenceAyb.OriginalStop.Independent

/-!
# A nondegenerate instance of the data of `lem:original-stop`

Two skew tables with `n = 24`, `p = L = H = Q = 6`, `q = 2`, `e = a = 1`, `R = 1`: the first column
`a_Q`, the leading list `C` and the list `Z^0` are all nonzero.  The tables satisfy
`eq:polarized` on the box; they are not asserted to come from actual words.  The hypotheses of
`support` at the cost `2` hold for them too.
-/

namespace SkewExistenceAyb.OriginalStop.Witness

open Finset SkewExistenceAyb

/-- The lower table: one entry on the total `18` and an alternating line on the total `25`. -/
def xT (u v : ℕ) : ℤ :=
  (if u = 12 ∧ v = 6 then 1 else if u = 6 ∧ v = 12 then -1 else 0)
    + (if u + v = 25 ∧ u ≠ 0 ∧ v ≠ 0 then (if u % 2 = 1 then 1 else -1) else 0)

/-- The odd character of `ℤ/3`. -/
def chi (k : ℕ) : ℤ := if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

/-- The upper table, on the total `24`. -/
def yT (u v : ℕ) : ℤ := if u + v = 24 ∧ v % 2 = 0 then chi (v / 2) else 0

def xQ (u v : ℕ) : ℚ := xT u v

def yQ (u v : ℕ) : ℚ := yT u v

def cyc (x : ZMod 3) : ℚ := chi x.val

theorem xT_skew (u v : ℕ) : xT u v = -xT v u := by
  unfold xT
  split_ifs <;> omega

theorem chi_neg {a b : ℕ} (h : (a + b) % 3 = 0) : chi a = -chi b := by
  unfold chi
  split_ifs <;> omega

theorem yT_skew (u v : ℕ) : yT u v = -yT v u := by
  unfold yT
  by_cases h : u + v = 24 ∧ v % 2 = 0
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    exact chi_neg (by omega)
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

theorem xT_ne {u v : ℕ} (h : xT u v ≠ 0) :
    (u = 12 ∧ v = 6) ∨ (u = 6 ∧ v = 12) ∨ (u + v = 25 ∧ u ≠ 0 ∧ v ≠ 0) := by
  unfold xT at h
  split_ifs at h <;> omega

theorem xT_zero {u v : ℕ} (h : u + v ≠ 18) (h' : u + v ≠ 25) : xT u v = 0 := by
  by_contra c
  rcases xT_ne c with c | c | c <;> omega

theorem yT_ne {u v : ℕ} (h : yT u v ≠ 0) : u + v = 24 ∧ v % 2 = 0 := by
  unfold yT at h
  split_ifs at h with c
  · exact c
  · exact absurd rfl h

/-- A row of the lower table meets at most the two totals. -/
theorem row (α β : ℕ) (f : ℕ → ℤ) :
    ∑ s ∈ range (β + 1), xT α s * f s
      = (if α ≤ 18 ∧ 18 - α ≤ β then xT α (18 - α) * f (18 - α) else 0)
        + (if α ≤ 25 ∧ 25 - α ≤ β then xT α (25 - α) * f (25 - α) else 0) := by
  have key : ∀ s, xT α s * f s
      = (if s = 18 - α then (if α ≤ 18 then xT α (18 - α) * f (18 - α) else 0) else 0)
        + (if s = 25 - α then (if α ≤ 25 then xT α (25 - α) * f (25 - α) else 0) else 0) := by
    intro s
    by_cases h1 : α + s = 18
    · obtain rfl : s = 18 - α := by omega
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    by_cases h2 : α + s = 25
    · obtain rfl : s = 25 - α := by omega
      have e0 : (if 25 - α = 18 - α then
          (if α ≤ 18 then xT α (18 - α) * f (18 - α) else 0) else 0) = 0 := by
        split_ifs
        · omega
        all_goals rfl
      rw [e0, ite_eq_left rfl, ite_eq_left (by omega), zero_add]
    rw [xT_zero h1 h2, zero_mul]
    have e1 : (if s = 18 - α then (if α ≤ 18 then xT α (18 - α) * f (18 - α) else 0) else 0)
        = 0 := by
      split_ifs with c1 c2
      · omega
      all_goals rfl
    have e2 : (if s = 25 - α then (if α ≤ 25 then xT α (25 - α) * f (25 - α) else 0) else 0)
        = 0 := by
      split_ifs with c1 c2
      · omega
      all_goals rfl
    rw [e1, e2, add_zero]
  rw [sum_congr rfl fun s _ => key s, sum_add_distrib, sum_ite_eq' (range (β + 1)),
    sum_ite_eq' (range (β + 1))]
  simp only [mem_range, ← ite_and, Nat.lt_succ_iff, and_comm]

/-- The two sums of `eq:polarized` at one cyclic placement, in closed form. -/
def term (α β γ : ℕ) : ℤ :=
  ((if α ≤ 18 ∧ 18 - α ≤ β then xT α (18 - α) * yT (β - (18 - α)) γ else 0)
      + (if α ≤ 25 ∧ 25 - α ≤ β then xT α (25 - α) * yT (β - (25 - α)) γ else 0))
    - ((if β ≤ 18 ∧ 18 - β ≤ α then xT β (18 - β) * yT γ (α - (18 - β)) else 0)
      + (if β ≤ 25 ∧ 25 - β ≤ α then xT β (25 - β) * yT γ (α - (25 - β)) else 0))

theorem sum_term (α β γ : ℕ) :
    ∑ s ∈ range (β + 1), xT α s * yT (β - s) γ + ∑ s ∈ range (α + 1), xT s β * yT γ (α - s)
      = term α β γ := by
  have second : ∑ s ∈ range (α + 1), xT s β * yT γ (α - s)
      = -∑ s ∈ range (α + 1), xT β s * yT γ (α - s) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun s _ => by rw [xT_skew, neg_mul]
  rw [second, row α β fun s => yT (β - s) γ, row β α fun s => yT γ (α - s), ← sub_eq_add_neg]
  rfl

theorem term_zero {α β γ : ℕ} (h : α + β + γ ≠ 42) (h' : α + β + γ ≠ 49) : term α β γ = 0 := by
  have y : ∀ u v, u + v ≠ 24 → yT u v = 0 := fun u v h =>
    by_contra fun c => h (yT_ne c).1
  have t : ∀ (c : Prop) [Decidable c] (v : ℤ), (c → v = 0) → (if c then v else 0) = 0 :=
    fun c _ v hv => by
      split_ifs with hc
      · exact hv hc
      · rfl
  unfold term
  rw [t _ _ fun c => by rw [y _ _ (by omega), mul_zero],
    t _ _ fun c => by rw [y _ _ (by omega), mul_zero],
    t _ _ fun c => by rw [y _ _ (by omega), mul_zero],
    t _ _ fun c => by rw [y _ _ (by omega), mul_zero]]
  rfl

theorem check (T : ℕ) (hT : T = 42 ∨ T = 49) : ∀ α < 26, ∀ β < 26, T - α - β < 26 → α + β ≤ T →
    term α β (T - α - β) + term β (T - α - β) α + term (T - α - β) α β = 0 := by
  rcases hT with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem pol_int {α β γ : ℕ} (hα : α ≤ 25) (hβ : β ≤ 25) (hγ : γ ≤ 25) :
    term α β γ + term β γ α + term γ α β = 0 := by
  by_cases h : α + β + γ = 42 ∨ α + β + γ = 49
  · have := check (α + β + γ) h α (by omega) β (by omega) (by omega) (by omega)
    rwa [show α + β + γ - α - β = γ by omega] at this
  push Not at h
  rw [term_zero h.1 h.2, term_zero (by omega) (by omega), term_zero (by omega) (by omega)]
  rfl

private theorem lead (s : ℤ) (s0 : 0 < s) (s1 : s < 24) (qs : (2 : ℤ) ∣ s) :
    tabC yQ 24 0 s = cyc ((s / 2 : ℤ) : ZMod 3) := by
  obtain ⟨t, rfl⟩ := qs
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u := ⟨t.toNat, by omega⟩
  unfold tabC zent
  rw [ite_eq_left (by omega), show ((24 : ℕ) - (2 * (u : ℤ))).toNat = 24 - 2 * u by omega,
    show (2 * (u : ℤ) + ((0 : ℕ) : ℤ)).toNat = 2 * u by omega,
    show (2 * (u : ℤ)) / 2 = u by omega, Int.cast_natCast]
  unfold yQ yT cyc
  rw [ite_eq_left (by omega), ZMod.val_natCast, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  unfold chi
  rw [Nat.mod_mod]

private theorem higher (w : ℕ) (w1 : 1 ≤ w) (s : ℤ) : tabC yQ 24 w s = 0 := by
  unfold tabC zent
  split_ifs with c1
  swap
  · rfl
  unfold yQ
  rw [Int.cast_eq_zero]
  by_contra c2
  have := (yT_ne c2).1
  omega

/-- **The data are satisfiable with nonzero tables.** -/
theorem data : StopData xQ yQ 24 1 1 6 6 1 2 3 1 3 2 cyc := by
  refine
    { X_skew := fun u v => by unfold xQ; rw [xT_skew]; push_cast; rfl
      Y_skew := fun u v => by unfold yQ; rw [yT_skew]; push_cast; rfl
      X_zero := fun u => ?_
      Y_zero := fun u => ?_
      X_low := fun u v h => ?_
      Y_low := fun u v h => ?_
      pol := fun α hα β hβ γ hγ => ?_
      q_pos := by decide
      H_pos := by decide
      H_le := by decide
      H_eq := rfl
      p_m := by decide
      p_Q := by decide
      Q_pos := by decide
      m_big := by decide
      col_low := fun u hu => ?_
      col_Q := fun _ _ => ?_
      col_period := fun y y0 y1 h => ?_
      a_le := le_rfl
      e_lt := by decide
      e_lt_L := by decide
      a_lt := by decide
      R_lt := by decide
      R_old := by decide
      old_on_L := fun u v h lt => ?_
      grid := fun u v h _ => ?_
      leading := fun s _ s1 sne qs _ => ?_
      periodSafe := fun w w1 _ s _ _ _ _ _ _ => by rw [higher w w1, higher w w1]
      periodGrid := fun w w1 _ s _ _ _ _ _ _ => by rw [higher w w1, higher w w1]
      anchor := fun r hr off => ?_
      odd := fun x => ?_
      least := fun s hs => ?_
      j0_lt := by decide
      q_j0 := by decide
      c_j0 := ?_
      j0_zero := fun h => absurd (show cyc 0 = 0 by simp [cyc, chi]) h }
  · unfold xQ
    rw [Int.cast_eq_zero]
    by_contra c
    rcases xT_ne c with c | c | c <;> omega
  · unfold yQ
    rw [Int.cast_eq_zero]
    by_contra c
    have h1 := (yT_ne c).1
    obtain rfl : u = 24 := by omega
    exact c (by decide)
  · unfold xQ
    rw [Int.cast_eq_zero]
    exact xT_zero (by omega) (by omega)
  · unfold yQ
    rw [Int.cast_eq_zero]
    by_contra c
    have := (yT_ne c).1
    omega
  · have key := congrArg (fun z : ℤ => (z : ℚ))
      (pol_int (α := α) (β := β) (γ := γ) (by omega) (by omega) (by omega))
    simp only [← sum_term, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_zero] at key
    unfold xQ yQ
    linear_combination key
  · unfold xQ
    rw [Int.cast_eq_zero]
    by_contra c
    rcases xT_ne c with c | c | c <;> omega
  · unfold xQ
    rw [Ne, Int.cast_eq_zero]
    decide
  · refine absurd ?_ h
    unfold xQ
    rw [Int.cast_eq_zero]
    by_contra c
    rcases xT_ne c with c | c | c <;> omega
  · unfold xQ at h
    rw [Ne, Int.cast_eq_zero] at h
    rcases xT_ne h with c | c | c <;> omega
  · unfold yQ at h
    rw [Ne, Int.cast_eq_zero] at h
    have := yT_ne h
    omega
  · have s0 : 0 < s := by
      obtain ⟨t, rfl⟩ := qs
      push_cast at *
      omega
    exact lead s s0 s1 qs
  · have r01 : r = 0 ∨ r = 1 := by omega
    rcases r01 with rfl | rfl
    swap
    · exact absurd (by decide : 2 ∣ 1 + 1) off
    unfold tabZ zent
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    unfold xQ
    norm_num
    decide
  · have : ∀ x : ZMod 3, (((3 : ℕ) : ZMod 3) - x).val + x.val = 0
        ∨ (((3 : ℕ) : ZMod 3) - x).val + x.val = 3 := by decide
    unfold cyc
    rw [chi_neg (a := (((3 : ℕ) : ZMod 3) - x).val) (b := x.val) (by rcases this x with h | h <;>
      omega), Int.cast_neg]
  · have key : ∀ s : ZMod 3, chi (1 + s).val = chi (1 : ZMod 3).val → s = 0 := by decide
    exact key s (Int.cast_inj.1 (hs 1))
  · unfold cyc
    rw [Ne, Int.cast_eq_zero]
    decide

/-- The first column, the leading list and `Z^0` are nonzero. -/
theorem nonzero : xQ 12 6 ≠ 0 ∧ tabC yQ 24 0 2 ≠ 0 ∧ tabZ xQ 24 1 0 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold xQ
    rw [Ne, Int.cast_eq_zero]
    decide
  · unfold tabC zent yQ
    rw [ite_eq_left (by omega), Ne, Int.cast_eq_zero]
    decide
  · unfold tabZ zent xQ
    rw [ite_eq_left (by omega), Ne, Int.cast_eq_zero]
    decide

/-- The profile of `Z^0`, of least period `2`. -/
def prof (x : ZMod 2) : ℚ := if x = 0 then -1 else 1

/-- **The hypotheses of `support` are satisfiable** with these tables, at `r = 2`. -/
theorem support_hyps : (∀ x : ZMod 2, prof (-((1 : ℕ) : ZMod 2) - x) = -prof x) ∧
    (∀ s : ZMod 2, (∀ x, prof (x + s) = prof x) → s = 0) ∧
    (∀ s : ℤ, 0 < s + (1 : ℕ) → s < (24 : ℕ) →
      (¬((2 : ℕ) : ℤ) ∣ s ∨ ¬((2 : ℕ) : ℤ) ∣ s + (1 : ℕ)) → tabZ xQ 24 1 0 s = prof s) ∧
    (∀ s : ℤ, tabC yQ 24 2 s = 0) := by
  refine ⟨fun x => ?_, fun s hs => ?_, fun s s0 s1 _ => ?_, higher 2 (by omega)⟩
  · have : ∀ x : ZMod 2, (-((1 : ℕ) : ZMod 2) - x = 0) ↔ ¬x = 0 := by decide
    unfold prof
    simp only [this x]
    split_ifs <;> norm_num
  · have h1 := hs 0
    rw [zero_add] at h1
    by_contra c
    rw [prof, prof, ite_eq_right c, ite_eq_left rfl] at h1
    norm_num at h1
  · have even : ((s : ZMod 2) = 0) ↔ (2 : ℤ) ∣ s := ZMod.intCast_zmod_eq_zero_iff_dvd s 2
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = 24 - s := ⟨(24 - s).toNat, by omega⟩
    have entry : tabZ xQ 24 1 0 s = xQ u (25 - u) := by
      unfold tabZ zent
      rw [ite_eq_left (by omega), show (((24 : ℕ) : ℤ) - s).toNat = u by omega,
        show (s + ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)).toNat = 25 - u by omega]
    have value : xT u (25 - u) = if u % 2 = 1 then 1 else -1 := by
      unfold xT
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, ite_eq_left (by omega)]
    rw [entry]
    unfold xQ prof
    rw [value]
    simp only [even]
    by_cases s2 : (2 : ℤ) ∣ s
    · rw [ite_eq_left s2, ite_eq_right (by omega)]
      norm_num
    · rw [ite_eq_right s2, ite_eq_left (by omega)]
      norm_num

/-- `grid_step_lag` applies to these tables at `r = 2`, with lag `2`; no row is left over. -/
theorem grid : ∀ u v, yQ u v ≠ 0 → u + v ≤ 24 + 2 → 2 ∣ u ∧ 2 ∣ v := by
  obtain ⟨odd, least, profile, zero⟩ := support_hyps
  refine data.grid_step_lag (r := 2) (by decide) (by decide) (by decide) prof odd least profile
    (fun s _ _ => by rw [zero, zero]) (lag := 2) dvd_rfl (by decide) (by decide) (by decide)
    (fun u v hu => ?_) (fun x x0 x2 hx => by omega)
  unfold yQ
  rw [Int.cast_eq_zero]
  by_contra c
  obtain ⟨h1, h2⟩ := yT_ne c
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  · obtain rfl : v = 24 := by omega
    exact c (by decide)
  · omega

/-- **The hypotheses of `independent_period` are satisfiable** with these tables: the first column
is supported on `6ℤ` and generates it. -/
theorem independent : ∀ s : ℤ, -((1 : ℕ) : ℤ) ≤ s → s + (6 : ℕ) < (24 : ℕ) →
    s + (6 : ℕ) + (2 : ℕ) ≤ (24 : ℕ) + (1 : ℕ) → s + (2 : ℕ) ≠ 0 →
    ¬(((6 : ℕ) : ℤ) ∣ ((24 : ℕ) : ℤ) - s ∧ ((6 : ℕ) : ℤ) ∣ s + (2 : ℕ)) →
    tabC yQ 24 2 (s + (6 : ℕ)) = tabC yQ 24 2 s := by
  refine independent_period (L := 6) (p := 6) (n := 24) (e := 1) (a := 1) (H := 6) (Q := 6)
    (w := 2) data.X_skew data.Y_skew data.X_zero data.X_low data.Y_low data.pol (by decide)
    (by decide) (by decide) (by decide) (by decide) dvd_rfl le_rfl (by decide) (by decide)
    (by decide) data.old_on_L (fun u hu => ?_) ?_ ?_
  · unfold xQ at hu
    rw [Ne, Int.cast_eq_zero] at hu
    rcases xT_ne hu with c | c | c <;> omega
  · refine eq_top_iff.2 fun z _ => ?_
    have one : (1 : ZMod ((24 - 6) / 6)) ∈ AddSubgroup.closure
        {z : ZMod ((24 - 6) / 6) | ∃ i, i < (24 - 6) / 6 ∧ xQ (24 - 6 - i * 6) (i * 6) ≠ 0 ∧
          (i : ZMod ((24 - 6) / 6)) = z} := by
      refine AddSubgroup.subset_closure ⟨1, by decide, ?_, Nat.cast_one⟩
      unfold xQ
      rw [Ne, Int.cast_eq_zero]
      decide
    have all : ∀ z : ZMod ((24 - 6) / 6), z = z.val • 1 := by decide
    rw [all z]
    exact AddSubgroup.nsmul_mem _ one _
  · unfold xQ
    rw [Ne, Int.cast_eq_zero]
    decide

/-- The data with the grid through the cost `2`. -/
theorem data2 : StopData xQ yQ 24 1 1 6 6 2 2 3 1 3 2 cyc :=
  { data with
    R_lt := by decide
    R_old := by decide
    j0_lt := by decide
    grid := fun u v h _ => by
      unfold yQ at h
      rw [Ne, Int.cast_eq_zero] at h
      have := yT_ne h
      omega
    periodGrid := fun w w1 _ s _ _ _ _ _ _ => by rw [higher w w1, higher w w1]
    anchor := fun r hr off => by
      have r012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases r012 with rfl | rfl | rfl
      · exact data.anchor 0 (by omega) off
      · exact absurd (by decide : 2 ∣ 1 + 1) off
      unfold tabZ zent
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      unfold xQ
      norm_num
      decide }

/-- **`grid_step_lag` with a row left over**: at `r = 3` with lag `2`, the row `K + 1 = 3` is not
reached by the lag. -/
theorem grid3 : (2 + 1 < 3 - 1 + 2) ∧
    ∀ u v, yQ u v ≠ 0 → u + v ≤ 24 + 3 → 2 ∣ u ∧ 2 ∣ v := by
  obtain ⟨odd, least, profile, -⟩ := support_hyps
  refine ⟨by decide, data2.grid_step_lag (r := 3) (by decide) (by decide) (by decide) prof odd
    least profile (fun s _ _ => by rw [higher 3 (by omega), higher 3 (by omega)]) (lag := 2)
    dvd_rfl (by decide) (by decide) (by decide) (fun u v hu => ?_) (fun x x0 x2 _ v _ => ?_)⟩
  · unfold yQ
    rw [Int.cast_eq_zero]
    by_contra c
    obtain ⟨h1, h2⟩ := yT_ne c
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    · obtain rfl : v = 24 := by omega
      exact c (by decide)
    · omega
  · unfold yQ
    rw [Int.cast_eq_zero]
    by_contra c
    have := yT_ne c
    omega

end SkewExistenceAyb.OriginalStop.Witness
