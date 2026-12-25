/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstFull

/-!
# Regular steps and safe lifts in `lem:original-stop`

The `p`-step of the lists `Z^r` obtained from `eq:first-full` at two probes: on the regular
classes, and, given the full period at smaller grades, on the safe positions of the other classes,
with `eq:safe-both`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- The support facts of `eq:first-lower-data` used by the steps, through the grade `R`, with the
probe position `i`. -/
structure FirstSteps (X Y : ℕ → ℕ → K) (n e a H p q L R i : ℕ) : Prop where
  X_skew : ∀ u v, X u v = -X v u
  Y_skew : ∀ u v, Y u v = -Y v u
  X_zero : ∀ u, X u 0 = 0
  X_low : ∀ u v, u + v < n - H → X u v = 0
  Y_low : ∀ u v, u + v < n → Y u v = 0
  /-- `eq:polarized` on the box of span `n + e`. -/
  pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
    (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
      + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
      + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
        + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0
  H_le : H ≤ n
  q_n : q ∣ n
  q_H : q ∣ H
  q_p : q ∣ p
  q_L : q ∣ L
  L_p : L ∣ p
  L_m : L ∣ n - H
  a_lt : a < L
  /-- Before the age `a` both indices of `X'` are on `L`. -/
  old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v
  /-- The grid of `Y'` through the grade `R`. -/
  grid : ∀ u v, Y u v ≠ 0 → u + v ≤ n + R → q ∣ u ∧ q ∣ v
  q_i : q ∣ i
  i_safe : ¬(L : ℤ) ∣ (i : ℤ) - H
  e_le : e ≤ a + i
  i_fit : i + p + a + R ≤ n + e
  i_le : i + p ≤ n
  /-- The two probes have equal leading values at every grade. -/
  anchor : ∀ z ≤ R, tabC Y n z (i + p : ℕ) = tabC Y n z i
  lead : tabC Y n 0 i ≠ 0

namespace FirstSteps

variable {X Y : ℕ → ℕ → K} {n e a H p q L R i : ℕ}

/-- A nonzero `C^z_s` has `q ∣ s` and `q ∣ z`. -/
theorem tabC_support (D : FirstSteps X Y n e a H p q L R i) {z : ℕ} (hz : z ≤ R) {s : ℤ}
    (h : tabC Y n z s ≠ 0) : (q : ℤ) ∣ s ∧ q ∣ z := by
  unfold tabC zent at h
  split_ifs at h with c
  swap
  · exact absurd rfl h
  obtain ⟨c1, c2⟩ := c
  obtain ⟨h1, h2⟩ := D.grid _ _ h (by omega)
  have hn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg c1] at a1
  rw [Int.toNat_of_nonneg c2] at a2
  have hs : (q : ℤ) ∣ s := by simpa using dvd_sub hn a1
  exact ⟨hs, Int.natCast_dvd_natCast.1 (by simpa using dvd_sub a2 hs)⟩

/-- No older carrier leg at a safe position or at the literal zero. -/
theorem tabX_eq_zero (D : FirstSteps X Y n e a H p q L R i) {y : ℕ} (hy : y < H + a) {s : ℤ}
    (safe : s = 0 ∨ ¬(L : ℤ) ∣ s - H) : tabX X n H y s = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  obtain ⟨c1, c2⟩ := c
  have hH := D.H_le
  by_contra h
  obtain ⟨h1, h2⟩ := D.old_on_L _ _ h (by omega)
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg c1] at a1
  rw [Int.toNat_of_nonneg c2] at a2
  have hm : (L : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 D.L_m
    rwa [Nat.cast_sub hH] at this
  rcases safe with rfl | hs
  · rw [zero_add] at a2 c2
    have ha := D.a_lt
    rcases c2.eq_or_lt with h0 | h0
    · rw [show ((0 : ℤ) + y - H).toNat = 0 by omega] at h
      exact h (D.X_zero _)
    · have := Int.le_of_dvd h0 a2
      omega
  · refine hs ?_
    have := dvd_sub hm a1
    rwa [show (n : ℤ) - H - (n - s) = s - H by ring] at this

/-- A position off `q` is safe. -/
theorem safe_of_off (D : FirstSteps X Y n e a H p q L R i) {s : ℤ} (hs : ¬(q : ℤ) ∣ s) :
    ¬(L : ℤ) ∣ s - H := fun h => hs <| by
  have h1 := (Int.natCast_dvd_natCast.2 D.q_L).trans h
  have h2 := dvd_add h1 (Int.natCast_dvd_natCast.2 D.q_H)
  simpa using h2

/-- `Z^r_{n - a - r - k} = -Z^r_k`. -/
theorem tabZ_reflect (D : FirstSteps X Y n e a H p q L R i) (r : ℕ) (k : ℤ) :
    tabZ X n a r (n - a - r - k) = -tabZ X n a r k := by
  unfold tabZ
  rw [zent_skew D.X_skew]
  congr 2 <;> ring

/-- The new part of `eq:first-full`. -/
def newPart (X Y : ℕ → ℕ → K) (n a r : ℕ) (i j : ℤ) : K :=
  ∑ z ∈ range (r + 1),
    tabC Y n z i * (tabZ X n a (r - z) j - tabZ X n a (r - z) (j + i + z))

/-- `eq:first-full` when none of the three sites carries an older leg. -/
private theorem full (D : FirstSteps X Y n e a H p q L R i) (r : ℕ) {u v w : ℤ}
    (hu : -(e : ℤ) ≤ u) (hu' : u ≤ n) (hv : -(e : ℤ) ≤ v) (hv' : v ≤ n)
    (hw : -(e : ℤ) ≤ w) (hw' : w ≤ n) (sum : u + v + w = n - (a + r))
    (su : u = 0 ∨ ¬(L : ℤ) ∣ u - H) (sv : v = 0 ∨ ¬(L : ℤ) ∣ v - H)
    (sw : w = 0 ∨ ¬(L : ℤ) ∣ w - H) :
    newPart X Y n a r u v + newPart X Y n a r v w + newPart X Y n a r w u = 0 := by
  have h := first_full_of_polarized D.X_skew D.Y_skew D.X_low D.Y_low D.pol (r := r) hu hu' hv
    hv' hw hw' sum
  have old : ∀ s t : ℤ, (s = 0 ∨ ¬(L : ℤ) ∣ s - H) → (∑ y ∈ range (H + a),
      tabX X n H y s
        * (tabC Y n (H + a + r - y) t - tabC Y n (H + a + r - y) (t + s - H + y))) = 0 :=
    fun s t hs => sum_eq_zero fun y hy => by
      rw [D.tabX_eq_zero (mem_range.1 hy) hs, zero_mul]
  simp only [old _ _ su, old _ _ sv, old _ _ sw, add_zero] at h
  exact h

/-- **Regular steps of `lem:original-stop`.**  On the classes `q ∤ j`, `q ∤ j + a + r`, the list
`Z^r` has the step `p` on the whole fitted range. -/
theorem regular_step (D : FirstSteps X Y n e a H p q L R i) :
    ∀ r ≤ R, ∀ j : ℤ, -(e : ℤ) ≤ j → j + a + r + i + p ≤ n + e → ¬(q : ℤ) ∣ j →
      ¬(q : ℤ) ∣ j + a + r → tabZ X n a r (j + p) = tabZ X n a r j := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr j hj hfit off off'
    have he := D.e_le
    have hif := D.i_fit
    have hile := D.i_le
    have qn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
    have qp : (q : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.q_p
    have qi : (q : ℤ) ∣ i := Int.natCast_dvd_natCast.2 D.q_i
    set l : ℤ := n - (a + r) - (i + p : ℕ) - j with hl
    have offp : ¬(q : ℤ) ∣ j + p := fun h => off (by simpa using dvd_sub h qp)
    have offl : ¬(q : ℤ) ∣ l := fun h => off' <| by
      have := dvd_sub (dvd_sub (dvd_sub qn qi) qp) h
      rwa [show (n : ℤ) - i - p - l = j + a + r by rw [hl]; push_cast; ring] at this
    have zeroC : ∀ z ∈ range (r + 1), ∀ s : ℤ, ¬(q : ℤ) ∣ s → tabC Y n z s = 0 :=
      fun z hz s hs => by_contra fun h =>
        hs (D.tabC_support (by have := mem_range.1 hz; omega) h).1
    have zeroN : ∀ s t : ℤ, ¬(q : ℤ) ∣ s → newPart X Y n a r s t = 0 := fun s t hs =>
      sum_eq_zero fun z hz => by rw [zeroC z hz s hs, zero_mul]
    have isafe : ¬(L : ℤ) ∣ ((i + p : ℕ) : ℤ) - H := fun h => D.i_safe <| by
      have := dvd_sub h (Int.natCast_dvd_natCast.2 D.L_p)
      rwa [show ((i + p : ℕ) : ℤ) - H - p = i - H by push_cast; ring] at this
    have h1 := D.full r (u := (i + p : ℕ)) (v := j) (w := l) (by omega) (by omega) hj
      (by omega) (by omega) (by omega) (by omega) (Or.inr isafe)
      (Or.inr (D.safe_of_off off)) (Or.inr (D.safe_of_off offl))
    have h2 := D.full r (u := i) (v := j + p) (w := l) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inr D.i_safe)
      (Or.inr (D.safe_of_off offp)) (Or.inr (D.safe_of_off offl))
    rw [zeroN j l off, zeroN l _ offl, add_zero, add_zero] at h1
    rw [zeroN (j + p) l offp, zeroN l _ offl, add_zero, add_zero] at h2
    have diff : newPart X Y n a r (i + p : ℕ) j - newPart X Y n a r i (j + p)
        = tabC Y n 0 i * (tabZ X n a r j - tabZ X n a r (j + p)) := by
      unfold newPart
      rw [← sum_sub_distrib, sum_eq_single 0]
      · rw [D.anchor 0 (by omega), Nat.sub_zero,
          show j + ((i + p : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = j + p + i + ((0 : ℕ) : ℤ) by
            push_cast; ring]
        ring
      · intro z hz hz0
        have hzr := mem_range.1 hz
        rw [D.anchor z (by omega),
          show j + ((i + p : ℕ) : ℤ) + (z : ℤ) = j + p + i + z by push_cast; ring]
        by_cases hC : tabC Y n z i = 0
        · rw [hC, zero_mul, zero_mul, sub_zero]
        have qz : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 (D.tabC_support (by omega) hC).2
        have low := ih (r - z) (by omega) (by omega) j hj (by omega) off (fun h => off' <| by
          have := dvd_add h qz
          rwa [show j + a + ((r - z : ℕ) : ℤ) + z = j + a + r by omega] at this)
        rw [low]
        ring
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    rw [h1, h2, sub_zero] at diff
    have := (mul_eq_zero.1 diff.symm).resolve_left D.lead
    exact (sub_eq_zero.1 this).symm

/-- **`eq:safe-both`.** -/
theorem safe_both (D : FirstSteps X Y n e a H p q L R i) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r) {u v : ℤ} (hu : -(e : ℤ) ≤ u) (hu' : u ≤ n) (hv : -(e : ℤ) ≤ v)
    (hv' : v ≤ n) (hw : -(e : ℤ) ≤ n - (a + r) - u - v) (hw' : n - (a + r) - u - v ≤ n)
    (qu : (q : ℤ) ∣ u) (qv : (q : ℤ) ∣ v) (su : u = 0 ∨ ¬(L : ℤ) ∣ u - H)
    (sv : v = 0 ∨ ¬(L : ℤ) ∣ v - H) :
    ∑ z ∈ range (r + 1),
      (tabC Y n z u * (tabZ X n a (r - z) v - tabZ X n a (r - z) (u + v + z))
        + tabC Y n z v * (tabZ X n a (r - z) u - tabZ X n a (r - z) (u + v + z))) = 0 := by
  have hile := D.i_le
  set w : ℤ := n - (a + r) - u - v with hwdef
  have offw : ¬(q : ℤ) ∣ w := fun h => off <| Int.natCast_dvd_natCast.1 <| by
    have := dvd_sub (dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 D.q_n) qu) qv) h
    rwa [show (n : ℤ) - u - v - w = ((a + r : ℕ) : ℤ) by rw [hwdef]; push_cast; ring] at this
  have h := D.full r hu hu' hv hv' hw hw' (by omega) su sv (Or.inr (D.safe_of_off offw))
  have third : newPart X Y n a r w u = 0 := sum_eq_zero fun z hz => by
    have : tabC Y n z w = 0 := by_contra fun c =>
      offw (D.tabC_support (by have := mem_range.1 hz; omega) c).1
    rw [this, zero_mul]
  rw [third, add_zero] at h
  unfold newPart at h
  rw [← sum_add_distrib] at h
  rw [← h]
  refine sum_congr rfl fun z hz => ?_
  have := mem_range.1 hz
  have r1 := D.tabZ_reflect (r - z) (u + v + z)
  have r2 := D.tabZ_reflect (r - z) u
  rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - (u + v + z) = w by omega] at r1
  rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - u = w + v + z by omega] at r2
  rw [add_comm v u, r1, r2]
  ring

/-- **Safe lifts of the remaining classes.**  At a grade with `q ∤ a + r`, given the step `p` of
all smaller grades on the grid classes and the period `p` of the leading lists there, `Z^r` has
the step `p` at the probe and at every safe grid position in the fitted range. -/
theorem safe_step (D : FirstSteps X Y n e a H p q L R i) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r)
    (periodC : ∀ z ≤ r, ∀ s : ℤ, -(e : ℤ) ≤ s → s + a + r + i + p ≤ n + e → (q : ℤ) ∣ s →
      tabC Y n z (s + p) = tabC Y n z s)
    (low : ∀ z, 1 ≤ z → z ≤ r → q ∣ z → ∀ s : ℤ, -(e : ℤ) ≤ s → s + a + (r - z : ℕ) + p ≤ n + e →
      (q : ℤ) ∣ s → tabZ X n a (r - z) (s + p) = tabZ X n a (r - z) s) :
    tabZ X n a r (i + p : ℕ) = tabZ X n a r i ∧
      ∀ j : ℤ, -(e : ℤ) ≤ j → j + a + r + i + p ≤ n + e → (q : ℤ) ∣ j →
        ¬(L : ℤ) ∣ j - H → tabZ X n a r (j + p) = tabZ X n a r j := by
  have he := D.e_le
  have hif := D.i_fit
  have hile := D.i_le
  have qi : (q : ℤ) ∣ i := Int.natCast_dvd_natCast.2 D.q_i
  have qp : (q : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.q_p
  have qip : (q : ℤ) ∣ ((i + p : ℕ) : ℤ) := by push_cast; exact dvd_add qi qp
  have isafe : ¬(L : ℤ) ∣ ((i + p : ℕ) : ℤ) - H := fun h => D.i_safe <| by
    have := dvd_sub h (Int.natCast_dvd_natCast.2 D.L_p)
    rwa [show ((i + p : ℕ) : ℤ) - H - p = i - H by push_cast; ring] at this
  have c0 : (q : ℤ) ∣ 0 := dvd_zero _
  -- the anchor, from the two comparisons with the literal zero
  have anchor : tabZ X n a r (i + p : ℕ) = tabZ X n a r i := by
    have h1 := D.safe_both hr off (u := i) (v := 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) qi c0 (Or.inr D.i_safe) (Or.inl rfl)
    have h2 := D.safe_both hr off (u := (i + p : ℕ)) (v := 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) qip c0 (Or.inr isafe) (Or.inl rfl)
    have h := congrArg₂ (· - ·) h1 h2
    simp only [sub_zero, add_zero] at h
    rw [← sum_sub_distrib, sum_eq_single 0] at h
    · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
      rw [D.anchor 0 (by omega)] at h
      have : tabC Y n 0 i * (tabZ X n a r (i + p : ℕ) - tabZ X n a r i) = 0 := by
        linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left D.lead)
    · intro z hz hz0
      have hzr := mem_range.1 hz
      rw [D.anchor z (by omega)]
      by_cases hC : tabC Y n z i = 0 ∧ tabC Y n z 0 = 0
      · rw [hC.1, hC.2]
        ring
      have qz : (q : ℤ) ∣ z := by
        refine Int.natCast_dvd_natCast.2 ?_
        rcases not_and_or.1 hC with c | c
        · exact (D.tabC_support (by omega) c).2
        · exact (D.tabC_support (by omega) c).2
      have qz' := Int.natCast_dvd_natCast.1 qz
      have e1 := low z (by omega) (by omega) qz' i (by omega) (by omega) qi
      have e2 := low z (by omega) (by omega) qz' (i + z) (by omega) (by omega) (dvd_add qi qz)
      rw [show ((i + p : ℕ) : ℤ) = i + p by push_cast; ring,
        show (i : ℤ) + p + z = i + z + p by ring, e1, e2]
      ring
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  refine ⟨anchor, fun j hj hfit qj sj => ?_⟩
  have qjp : (q : ℤ) ∣ j + p := dvd_add qj qp
  have sjp : ¬(L : ℤ) ∣ j + p - H := fun h => sj <| by
    have := dvd_sub h (Int.natCast_dvd_natCast.2 D.L_p)
    rwa [show j + p - H - p = j - H by ring] at this
  have h1 := D.safe_both hr off (u := (i + p : ℕ)) (v := j) (by omega) (by omega) hj (by omega)
    (by omega) (by omega) qip qj (Or.inr isafe) (Or.inr sj)
  have h2 := D.safe_both hr off (u := i) (v := j + p) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) qi qjp (Or.inr D.i_safe) (Or.inr sjp)
  have h := congrArg₂ (· - ·) h1 h2
  simp only [sub_zero] at h
  rw [← sum_sub_distrib, sum_eq_single 0] at h
  · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
    rw [D.anchor 0 (by omega), periodC 0 (by omega) j hj hfit qj, anchor,
      show ((i + p : ℕ) : ℤ) + j = i + (j + p) by push_cast; ring] at h
    have : tabC Y n 0 i * (tabZ X n a r j - tabZ X n a r (j + p)) = 0 := by
      linear_combination h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left D.lead)).symm
  · intro z hz hz0
    have hzr := mem_range.1 hz
    rw [D.anchor z (by omega), periodC z (by omega) j hj hfit qj,
      show ((i + p : ℕ) : ℤ) + j + z = i + (j + p) + z by push_cast; ring]
    by_cases hC : tabC Y n z i = 0 ∧ tabC Y n z j = 0
    · rw [hC.1, hC.2]
      ring
    have qz : q ∣ z := by
      rcases not_and_or.1 hC with c | c
      · exact (D.tabC_support (by omega) c).2
      · exact (D.tabC_support (by omega) c).2
    have e1 := low z (by omega) (by omega) qz j hj (by omega) qj
    have e2 := low z (by omega) (by omega) qz i (by omega) (by omega) qi
    rw [show ((i + p : ℕ) : ℤ) = i + p by push_cast; ring, e1, e2]
    ring
  · intro h
    exact absurd (mem_range.2 (by omega)) h

end FirstSteps

/-- A leading list on the diagonal `20` with entries on the even classes. -/
private def smallY (u v : ℕ) : ℚ :=
  if (u = 18 ∧ v = 2) ∨ (u = 14 ∧ v = 6) then 1
  else if (u = 2 ∧ v = 18) ∨ (u = 6 ∧ v = 14) then -1 else 0

private theorem smallY_ne {u v : ℕ} (h : smallY u v ≠ 0) :
    u + v = 20 ∧ 2 ∣ u ∧ 2 ∣ v := by
  unfold smallY at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

/-- `FirstSteps` is satisfiable with a nonzero leading list `C`.  Here `X = 0`, so the lists `Z`
vanish. -/
example : FirstSteps (fun _ _ => (0 : ℚ)) smallY 20 0 1 4 4 2 4 1 2 where
  X_skew _ _ := by simp
  Y_skew u v := by
    unfold smallY
    split_ifs <;> first | (exfalso; omega) | norm_num
  X_zero _ := rfl
  X_low _ _ _ := rfl
  Y_low u v h := by
    by_contra c
    have := (smallY_ne c).1
    omega
  pol _ _ _ _ _ _ := by simp
  H_le := by decide
  q_n := by decide
  q_H := by decide
  q_p := by decide
  q_L := by decide
  L_p := dvd_rfl
  L_m := by decide
  a_lt := by decide
  old_on_L _ _ h := absurd rfl h
  grid _ _ h _ := (smallY_ne h).2
  q_i := by decide
  i_safe := by decide
  e_le := by decide
  i_fit := by decide
  i_le := by decide
  anchor z hz := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with rfl | rfl <;>
      simp [tabC, zent, smallY]
  lead := by simp [tabC, zent, smallY]

end SkewExistenceAyb
