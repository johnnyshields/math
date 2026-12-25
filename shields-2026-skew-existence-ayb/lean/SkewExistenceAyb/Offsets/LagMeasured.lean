/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagGrowth
import SkewExistenceAyb.Offsets.LagShift

/-!
# `lem:lag-slice` in the variables of the comparison

`lem:lag-slice` with `Y x y` the coefficient of `Y'` at exponents `x`, `y`.  The retained
coefficient, `eq:retained-window`, the exchange of exponents and `eq:retained-shift` are obtained
from skewness, the lag, the post rows below `b`, and the equation at `2n + a + t + s`.

* `Measured`: the inputs.
* `Measured.lagData`: they give `LagData`.
* `Measured.lag_slice`: **`lem:lag-slice`**.
* `cyclic_of_whole`: the equation with cyclic lists when the lists are whole (the tie).
* `cyclic_of_cancel`: the same when the coefficients at every difference cancel.
* `cyclic_of_reflected`: the same when the lists differ from their cycles only where the
  mirrored position is on `p` (`eq:reflected-landing`) and `Y'` has period `p` there.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K]

/-- The three terms of the equation at `2n + a + t + s`, with lists `W`. -/
def cyclicSum (Y : ℤ → ℤ → K) (W : ℕ → ℤ → K) (n t s : ℕ) (i j k : ℤ) : K :=
  ∑ α ∈ range (s + 1), Y (n - i) (i + t + α) * (W (s - α) j + W (s - α) k)
    + ∑ α ∈ range (s + 1), Y (n - j) (j + t + α) * (W (s - α) k + W (s - α) i)
    + ∑ α ∈ range (s + 1), Y (n - k) (k + t + α) * (W (s - α) i + W (s - α) j)

/-- **Replacement by cycles, whole lists**: the lists agree with their cycles on the admitted
positions. -/
theorem cyclic_of_whole {Y : ℤ → ℤ → K} {W F : ℕ → ℤ → K} {b n t s : ℕ} {a : ℤ}
    (whole : ∀ v ≤ s, ∀ i, Admitted b n a i → W v i = F v i) {i j k : ℤ}
    (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (eq : cyclicSum Y W n t s i j k = 0) : cyclicSum Y F n t s i j k = 0 := by
  rw [← eq]
  unfold cyclicSum
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
  · refine sum_congr rfl fun α _ => ?_
    rw [whole _ (Nat.sub_le _ _) _ (by assumption), whole _ (Nat.sub_le _ _) _ (by assumption)]

/-- **Replacement by cycles**, one difference at a time: the equation holds with the cycles if
at every difference the two coefficients of `Y'` multiplying it cancel. -/
theorem cyclic_of_cancel {Y : ℤ → ℤ → K} {W F : ℕ → ℤ → K} {b n t s : ℕ} {a : ℤ}
    (cancel : ∀ x y z : ℤ, x + y + z = (n : ℤ) - a - t - s → Admitted b n a x →
      Admitted b n a y → Admitted b n a z → ∀ α ≤ s, W (s - α) z ≠ F (s - α) z →
      Y (n - x) (x + t + α) + Y (n - y) (y + t + α) = 0)
    {i j k : ℤ} (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s)
    (eq : cyclicSum Y W n t s i j k = 0) : cyclicSum Y F n t s i j k = 0 := by
  have one : ∀ x y z : ℤ, x + y + z = (n : ℤ) - a - t - s →
      Admitted b n a x → Admitted b n a y → Admitted b n a z →
      ∀ α ≤ s, (Y (n - x) (x + t + α) + Y (n - y) (y + t + α)) * (W (s - α) z - F (s - α) z)
        = 0 := by
    intro x y z e hx hy hz α αs
    by_cases c : W (s - α) z = F (s - α) z
    · rw [c, sub_self, mul_zero]
    rw [cancel x y z e hx hy hz α αs c, zero_mul]
  have diff : cyclicSum Y W n t s i j k - cyclicSum Y F n t s i j k = 0 := by
    have r : cyclicSum Y W n t s i j k - cyclicSum Y F n t s i j k
        = ∑ α ∈ range (s + 1),
          ((Y (n - i) (i + t + α) + Y (n - j) (j + t + α)) * (W (s - α) k - F (s - α) k)
          + (Y (n - j) (j + t + α) + Y (n - k) (k + t + α)) * (W (s - α) i - F (s - α) i)
          + (Y (n - k) (k + t + α) + Y (n - i) (i + t + α)) * (W (s - α) j - F (s - α) j)) := by
      unfold cyclicSum
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun α _ => by ring
    rw [r]
    refine sum_eq_zero fun α hα => ?_
    have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    rw [one i j k sum hi hj hk α αs, one j k i (by linear_combination sum) hj hk hi α αs,
      one k i j (by linear_combination sum) hk hi hj α αs, add_zero, add_zero]
  rw [eq, zero_sub, neg_eq_zero] at diff
  exact diff

/-- **Replacement by cycles through `eq:reflected-landing`**: a list differs from its cycle at
`k` only if `p ∣ a + v + k`, that is the mirrored position `n - a - v - k` is congruent to `n`,
and there the two coefficients of `Y'` multiplying the difference cancel, by the `p`-step and the
exchange of exponents. -/
theorem cyclic_of_reflected {Y : ℤ → ℤ → K} {W F : ℕ → ℤ → K} {b n t s p : ℕ} {a : ℤ}
    (skew : ∀ x y, Y x y = -Y y x)
    (landing : ∀ v ≤ s, ∀ k, Admitted b n a k → W v k ≠ F v k → (p : ℤ) ∣ a + v + k)
    (step : ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i → Admitted b n a i' →
      i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
        Y (n - i') (i' + t + α) = Y (n - (n - t - α - i))
        ((n - t - α - i) + t + α))
    {i j k : ℤ} (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s)
    (eq : cyclicSum Y W n t s i j k = 0) : cyclicSum Y F n t s i j k = 0 := by
  refine cyclic_of_cancel (fun x y z e hx hy hz α αs c => ?_) hi hj hk sum eq
  have J := landing (s - α) (Nat.sub_le _ _) z hz c
  have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
  have pj : (p : ℤ) ∣ y - (n - t - α - x) := by
    have := dvd_neg.2 J
    rw [show -(a + ((s - α : ℕ) : ℤ) + z) = y - (n - t - α - x) by
      rw [cast]; linear_combination -e] at this
    exact this
  have flip : Y (n - (n - t - α - x)) ((n - t - α - x) + t + α) = -Y (n - x) (x + t + α) := by
    rw [skew (n - x)]
    rw [neg_neg]
    congr 1 <;> ring
  have fit : x + y + t + α ≤ (n : ℤ) + max (-a) 0 := by
    have := le_max_left (-a) 0
    have := le_max_right (-a) 0
    have zlo := hz.1
    rcases le_total a 0 with c' | c'
    · rw [max_eq_right c'] at zlo
      omega
    · rw [max_eq_left c'] at zlo
      omega
  rw [step α αs x y hx hy fit pj, flip, add_neg_cancel]

/-- The inputs of `lem:lag-slice` in the variables of the comparison.  `F v` is the measured
`b`-cycle of grade `v`; `equation` is the equation at `2n + a + t + s` after the lists have been
replaced by their cycles. -/
structure Measured (d b t n : ℕ) (a : ℤ) (Y : ℤ → ℤ → K) (F : ℕ → ℤ → K) : Prop where
  d_pos : 0 < d
  d_b : d ∣ b
  b_pos : 0 < b
  b_t : b ∣ t
  b_le_t : b ≤ t
  b_n : b ∣ n
  room : t + 4 * b ≤ n
  a_gt : -(d : ℤ) < a
  a_lt : a < d
  skew : ∀ x y, Y x y = -Y y x
  /-- The true lag of `Y'`. -/
  lag : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t → Y x y = 0
  /-- The whole post rows below `b`. -/
  post : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x → x < t + b →
    Y x y = 0
  periodic : ∀ v x, F v (x + b) = F v x
  lead_periodic : ∀ x, F 0 (x + d) = F 0 x
  least : ∀ p : ℤ, (∀ x, F 0 (x + p) = F 0 x) → (d : ℤ) ∣ p
  odd : ∀ v x, F v x = -F v (-a - v - x)
  blank : ∀ x, 0 ≤ x → x ≤ -a → F 0 x = 0
  /-- The slice of cost zero is already on `d`. -/
  zero : ∀ i : ℤ, ¬(b : ℤ) ∣ i → Y (n - i) (i + t) ≠ 0 → (d : ℤ) ∣ i
  equation : ∀ s : ℕ, 0 < s → s + d ≤ b → ∀ i j k : ℤ, i + j + k = (n : ℤ) - a - t - s →
    Admitted b n a i → Admitted b n a j → Admitted b n a k → cyclicSum Y F n t s i j k = 0

/-- The retained coefficient: both exponents off `b`, cost at most `b - d`. -/
def retainedPart (d b t n : ℕ) (Y : ℤ → ℤ → K) (α : ℕ) (i : ℤ) : K :=
  if α + d ≤ b ∧ ¬(b : ℤ) ∣ i ∧ ¬(b : ℤ) ∣ i + α then Y (n - i) (i + t + α) else 0

namespace Measured

variable {d b t n : ℕ} {a : ℤ} {Y : ℤ → ℤ → K} {F : ℕ → ℤ → K}

/-- The measured inputs give the retained data, with `eq:retained-window` and
`eq:retained-shift`. -/
theorem lagData (h : Measured d b t n a Y F) :
    LagData d b t n a (retainedPart d b t n Y) F := by
  have bn : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.b_n
  have bt : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.b_t
  have supp : ∀ α i, retainedPart d b t n Y α i ≠ 0 →
      α + d ≤ b ∧ ¬(b : ℤ) ∣ i ∧ ¬(b : ℤ) ∣ i + α ∧ Y (n - i) (i + t + α) ≠ 0 := by
    intro α i c
    unfold retainedPart at c
    split_ifs at c with g
    · exact ⟨g.1, g.2.1, g.2.2, c⟩
    · exact absurd rfl c
  -- an exponent off `b` of a nonzero coefficient is beyond `t + b`
  have far : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → ¬(b : ℤ) ∣ x →
      Y x y ≠ 0 → (t : ℤ) + b ≤ x := by
    intro α αb x y e xb ne
    have h1 : (t : ℤ) ≤ x := by
      by_contra c
      exact ne (h.lag α αb x y e (by omega))
    have h2 : x ≠ t := fun c => xb (c ▸ bt)
    by_contra c
    by_cases h3 : x = t + b
    · exact xb (h3 ▸ dvd_add bt dvd_rfl)
    exact ne (h.post α αb x y e (by omega) (by omega))
  refine ⟨h.d_pos, h.d_b, h.b_pos, h.b_t, h.b_le_t, h.b_n, h.room, h.a_gt, h.a_lt,
    fun α i c => ?_, fun α i c => ⟨(supp α i c).2.1, (supp α i c).2.2.1⟩, fun α i => ?_,
    h.periodic, h.lead_periodic, h.least, h.odd, h.blank, fun i c => ?_,
    fun s s0 sb i j k sum hi hj hk => ?_⟩
  · obtain ⟨αb, i1, i2, ne⟩ := supp α i c
    have x1 := far α αb (n - i) (i + t + α) (by ring) (fun c => i1 (by
      have := dvd_sub bn c; rwa [sub_sub_cancel] at this)) ne
    have x2 := far α αb (i + t + α) (n - i) (by ring) (fun c => i2 (by
      have := dvd_sub c bt
      rwa [show i + (t : ℤ) + α - t = i + α by ring] at this))
      (by rw [h.skew]; exact neg_ne_zero.2 ne)
    exact ⟨by omega, by omega⟩
  · have e1 : (b : ℤ) ∣ (n : ℤ) - t - α - i ↔ (b : ℤ) ∣ i + α := by
      have m : (b : ℤ) ∣ (n : ℤ) - t := dvd_sub bn bt
      rw [show (n : ℤ) - t - α - i = (n - t) - (i + α) by ring]
      exact dvd_sub_right m
    have e2 : (b : ℤ) ∣ (n : ℤ) - t - α - i + α ↔ (b : ℤ) ∣ i := by
      rw [show (n : ℤ) - t - α - i + α = (n - t) - i by ring]
      exact dvd_sub_right (dvd_sub bn bt)
    unfold retainedPart
    simp only [e1, e2, and_comm (a := ¬(b : ℤ) ∣ i + α)]
    split_ifs
    · rw [h.skew]
      congr 2 <;> ring
    · rw [neg_zero]
  · obtain ⟨-, i1, -, ne⟩ := supp 0 i c
    exact h.zero i i1 (by simpa using ne)
  · set T : ℕ → ℤ → K := fun α i => if α + d ≤ b then Y (n - i) (i + t + α) else 0 with hT
    have trunc : ∀ α ∈ range (s + 1), ∀ i, T α i = Y (n - i) (i + t + α) := by
      intro α hα i
      have := mem_range.1 hα
      exact ite_eq_left (by omega)
    refine retained_shift_of_cyclic (T := T) h.b_n h.b_t h.periodic h.odd (fun α i => ?_)
      (fun α ne => ?_) sum hi.2.2 hj.2.2 hk.2.2 ?_
    · unfold retainedPart
      simp only [hT]
      by_cases αb : α + d ≤ b
      · by_cases c : (b : ℤ) ∣ i ∨ (b : ℤ) ∣ i + α
        · rw [ite_eq_left c, ite_eq_right]
          exact fun g => c.elim g.2.1 g.2.2
        · rw [not_or] at c
          rw [ite_eq_right (not_or.2 c), ite_eq_left ⟨αb, c⟩, ite_eq_left αb]
      · rw [ite_eq_right (fun g => αb g.1), ite_eq_right αb, ite_self]
    · simp only [hT] at ne
      split_ifs at ne with αb
      swap
      · exact absurd rfl ne
      by_contra c
      have α0 : α ≠ 0 := fun e => c (e ▸ dvd_zero _)
      have αlt : α < b := by have := h.d_pos; omega
      exact ne (by
        rw [h.skew, h.post α αb (0 + t + α) (n - 0) (by ring) (by omega) (by omega), neg_zero])
    · have := h.equation s s0 sb i j k sum hi hj hk
      unfold cyclicSum at this
      rw [← this]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
        exact sum_congr rfl fun α hα => by rw [trunc α hα]

variable [CharZero K]

/-- **`lem:lag-slice`**: at the step `b` reached by the growth, both exponents of every nonzero
coefficient of the slice of cost zero are on `b`. -/
theorem lag_slice (h : Measured d b t n a Y F) (g : LagData.Grows F a d b b) {i : ℤ}
    (ne : Y (n - i) (i + t) ≠ 0) : (b : ℤ) ∣ (n : ℤ) - i ∧ (b : ℤ) ∣ i + t := by
  have bn : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.b_n
  have bt : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.b_t
  have bi : (b : ℤ) ∣ i := by
    by_contra c
    have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
    have z := h.lagData.lag_slice g i
    unfold retainedPart at z
    rw [ite_eq_left ⟨by omega, c, by simpa using c⟩] at z
    exact ne (by simpa using z)
  exact ⟨dvd_sub bn bi, dvd_add bi bt⟩

end Measured

/-! ## Instances -/

/-- A coefficient of `Y'` with exponents `52`, `28` and their exchange. -/
def lagY (x y : ℤ) : ℚ :=
  if x = 52 ∧ y = 28 then 1 else if x = 28 ∧ y = 52 then -1 else 0

theorem lagY_supp {x y : ℤ} (c : lagY x y ≠ 0) : x = 52 ∧ y = 28 ∨ x = 28 ∧ y = 52 := by
  unfold lagY at c
  split_ifs at c with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl c

/-- **Non-vacuity of `Measured`**, with a nonzero coefficient of cost zero: `d = 4`, `b = 8`,
`t = 16`, `n = 64`, `a = 1`, positive cycles zero. -/
theorem measured_witness :
    Measured 4 8 16 64 1 lagY (fun v x => if v = 0 then lagList 0 x else 0) ∧
      lagY (64 - 12) (12 + 16) ≠ 0 := by
  have base := lagData_witness.1
  refine ⟨⟨base.d_pos, base.d_b, base.b_pos, base.b_t, base.b_le_t, base.b_n, base.room,
    base.a_gt, base.a_lt, fun x y => ?_, fun α _ x y e x1 => ?_, fun α αb x y e x1 x2 => ?_,
    base.periodic, base.lead_periodic, base.least, base.odd, base.blank, fun i _ c => ?_,
    fun s s0 _ i j k _ _ _ _ => ?_⟩, by norm_num [lagY]⟩
  · unfold lagY
    split_ifs <;> first | omega | norm_num
  · by_contra c
    rcases lagY_supp c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · by_contra c
    rcases lagY_supp c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rcases lagY_supp c with ⟨e1, -⟩ | ⟨e1, -⟩
    · have : i = 12 := by omega
      omega
    · have : i = 36 := by omega
      omega
  · have only : ∀ m : ℤ, ∀ α ∈ range (s + 1), ∀ x y : ℤ,
        lagY (64 - m) (m + 16 + α) *
          ((if s - α = 0 then lagList 0 x else 0) + (if s - α = 0 then lagList 0 y else 0))
          = 0 := by
      intro m α hα x y
      by_cases c : s - α = 0
      · have αs : α = s := by have := mem_range.1 hα; omega
        have : lagY (64 - m) (m + 16 + α) = 0 := by
          by_contra c'
          rcases lagY_supp c' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
        rw [this, zero_mul]
      · rw [ite_eq_right c, ite_eq_right c, add_zero, mul_zero]
    unfold cyclicSum
    push_cast
    rw [sum_eq_zero fun α hα => only i α hα j k, sum_eq_zero fun α hα => only j α hα k i,
      sum_eq_zero fun α hα => only k α hα i j]
    simp

/-- **Non-vacuity of `Measured.lag_slice`**: the growth passes from `4` to `8`; `Y'` is zero, as
the conclusion requires at cost zero. -/
theorem measured_growth_witness :
    ∃ F : ℕ → ℤ → ℚ, Measured 4 8 16 64 1 (fun _ _ => 0) F ∧ LagData.Grows F 1 4 8 8 := by
  obtain ⟨F, h, g⟩ := lag_slice_witness
  refine ⟨F, ⟨h.d_pos, h.d_b, h.b_pos, h.b_t, h.b_le_t, h.b_n, h.room, h.a_gt, h.a_lt,
    fun _ _ => by simp, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, h.periodic,
    h.lead_periodic, h.least, h.odd, h.blank, fun _ _ c => absurd rfl c,
    fun _ _ _ _ _ _ _ _ _ _ => by simp [cyclicSum]⟩, g⟩

end SkewExistenceAyb.Offsets
