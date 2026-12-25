/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagMeasured
import SkewExistenceAyb.EquationsEarly.TwoBox

/-!
# The equations of `lem:lag-slice` from the polarized arrays

`X` and `Y` are the normalized arrays: skew, satisfying `eq:polarized`, with `Y` of true lag `t`
and total `n`, and with no entry of `X` of total below `n + a` off the grid.  The lists are
`W^v_z = X_{n-z, z+a+v}` and the slices `T^α_i = Y_{n-i, i+t+α}`.

* `Arrays`: the inputs.
* `Arrays.cyclicSum_eq_zero`: the equation at `2n + a + t + s`, with the lists `W`.
* `Arrays.reduced_test`: at `H = t`, the equation at `2n + α` on `(x, n - p, n - q)`.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.EquationsEarly

variable {K : Type*} [Field K]

/-- An array entry at integer exponents, zero at a negative one. -/
def zEntry (X : ℕ → ℕ → K) (x z : ℤ) : K :=
  if 0 ≤ x ∧ 0 ≤ z then X x.toNat z.toNat else 0

/-- The list `W^v_z = X_{n-z, z+a+v}`. -/
def arrayList (X : ℕ → ℕ → K) (n : ℕ) (a : ℤ) (v : ℕ) (z : ℤ) : K :=
  zEntry X (n - z) (z + a + v)

/-- The old leading list `a_x = X_{m-x, x}` at `m = n - t`. -/
def arrayLead (X : ℕ → ℕ → K) (n t : ℕ) (x : ℤ) : K := zEntry X (n - t - x) x

theorem zEntry_skew {X : ℕ → ℕ → K} (skew : ∀ i j, X i j = -X j i) (x z : ℤ) :
    zEntry X x z = -zEntry X z x := by
  unfold zEntry
  by_cases c : 0 ≤ x ∧ 0 ≤ z
  · rw [ite_eq_left c, ite_eq_left c.symm]
    exact skew _ _
  · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]

theorem zEntry_nat (X : ℕ → ℕ → K) (x z : ℕ) : zEntry X x z = X x z := by
  simp [zEntry]

theorem zEntry_ne {X : ℕ → ℕ → K} {x z : ℤ} (ne : zEntry X x z ≠ 0) : 0 ≤ x ∧ 0 ≤ z := by
  by_contra c
  exact ne (ite_eq_right c)

/-- One half of a placement of `eq:polarized`: `∑_{r ≤ y} X_{x r} Y_{y-r, z}`. -/
def halfTerm (X Y : ℕ → ℕ → K) (x y z : ℕ) : K := ∑ r ∈ range (y + 1), X x r * Y (y - r) z

theorem polTerm_eq_halves {X Y : ℕ → ℕ → K} (xs : ∀ i j, X i j = -X j i)
    (ys : ∀ i j, Y i j = -Y j i) (x y z : ℕ) :
    polTerm X Y x y z = halfTerm X Y x y z + halfTerm X Y y x z := by
  unfold polTerm halfTerm
  refine congrArg₂ _ rfl (sum_congr rfl fun r _ => ?_)
  rw [xs r, ys z, neg_mul_neg]

/-- A sum over `r ≤ L` whose terms lie in the window `[c, c + s]`, read at `r = c + s - α`. -/
private theorem sum_window {L s : ℕ} {c : ℤ} (f g : ℕ → K)
    (low : ∀ r ≤ L, f r ≠ 0 → c ≤ r ∧ (r : ℤ) ≤ c + s)
    (val : ∀ α ≤ s, ∀ r ≤ L, (r : ℤ) = c + s - α → g α = f r)
    (supp : ∀ α ≤ s, g α ≠ 0 → 0 ≤ c + s - α ∧ c + s - α ≤ L) :
    ∑ r ∈ range (L + 1), f r = ∑ α ∈ range (s + 1), g α := by
  symm
  refine sum_bij_ne_zero (fun α _ _ => (c + s - α).toNat) (fun α hα ne => ?_)
    (fun α hα ne β hβ ne' e => ?_) (fun r hr ne => ?_) (fun α hα ne => ?_)
  · have := supp α (Nat.lt_succ_iff.1 (mem_range.1 hα)) ne
    exact mem_range.2 (by omega)
  · have := supp α (Nat.lt_succ_iff.1 (mem_range.1 hα)) ne
    have := supp β (Nat.lt_succ_iff.1 (mem_range.1 hβ)) ne'
    omega
  · have rL : r ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have w := low r rL ne
    have αs : (c + s - r).toNat ≤ s := by omega
    have e := val _ αs r rL (by omega)
    exact ⟨(c + s - r).toNat, mem_range.2 (by omega), by rwa [e], by omega⟩
  · have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    have := supp α αs ne
    exact val α αs _ (by omega) (by omega)

/-- The inputs of the equations: skew arrays satisfying `eq:polarized`, `Y` of total `n` and
true lag `t`, gridded on `b` below the lag, and `X` gridded on `b` below total `n + a`. -/
structure Arrays (d b t n N : ℕ) (a : ℤ) (X Y : ℕ → ℕ → K) : Prop where
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_row : ∀ j, X 0 j = 0
  polarized : ∀ x ≤ N, ∀ y ≤ N, ∀ z ≤ N,
    polTerm X Y x y z + polTerm X Y y z x + polTerm X Y z x y = 0
  d_pos : 0 < d
  d_b : d ∣ b
  b_pos : 0 < b
  b_t : b ∣ t
  b_le_t : b ≤ t
  b_n : b ∣ n
  a_gt : -(d : ℤ) < a
  a_lt : a < d
  fit : (n : ℤ) + max a 0 ≤ N
  Y_below : ∀ x y, x + y < n → Y x y = 0
  /-- The true lag. -/
  Y_lag : ∀ x y, x + y < n + t → y < t → Y x y = 0
  /-- Below the lag the first exponent is on `b`. -/
  Y_grid : ∀ x y, x + y < n + t → Y x y ≠ 0 → b ∣ x
  /-- Below total `n + a` both exponents are on `b`. -/
  X_old : ∀ x r : ℕ, (x : ℤ) + r < n + a → X x r ≠ 0 → b ∣ x ∧ b ∣ r

namespace Arrays

variable {d b t n N s : ℕ} {a : ℤ} {X Y : ℕ → ℕ → K}

theorem exponents (h : Arrays d b t n N a X Y) {i : ℤ} (hi : Admitted b n a i) :
    ((n : ℤ) - i).toNat ≤ N ∧ (((n : ℤ) - i).toNat : ℤ) = n - i ∧ -max a 0 ≤ i ∧ -(t : ℤ) < i := by
  have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
  have := h.b_le_t
  have := h.a_lt
  have := h.fit
  have := h.d_pos
  have := hi.2.1
  rcases hi.1 with c | c <;> omega

/-- No entry of `Y` below total `n + t` has the other exponent at an admitted position. -/
theorem Y_vanish (h : Arrays d b t n N a X Y) {i : ℤ} (hi : Admitted b n a i) {y : ℕ}
    (low : y + ((n : ℤ) - i).toNat < n + t) : Y y ((n : ℤ) - i).toNat = 0 := by
  have e := (h.exponents hi).2.1
  rw [h.Y_skew, neg_eq_zero]
  rcases hi.2.2 with off | zero
  · by_contra ne
    have g : (b : ℤ) ∣ (((n : ℤ) - i).toNat : ℤ) :=
      Int.natCast_dvd_natCast.2 (h.Y_grid _ _ (by omega) ne)
    rw [e] at g
    have := dvd_sub (Int.natCast_dvd_natCast.2 h.b_n) g
    rw [sub_sub_cancel] at this
    exact off this
  · exact h.Y_lag _ _ (by omega) (by omega)

/-- `X` vanishes at an admitted position below total `n + a`. -/
theorem X_vanish [CharZero K] (h : Arrays d b t n N a X Y) {i : ℤ} (hi : Admitted b n a i)
    {r : ℕ} (low : (r : ℤ) < i + a) : X ((n : ℤ) - i).toNat r = 0 := by
  have e := (h.exponents hi).2.1
  by_contra ne
  obtain ⟨g, gr⟩ := h.X_old _ r (by omega) ne
  have g' : (b : ℤ) ∣ (((n : ℤ) - i).toNat : ℤ) := Int.natCast_dvd_natCast.2 g
  rw [e] at g'
  have bi : (b : ℤ) ∣ i := by
    have := dvd_sub (Int.natCast_dvd_natCast.2 h.b_n) g'
    rwa [sub_sub_cancel] at this
  rcases hi.2.2 with off | zero
  · exact off bi
  · have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
    have := h.a_lt
    have r0 : r = 0 := Nat.eq_zero_of_dvd_of_lt gr (by omega)
    exact ne (by rw [r0, h.X_skew, h.X_row, neg_zero])

/-- The two halves carried by one `Y` exponent are the term of `eq:retained-shift`. -/
theorem half_main [CharZero K] (h : Arrays d b t n N a X Y) {i j k : ℤ}
    (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s) :
    halfTerm X Y ((n : ℤ) - j).toNat ((n : ℤ) - k).toNat ((n : ℤ) - i).toNat
      = -∑ α ∈ range (s + 1),
          zEntry Y (n - i) (i + t + α) * arrayList X n a (s - α) j := by
  obtain ⟨-, ei, -, ti⟩ := h.exponents hi
  obtain ⟨-, ej, -, -⟩ := h.exponents hj
  obtain ⟨-, ek, -, -⟩ := h.exponents hk
  rw [← sum_neg_distrib]
  unfold halfTerm
  refine sum_window (c := j + a) _ _ (fun r rL ne => ?_) (fun α αs r rL e => ?_)
    (fun α αs ne => ?_)
  · constructor
    · by_contra c
      exact ne (by rw [h.X_vanish hj (by omega), zero_mul])
    · by_contra c
      exact ne (by rw [h.Y_vanish hi (by omega), mul_zero])
  · have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
    have W : arrayList X n a (s - α) j = X ((n : ℤ) - j).toNat r := by
      unfold arrayList
      rw [← zEntry_nat X, ej, cast]
      congr 1
      omega
    have T : zEntry Y (n - i) (i + t + α)
        = -Y (((n : ℤ) - k).toNat - r) ((n : ℤ) - i).toNat := by
      have r' : ((((n : ℤ) - k).toNat - r : ℕ) : ℤ) = i + t + α := by omega
      rw [← r', ← ei, zEntry_nat, h.Y_skew, Int.toNat_natCast]
    rw [W, T]
    ring
  · have W := zEntry_ne (right_ne_zero_of_mul (neg_ne_zero.1 ne))
    have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
    have := W.2
    omega

/-- **The equation at `2n + a + t + s`** with the lists `W`, from `eq:polarized`. -/
theorem cyclicSum_eq_zero [CharZero K] (h : Arrays d b t n N a X Y) {i j k : ℤ}
    (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s) :
    cyclicSum (zEntry Y) (arrayList X n a) n t s i j k = 0 := by
  have pol := h.polarized _ (h.exponents hi).1 _ (h.exponents hj).1 _ (h.exponents hk).1
  simp only [polTerm_eq_halves h.X_skew h.Y_skew] at pol
  have A := h.half_main (s := s) hi hj hk sum
  have A' := h.half_main (s := s) hi hk hj (by linear_combination sum)
  have B := h.half_main (s := s) hj hk hi (by linear_combination sum)
  have B' := h.half_main (s := s) hj hi hk (by linear_combination sum)
  have C := h.half_main (s := s) hk hi hj (by linear_combination sum)
  have C' := h.half_main (s := s) hk hj hi (by linear_combination sum)
  have e : cyclicSum (zEntry Y) (arrayList X n a) n t s i j k
      = -(halfTerm X Y ((n : ℤ) - i).toNat ((n : ℤ) - j).toNat ((n : ℤ) - k).toNat
          + halfTerm X Y ((n : ℤ) - j).toNat ((n : ℤ) - i).toNat ((n : ℤ) - k).toNat
          + (halfTerm X Y ((n : ℤ) - j).toNat ((n : ℤ) - k).toNat ((n : ℤ) - i).toNat
            + halfTerm X Y ((n : ℤ) - k).toNat ((n : ℤ) - j).toNat ((n : ℤ) - i).toNat)
          + (halfTerm X Y ((n : ℤ) - k).toNat ((n : ℤ) - i).toNat ((n : ℤ) - j).toNat
            + halfTerm X Y ((n : ℤ) - i).toNat ((n : ℤ) - k).toNat ((n : ℤ) - j).toNat)) := by
    rw [A, A', B, B', C, C']
    unfold cyclicSum
    simp only [mul_add, sum_add_distrib]
    ring
  rw [e, pol, neg_zero]

/-! ## The reduced test at `H = t` -/

/-- The inputs of the reduced test beyond `Arrays`: the old leading layer of total `n - t`, on
`b`, and no entry of either array at a positive cost below `b`. -/
structure Tie (b t n : ℕ) (X Y : ℕ → ℕ → K) : Prop where
  X_below : ∀ x r, x + r + t < n → X x r = 0
  X_gap : ∀ x r, n < x + r + t → x + r + t < n + b → X x r = 0
  X_grid : ∀ x r, x + r + t = n → X x r ≠ 0 → b ∣ r
  Y_gap : ∀ x y, n < x + y → x + y < n + b → Y x y = 0

/-- A nonzero value of the old leading list is at a positive multiple of `b`. -/
theorem lead_active [CharZero K] (h : Arrays d b t n N a X Y) (tie : Tie b t n X Y) {x : ℤ}
    (ne : arrayLead X n t x ≠ 0) : (b : ℤ) ∣ x ∧ (b : ℤ) ≤ x ∧ x ≤ (n : ℤ) - t := by
  obtain ⟨x1, x0⟩ := zEntry_ne ne
  have xn : x.toNat + ((n : ℤ) - t - x).toNat + t = n := by omega
  have e : arrayLead X n t x = X ((n : ℤ) - t - x).toNat x.toNat := by
    unfold arrayLead zEntry
    rw [ite_eq_left ⟨x1, x0⟩]
  rw [e] at ne
  have g := tie.X_grid _ _ (by omega) ne
  have bx : (b : ℤ) ∣ x := by
    have := Int.natCast_dvd_natCast.2 g
    rwa [Int.toNat_of_nonneg x0] at this
  have x0' : x ≠ 0 := by
    intro c
    refine ne ?_
    rw [c, Int.toNat_zero, h.X_skew, h.X_row, neg_zero]
  exact ⟨bx, Int.le_of_dvd (by omega) bx, by omega⟩

/-- The half with `Y` exponent off the old position and the lead exponent in the first place. -/
theorem half_lead [CharZero K] (h : Arrays d b t n N a X Y) (tie : Tie b t n X Y)
    {α x : ℕ} (αb : α + d ≤ b) {p q : ℤ} (hp : Admitted b n a p) (hq : Admitted b n a q)
    (sum : p + q = (x : ℤ) - α) (xn : x + t ≤ n) :
    halfTerm X Y x ((n : ℤ) - p).toNat ((n : ℤ) - q).toNat
      = arrayLead X n t x * zEntry Y (n - q) (q + t + α) := by
  obtain ⟨-, ep, pa, -⟩ := h.exponents hp
  obtain ⟨-, eq', -, tq⟩ := h.exponents hq
  have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
  have bt := h.b_le_t
  have al := h.a_lt
  have d0 := h.d_pos
  have aq : -max a 0 ≤ q := (h.exponents hq).2.2.1
  have pt : p ≤ (t : ℤ) + x := by omega
  have r0 : n - t - x ≤ ((n : ℤ) - p).toNat := by omega
  unfold halfTerm
  rw [sum_eq_single_of_mem (n - t - x) (mem_range.2 (by omega))]
  · have e1 : arrayLead X n t x = -X x (n - t - x) := by
      unfold arrayLead
      rw [zEntry_skew h.X_skew, ← zEntry_nat X]
      congr 2
      omega
    have e2 : zEntry Y (n - q) (q + t + α)
        = -Y (((n : ℤ) - p).toNat - (n - t - x)) ((n : ℤ) - q).toNat := by
      have r' : ((((n : ℤ) - p).toNat - (n - t - x) : ℕ) : ℤ) = q + t + α := by omega
      rw [← r', ← eq', zEntry_nat, h.Y_skew, Int.toNat_natCast]
    rw [e1, e2, neg_mul_neg]
  intro r hr ne
  rw [mem_range] at hr
  by_cases c1 : x + r + t < n
  · rw [tie.X_below x r c1, zero_mul]
  by_cases c2 : ((n : ℤ) - p).toNat - r + ((n : ℤ) - q).toNat < n + t
  · rw [h.Y_vanish hq c2, mul_zero]
  rw [tie.X_gap x r (by omega) (by omega), zero_mul]

/-- The half with the lead exponent in the free place vanishes. -/
theorem half_zero [CharZero K] (h : Arrays d b t n N a X Y) {α x : ℕ} (αb : α + d ≤ b)
    {p q : ℤ} (hp : Admitted b n a p) (hq : Admitted b n a q) (sum : p + q = (x : ℤ) - α) :
    halfTerm X Y ((n : ℤ) - p).toNat x ((n : ℤ) - q).toNat = 0 := by
  have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
  have bt := h.b_le_t
  have ag := h.a_gt
  refine sum_eq_zero fun r hr => ?_
  rw [mem_range] at hr
  by_cases c1 : (r : ℤ) < p + a
  · rw [h.X_vanish hp c1, zero_mul]
  have := (h.exponents hq).2.1
  rw [h.Y_vanish hq (by omega), mul_zero]

/-- The half with the lead exponent carried by `Y`: only the visible layer of `Y` survives. -/
theorem half_visible [CharZero K] (h : Arrays d b t n N a X Y) (tie : Tie b t n X Y)
    {α x : ℕ} (αb : α + d ≤ b) {p q : ℤ} (hp : Admitted b n a p) (hq : Admitted b n a q)
    (sum : p + q = (x : ℤ) - α) (xn : x + t ≤ n) :
    halfTerm X Y ((n : ℤ) - p).toNat ((n : ℤ) - q).toNat x
      = if a ≤ α then arrayList X n a ((α : ℤ) - a).toNat p * zEntry Y (n - x) x else 0 := by
  obtain ⟨-, ep, pa, -⟩ := h.exponents hp
  obtain ⟨-, eq', qa, -⟩ := h.exponents hq
  have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
  have bt := h.b_le_t
  have ag := h.a_gt
  have al := h.a_lt
  have t0 : 0 < t := lt_of_lt_of_le h.b_pos h.b_le_t
  have only : ∀ r ∈ range (((n : ℤ) - q).toNat + 1),
      X ((n : ℤ) - p).toNat r * Y (((n : ℤ) - q).toNat - r) x ≠ 0 →
        (r : ℤ) = p + α ∧ a ≤ α := by
    intro r hr ne
    rw [mem_range] at hr
    have c1 : p + a ≤ r := by
      by_contra c
      exact ne (by rw [h.X_vanish hp (by omega), zero_mul])
    have c2 : n ≤ ((n : ℤ) - q).toNat - r + x := by
      by_contra c
      exact ne (by rw [h.Y_below _ _ (by omega), mul_zero])
    have c3 : ((n : ℤ) - q).toNat - r + x = n := by
      by_contra c
      exact ne (by rw [tie.Y_gap _ _ (by omega) (by omega), mul_zero])
    omega
  unfold halfTerm
  split_ifs with aα
  swap
  · refine sum_eq_zero fun r hr => ?_
    by_contra ne
    exact aα (only r hr ne).2
  have pα : 0 ≤ p + α := by
    rcases hp.1 with c | c <;> omega
  have cast : ((((α : ℤ) - a).toNat : ℕ) : ℤ) = α - a := Int.toNat_of_nonneg (by omega)
  have r0 : (p + α).toNat < ((n : ℤ) - q).toNat + 1 := by omega
  rw [sum_eq_single_of_mem (p + α).toNat (mem_range.2 r0)]
  · have e1 : arrayList X n a ((α : ℤ) - a).toNat p = X ((n : ℤ) - p).toNat (p + α).toNat := by
      unfold arrayList
      rw [← zEntry_nat X, ep, cast, Int.toNat_of_nonneg pα]
      congr 1
      ring
    have e2 : zEntry Y (n - x) x = Y (((n : ℤ) - q).toNat - (p + α).toNat) x := by
      have r' : ((((n : ℤ) - q).toNat - (p + α).toNat : ℕ) : ℤ) = n - x := by omega
      rw [← r', zEntry_nat]
    rw [e1, e2]
  intro r hr ne
  by_contra c
  have := (only r hr c).1
  exact ne (by omega)

/-- **The reduced test**: the equation at `2n + α` on `(x, n - p, n - q)`. -/
theorem reduced_test [CharZero K] (h : Arrays d b t n N a X Y) (tie : Tie b t n X Y)
    {α : ℕ} (αb : α + d ≤ b) {x p q : ℤ} (ne : arrayLead X n t x ≠ 0)
    (hp : Admitted b n a p) (hq : Admitted b n a q) (sum : p + q = x - α) :
    arrayLead X n t x * (zEntry Y (n - p) (p + t + α) + zEntry Y (n - q) (q + t + α))
      + (if a ≤ α then zEntry Y (n - x) x
          * (arrayList X n a ((α : ℤ) - a).toNat p + arrayList X n a ((α : ℤ) - a).toNat q)
        else 0) = 0 := by
  obtain ⟨-, bx, xle⟩ := h.lead_active tie ne
  have b0 := h.b_pos
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  have xn : y + t ≤ n := by omega
  have yN : y ≤ N := by
    have := h.fit
    have := le_max_right a 0
    omega
  have pol := h.polarized _ yN _ (h.exponents hp).1 _ (h.exponents hq).1
  simp only [polTerm_eq_halves h.X_skew h.Y_skew] at pol
  have sum' : q + p = (y : ℤ) - α := by rw [add_comm]; exact sum
  rw [h.half_lead tie αb hp hq sum xn, h.half_zero αb hp hq sum,
    h.half_visible tie αb hp hq sum xn, h.half_visible tie αb hq hp sum' xn,
    h.half_zero αb hq hp sum', h.half_lead tie αb hq hp sum' xn] at pol
  split_ifs at pol ⊢ <;> linear_combination pol

end Arrays

end SkewExistenceAyb.Offsets
