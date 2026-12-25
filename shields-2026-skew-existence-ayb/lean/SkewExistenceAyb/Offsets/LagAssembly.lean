/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagArrays
import SkewExistenceAyb.Offsets.LagPairedFrom
import SkewExistenceAyb.History.Equation

/-!
# `lem:lag-slice` from the polarized arrays

The equation at `2n + a + t + s` comes from `eq:polarized` (`Arrays.cyclicSum_eq_zero`), and at
each cost `s` the lists are replaced by their measured cycles in one of three ways: they are
whole (the tie), `H = t` (`eq:paired-lag-error`), or `H > t` (`eq:reflected-landing`).  The
lists are compared with their cycles only at positions which fit, `z + a + v < n + max a 0`.

* `Replaced`: the three ways, with their inputs.
* `Arrays.measured`: together they give `Measured`.
* `Arrays.lag_slice`: **`lem:lag-slice`**.
* `arrays_of_facts`: the array inputs from the normalized arrays of two words.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.Classification

variable {K : Type*} [Field K]

/-- The inputs replacing the lists `W` by the cycles `F` at cost `s`. -/
inductive Replaced (d b t n s : ℕ) (a : ℤ) (X Y : ℕ → ℕ → K) (F : ℕ → ℤ → K) : Prop
  /-- The lists agree with their cycles on the admitted positions. -/
  | whole (lists : ∀ v ≤ s, ∀ i, Admitted b n a i → i + a + v < n + max a 0 →
    arrayList X n a v i = F v i)
  /-- `H = t`: the lists differ by `eq:paired-lag-error`. -/
  | paired (tie : Arrays.Tie b t n X Y) (c : K)
      (whole : ∀ v : ℕ, v ≤ s ∨ a + v ≤ s → ∀ z, Admitted b n a z → z + a + v < n + max a 0 →
        z ≠ 0 →
        arrayLead X n t (n - t - z - a - v) = 0 → arrayList X n a v z = F v z)
      (at_zero : ∀ v ≤ s, arrayList X n a v 0 = F v 0)
      (grade_zero : ∀ z, Admitted b n a z → z + a < n + max a 0 → arrayList X n a 0 z = F 0 z)
      (nonpositive : ∀ v ≤ s, a + v ≤ 0 → ∀ z, Admitted b n a z → z + a + v < n + max a 0 →
        arrayList X n a v z = F v z)
      (lagError : ∀ v ≤ s, 0 < v → 0 < a + v → ∀ x, arrayLead X n t x ≠ 0 →
        arrayList X n a v (t + x) - arrayList X n a v 0
          = -(arrayLead X n t x * zEntry Y (n - x) (x + t + (a + v).toNat)) / c)
  /-- `H > t`: the lists differ only where the mirrored position is on `p`
  (`eq:reflected-landing`), and `Y` has period `p` there. -/
  | reflected (p : ℕ)
      (landing : ∀ v ≤ s, ∀ k, Admitted b n a k → k + a + v < n + max a 0 →
        arrayList X n a v k ≠ F v k →
        (p : ℤ) ∣ a + v + k)
      (step : ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i → Admitted b n a i' →
        i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
          zEntry Y (n - i') (i' + t + α)
          = zEntry Y (n - (n - t - α - i)) ((n - t - α - i) + t + α))

namespace Arrays

variable {d b t n N s : ℕ} {a : ℤ} {X Y : ℕ → ℕ → K} {F : ℕ → ℤ → K}

/-- The equation at `2n + a + t + s` with the cycles. -/
theorem cyclic_eq [CharZero K] (h : Arrays d b t n N a X Y) (sb : s + d ≤ b)
    (periodic : ∀ v x, F v (x + b) = F v x) (odd : ∀ v x, F v x = -F v (-a - v - x))
    (post : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x →
      x < t + b → zEntry Y x y = 0)
    (rep : Replaced d b t n s a X Y F) {i j k : ℤ}
    (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s) :
    cyclicSum (zEntry Y) F n t s i j k = 0 := by
  have eq := h.cyclicSum_eq_zero hi hj hk sum
  have d0 := h.d_pos
  have db : d ≤ b := Nat.le_of_dvd h.b_pos h.d_b
  have al := h.a_lt
  have bt := h.b_le_t
  have am := le_max_left a 0
  have am0 := le_max_right a 0
  -- the lists, taken to be the cycles where the position does not fit
  set W : ℕ → ℤ → K := fun v z =>
    if z + a + v < n + max a 0 then arrayList X n a v z else F v z with hW
  have inW : ∀ (v : ℕ) (z : ℤ), z + a + v < n + max a 0 → W v z = arrayList X n a v z :=
    fun v z c => ite_eq_left c
  have outW : ∀ (v : ℕ) (z : ℤ), ¬z + a + v < n + max a 0 → W v z = F v z :=
    fun v z c => ite_eq_right c
  have WF : ∀ (v : ℕ) (z : ℤ), (z + a + v < n + max a 0 → arrayList X n a v z = F v z) →
      W v z = F v z := by
    intro v z g
    by_cases c : z + a + v < n + max a 0
    · rw [inW v z c, g c]
    · exact outW v z c
  -- the positions of the triple fit
  have low : ∀ u : ℤ, Admitted b n a u → -u ≤ max a 0 := by
    intro u hu
    rcases hu.1 with c | c <;> omega
  have fit : ∀ x y z : ℤ, x + y + z = (n : ℤ) - a - t - s → Admitted b n a x →
      Admitted b n a y → ∀ α ≤ s, z + a + ((s - α : ℕ) : ℤ) < n + max a 0 := by
    intro x y z e hx hy α αs
    have := low x hx
    have := low y hy
    rcases le_total a 0 with c | c
    · rw [max_eq_right c] at *
      omega
    · rw [max_eq_left c] at *
      omega
  have eqW : cyclicSum (zEntry Y) W n t s i j k = 0 := by
    rw [← eq]
    unfold cyclicSum
    have fk := fit i j k sum hi hj
    have fi := fit j k i (by linear_combination sum) hj hk
    have fj := fit k i j (by linear_combination sum) hk hi
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
    · refine sum_congr rfl fun α hα => ?_
      have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
      rw [inW _ _ (by first | exact fi α αs | exact fj α αs | exact fk α αs),
        inW _ _ (by first | exact fi α αs | exact fj α αs | exact fk α αs)]
  rcases rep with ⟨lists⟩ | ⟨tie, c, whole, at_zero, grade_zero, nonpositive, lagError⟩ |
    ⟨p, landing, step⟩
  · exact cyclic_of_whole (fun v vs z hz => WF v z (lists v vs z hz)) hi hj hk eqW
  · have lead_odd : ∀ x, arrayLead X n t (n - t - x) = -arrayLead X n t x := by
      intro x
      unfold arrayLead
      rw [zEntry_skew h.X_skew, sub_sub_cancel]
    have active : ∀ x, arrayLead X n t x ≠ 0 → (b : ℤ) ∣ x ∧ (s : ℤ) < x := by
      intro x ne
      obtain ⟨bx, le, -⟩ := h.lead_active tie ne
      exact ⟨bx, by omega⟩
    -- an active position is at least `b` from either end
    have ends : ∀ x, arrayLead X n t x ≠ 0 → (b : ℤ) ≤ x ∧ x + b ≤ (n : ℤ) - t := by
      intro x ne
      have := (h.lead_active tie ne).2.1
      have := (h.lead_active tie (x := n - t - x) (by rw [lead_odd]; exact neg_ne_zero.2 ne)).2.1
      omega
    refine cyclic_of_paired (c := c) (lead := arrayLead X n t) (W := W) ?_ hi hj hk sum eqW
    refine pairedError_of_tests (g := fun x => -zEntry Y (n - x) x) h.b_n h.b_t (by omega)
      lead_odd active (fun v vs => ?_) (fun z hz => ?_) (fun v vs av z hz => ?_)
      (zEntry_skew h.Y_skew) (fun α αs => post α (by omega)) periodic odd
      (fun v vs z hz z0 ln => ?_) (fun v vs z ln => ?_) (fun v vs v0 av x ln => ?_)
      (fun α αs x ln p q ap aq e side => ?_)
    · exact WF v 0 fun _ => at_zero v vs
    · exact WF 0 z fun c' => grade_zero z hz (by rwa [Nat.cast_zero, add_zero] at c')
    · exact WF v z (nonpositive v vs av z hz)
    · exact WF v z fun c' => whole v (Or.inl vs) z hz c' z0 ln
    · have := ends _ ln
      have e1 : z + a + v < n + max a 0 := by omega
      have e2 : (n : ℤ) - a - v - z + a + v < n + max a 0 := by
        have := low
        omega
      rw [inW _ _ e1, inW _ _ e2]
      unfold arrayList
      rw [zEntry_skew h.X_skew]
      congr 2 <;> ring
    · have := ends x ln
      rw [inW _ _ (show (t : ℤ) + x + a + v < n + max a 0 by omega),
        inW _ _ (show (0 : ℤ) + a + v < n + max a 0 by omega)]
      exact lagError v vs v0 av x ln
    · have test := h.reduced_test tie (α := α) (by omega) ln ap aq e
      by_cases aα : a ≤ α
      swap
      · rw [ite_eq_right aα] at test ⊢
        rwa [add_zero] at test
      rw [ite_eq_left aα] at test ⊢
      have cast : ((((α : ℤ) - a).toNat : ℕ) : ℤ) = α - a := Int.toNat_of_nonneg (by omega)
      have same : ∀ u w : ℤ, Admitted b n a u → Admitted b n a w → u + w = x - α →
          ((α : ℤ) ≤ a ∨ u ≠ 0 ∧ w ≠ 0) →
          arrayList X n a ((α : ℤ) - a).toNat u = F ((α : ℤ) - a).toNat u := by
        intro u w au aw uw side'
        have := ends x ln
        have := low w aw
        have ufit : u + a + (((α : ℤ) - a).toNat : ℕ) < n + max a 0 := by
          rw [cast]; omega
        rcases side' with lo | ⟨u0, w0⟩
        · have e0 : ((α : ℤ) - a).toNat = 0 := by omega
          rw [e0] at ufit ⊢
          exact grade_zero u au (by rwa [Nat.cast_zero, add_zero] at ufit)
        refine whole _ (Or.inr (by omega)) u au ufit u0 ?_
        rw [show (n : ℤ) - t - u - a - (((α : ℤ) - a).toNat : ℕ) = n - t - (x - w) by
          rw [cast]; linear_combination -uw, lead_odd, neg_eq_zero]
        by_contra ne
        have := dvd_sub (active x ln).1 (active _ ne).1
        rw [sub_sub_cancel] at this
        rcases aw.2.2 with off | zero
        · exact off this
        · exact w0 zero
      rw [same p q ap aq e side, same q p aq ap (by rw [add_comm]; exact e)
        (side.imp_right And.symm)] at test
      linear_combination test
  · refine cyclic_of_reflected (zEntry_skew h.Y_skew) (fun v vs z hz ne => ?_) step hi hj hk sum
      eqW
    by_cases c : z + a + v < n + max a 0
    · exact landing v vs z hz c (by rwa [inW _ _ c] at ne)
    · exact absurd (outW _ _ c) ne

/-- **The assembly**: the arrays, the measured cycles `F_v`, the post rows below `b`, and at
each cost one of the three replacements give the inputs of `lem:lag-slice`. -/
theorem measured [CharZero K] (h : Arrays d b t n N a X Y) (room : t + 4 * b ≤ n)
    (lag : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t →
      zEntry Y x y = 0)
    (post : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x →
      x < t + b → zEntry Y x y = 0)
    (periodic : ∀ v x, F v (x + b) = F v x) (lead_periodic : ∀ x, F 0 (x + d) = F 0 x)
    (least : ∀ p : ℤ, (∀ x, F 0 (x + p) = F 0 x) → (d : ℤ) ∣ p)
    (odd : ∀ v x, F v x = -F v (-a - v - x)) (blank : ∀ x, 0 ≤ x → x ≤ -a → F 0 x = 0)
    (zero : ∀ i : ℤ, ¬(b : ℤ) ∣ i → zEntry Y (n - i) (i + t) ≠ 0 → (d : ℤ) ∣ i)
    (rep : ∀ s : ℕ, 0 < s → s + d ≤ b → Replaced d b t n s a X Y F) :
    Measured d b t n a (zEntry Y) F :=
  ⟨h.d_pos, h.d_b, h.b_pos, h.b_t, h.b_le_t, h.b_n, room, h.a_gt, h.a_lt,
    zEntry_skew h.Y_skew, lag, post, periodic, lead_periodic, least, odd, blank, zero,
    fun s s0 sb _ _ _ sum hi hj hk =>
      h.cyclic_eq sb periodic odd post (rep s s0 sb) hi hj hk sum⟩

/-- **`lem:lag-slice`** from the arrays: at the step `b` reached by the growth, both exponents of
every nonzero coefficient of the slice of cost zero are on `b`. -/
theorem lag_slice [CharZero K] (h : Arrays d b t n N a X Y) (room : t + 4 * b ≤ n)
    (lag : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t →
      zEntry Y x y = 0)
    (post : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x →
      x < t + b → zEntry Y x y = 0)
    (periodic : ∀ v x, F v (x + b) = F v x) (lead_periodic : ∀ x, F 0 (x + d) = F 0 x)
    (least : ∀ p : ℤ, (∀ x, F 0 (x + p) = F 0 x) → (d : ℤ) ∣ p)
    (odd : ∀ v x, F v x = -F v (-a - v - x)) (blank : ∀ x, 0 ≤ x → x ≤ -a → F 0 x = 0)
    (zero : ∀ i : ℤ, ¬(b : ℤ) ∣ i → zEntry Y (n - i) (i + t) ≠ 0 → (d : ℤ) ∣ i)
    (rep : ∀ s : ℕ, 0 < s → s + d ≤ b → Replaced d b t n s a X Y F)
    (g : LagData.Grows F a d b b) {i : ℤ} (ne : zEntry Y (n - i) (i + t) ≠ 0) :
    (b : ℤ) ∣ (n : ℤ) - i ∧ (b : ℤ) ∣ i + t :=
  (h.measured room lag post periodic lead_periodic least odd blank zero rep).lag_slice g ne

end Arrays

/-- **The inputs from the normalized arrays**: skewness, `eq:polarized`, the zero row and the
total of `Y` come from `ArrayFacts`; the grids, the lag and the range are hypotheses. -/
theorem arrays_of_facts {d b t n N m : ℕ} {a : ℤ} {X₀ X Y : ℕ → ℕ → HField}
    (H : History.ArrayFacts N m n X₀ X Y) (d_pos : 0 < d) (d_b : d ∣ b) (b_pos : 0 < b)
    (b_t : b ∣ t) (b_le_t : b ≤ t) (b_n : b ∣ n) (a_gt : -(d : ℤ) < a) (a_lt : a < d)
    (fit : (n : ℤ) + max a 0 ≤ N) (Y_lag : ∀ x y, x + y < n + t → y < t → Y x y = 0)
    (Y_grid : ∀ x y, x + y < n + t → Y x y ≠ 0 → b ∣ x)
    (X_old : ∀ x r : ℕ, (x : ℤ) + r < n + a → X x r ≠ 0 → b ∣ x ∧ b ∣ r) :
    Arrays d b t n N a X Y :=
  ⟨H.X_skew, H.Y_skew, H.X_row, H.polarized, d_pos, d_b, b_pos, b_t, b_le_t, b_n, a_gt, a_lt,
    fit, H.Y_below, Y_lag, Y_grid, X_old⟩

/-! ## An instance -/

/-- An array carrying the leading list of least period `4` at total `65` and a cycle of least
period `8` at total `66`. -/
def lagX (x r : ℕ) : ℚ :=
  if x ≠ 0 ∧ r ≠ 0 then
    if x + r = 65 then lagList 0 (64 - x) else if x + r = 66 then lagCycle (64 - x) else 0
  else 0

theorem lagX_skew (i j : ℕ) : lagX i j = -lagX j i := by
  have lead : ∀ x : ℤ, lagList 0 x = -lagList 0 (-1 - x) := by
    intro x
    unfold lagList
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with c | c | c | c
    · rw [show (-1 - x) % 4 = 3 by omega, c]; norm_num
    · rw [show (-1 - x) % 4 = 2 by omega, c]; norm_num
    · rw [show (-1 - x) % 4 = 1 by omega, c]; norm_num
    · rw [show (-1 - x) % 4 = 0 by omega, c]; norm_num
  have cyc : ∀ x : ℤ, lagCycle x = -lagCycle (-2 - x) := by
    intro x
    unfold lagCycle
    have : x % 8 = 0 ∨ x % 8 = 6 ∨ (x % 8 ≠ 0 ∧ x % 8 ≠ 6) := by omega
    rcases this with c | c | ⟨c1, c2⟩
    · rw [show (-2 - x) % 8 = 6 by omega, c]; norm_num
    · rw [show (-2 - x) % 8 = 0 by omega, c]; norm_num
    · have e1 : (-2 - x) % 8 ≠ 0 := by omega
      have e2 : (-2 - x) % 8 ≠ 6 := by omega
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right e1, ite_eq_right e2, neg_zero]
  unfold lagX
  by_cases c : i ≠ 0 ∧ j ≠ 0
  swap
  · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]
  rw [ite_eq_left c, ite_eq_left c.symm, add_comm j i]
  split_ifs with h1 h2
  · rw [lead (64 - i), show (-1 - (64 - (i : ℤ))) = 64 - j + 4 * (-16) by omega, lagList_per]
  · rw [cyc (64 - i)]
    congr 1
    have e : (-2 - (64 - (i : ℤ))) % 8 = (64 - (j : ℤ)) % 8 := by omega
    unfold lagCycle
    rw [e]
  · rw [neg_zero]

/-- **Non-vacuity of `Arrays.lag_slice`** in the whole case: `d = 4`, `b = 8`, `t = 16`,
`n = 64`, `a = 1`, a nonzero `X`, `Y = 0`, and a growth from `4` to `8`. -/
theorem arrays_lag_slice_witness :
    ∃ F : ℕ → ℤ → ℚ, Arrays 4 8 16 64 65 1 lagX (fun _ _ => 0) ∧
      (∀ s : ℕ, 0 < s → s + 4 ≤ 8 → Replaced 4 8 16 64 s 1 lagX (fun _ _ => 0) F) ∧
      Measured 4 8 16 64 1 (zEntry (fun _ _ => (0 : ℚ))) F ∧ LagData.Grows F 1 4 8 8 ∧
      F 0 0 ≠ 0 := by
  set F : ℕ → ℤ → ℚ := fun v x =>
    if v = 0 then lagList 0 x else if v = 1 then lagCycle x else 0 with hF
  have z : ∀ x y : ℤ, zEntry (fun _ _ => (0 : ℚ)) x y = 0 := fun x y => ite_self 0
  have A : Arrays 4 8 16 64 65 1 lagX (fun _ _ => 0) := by
    refine ⟨lagX_skew, fun _ _ => by simp, fun j => by simp [lagX],
      fun _ _ _ _ _ _ => by simp [EquationsEarly.polTerm], by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ c => absurd rfl c, fun x r low c => ?_⟩
    refine absurd ?_ c
    unfold lagX
    rw [ite_eq_right (show x + r ≠ 65 by omega), ite_eq_right (show x + r ≠ 66 by omega),
      ite_self]
  have rep : ∀ s : ℕ, 0 < s → s + 4 ≤ 8 →
      Replaced 4 8 16 64 s 1 lagX (fun _ _ => 0) F := by
    intro s _ sb
    refine .whole fun v vs i hi _ => ?_
    have i0 : 0 ≤ i := by
      rcases hi.1 with c | c
      · rw [max_eq_left (show (0 : ℤ) ≤ 1 by norm_num)] at c
        omega
      · omega
    have i64 := hi.2.1
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    have e : arrayList lagX 64 1 v k = lagX (64 - k) (k + 1 + v) := by
      unfold arrayList
      rw [← zEntry_nat lagX]
      congr 1
      omega
    have nz : 64 - k ≠ 0 ∧ k + 1 + v ≠ 0 := by omega
    have pos : (64 : ℤ) - ((64 - k : ℕ) : ℤ) = k := by omega
    rw [e]
    unfold lagX
    rw [ite_eq_left nz, pos]
    simp only [hF]
    by_cases v0 : v = 0
    · rw [ite_eq_left (show 64 - k + (k + 1 + v) = 65 by omega), ite_eq_left v0]
    rw [ite_eq_right (show 64 - k + (k + 1 + v) ≠ 65 by omega), ite_eq_right v0]
    by_cases v1 : v = 1
    · rw [ite_eq_left (show 64 - k + (k + 1 + v) = 66 by omega), ite_eq_left v1]
    rw [ite_eq_right (show 64 - k + (k + 1 + v) ≠ 66 by omega), ite_eq_right v1]
  have base := lagData_witness.1
  have cyc_per : ∀ x, lagCycle (x + 8) = lagCycle x := fun x => by
    unfold lagCycle
    rw [Int.add_emod_right]
  have cyc_odd : ∀ v x, F v x = -F v (-1 - v - x) := by
    intro v x
    simp only [hF]
    split_ifs with v0 v1
    · subst v0
      exact base.odd 0 x
    · subst v1
      unfold lagCycle
      push_cast
      have : x % 8 = 0 ∨ x % 8 = 6 ∨ (x % 8 ≠ 0 ∧ x % 8 ≠ 6) := by omega
      rcases this with c | c | ⟨c1, c2⟩
      · rw [show (-2 - x) % 8 = 6 by omega, c]; norm_num
      · rw [show (-2 - x) % 8 = 0 by omega, c]; norm_num
      · have e1 : (-2 - x) % 8 ≠ 0 := by omega
        have e2 : (-2 - x) % 8 ≠ 6 := by omega
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right e1, ite_eq_right e2, neg_zero]
    · simp
  have periodic : ∀ v x, F v (x + ((8 : ℕ) : ℤ)) = F v x := by
    intro v x
    simp only [hF]
    split_ifs
    · exact base.periodic 0 x
    · exact cyc_per x
    · rfl
  refine ⟨F, A, rep, A.measured (by norm_num) (fun _ _ _ _ _ _ => z _ _)
    (fun _ _ _ _ _ _ _ => z _ _) periodic base.lead_periodic base.least cyc_odd
    (fun _ _ _ => by omega) (fun _ _ c => absurd (z _ _) c) rep, ?_, by norm_num [hF, lagList]⟩
  refine .step .base (by norm_num) dvd_rfl fun I _ pres => ?_
  have := pres 1 one_pos (by norm_num) 0 (by norm_num)
  simp only [hF, one_ne_zero, ite_false, ite_true, zero_add] at this
  unfold lagCycle at this
  push_cast
  split_ifs at this <;> first | omega | norm_num at this

end SkewExistenceAyb.Offsets
