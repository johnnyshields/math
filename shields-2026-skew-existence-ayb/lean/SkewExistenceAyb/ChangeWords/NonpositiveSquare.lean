/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.CyclicSquare
import SkewExistenceAyb.Algebra.CyclicProduct
import SkewExistenceAyb.Algebra.Age
import SkewExistenceAyb.EquationsLate.Drift

/-!
# The induction for `eq:nonpositive-square`

The induction in the grade of `sec:changes`, "The higher order at and before zero", for the grades
before the last square.

**The variables.**  Sites are read after division by `h`.  With `v ≡ μ` mod `h` and `r` the
residue of `H + μ` in `(0, h)`, the grade index is `w = (H + v - r) / h + 1`, so that the costs
`h j < H + v` are the `j < w`.  `n`, `q`, `p`, `P`, `H` are the paper's divided by `h`,
`c` is `⌊c / h⌋` and `ct` is `⌊(c - r) / h⌋ + 1`.  `C j x` is `Y_{n-x, x+j}` at the sites `h x`
and cost `h j`, and `W w` is `W^v`, fitted on `[-H - c, top w]`, `top w = min (n - 1) (n + ct - w)`.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset SkewExistenceAyb.EquationsLate

variable {K : Type*} [Field K]

/-- The last fitted site of the grade `w`. -/
def top (n ct w : ℕ) : ℤ := min ((n : ℤ) - 1) ((n : ℤ) + ct - w)

/-- The data of the induction: the sizes of `eq:higher-data`, the layers `C`, their probes `P`,
`P + p`, and `eq:nonpositive-square` (with its transpose) at the grades `1 ≤ w ≤ N`.

`land` is the fit of the nonzero partners of the paper, and `grades` restricts the grades to
those whose fitted range reaches `n - q`. -/
structure NonpositiveData (C W : ℕ → ℤ → K) (n q p P H c ct N : ℕ) : Prop where
  q_pos : 0 < q
  q_n : q ∣ n
  q_p : q ∣ p
  q_P : q ∣ P
  P_pos : 0 < P
  size : H + 2 * P + q ≤ p
  room : 2 * p + 2 * P + q ≤ n
  grades : N ≤ ct + q ∧ N ≤ H + ct + 1
  high : ∀ j x, H < j → C j x = 0
  low : ∀ (j : ℕ) (x : ℤ), C j x ≠ 0 → 0 < x + j
  skew : ∀ (j : ℕ) (x : ℤ), C j x = -C j (n - j - x)
  lead : ∀ x, C 0 x ≠ 0 → (q : ℤ) ∣ x
  anchor : C 0 P ≠ 0
  probe0 : C 0 (P + p : ℕ) = C 0 P
  probe : ∀ j, ¬q ∣ j → C j (P + p : ℕ) = C j P
  gen : (q : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ) {x : ℤ | 0 < x ∧ x < p ∧ C 0 x ≠ 0})
  gen_scaled : AddSubgroup.closure
    {z : ZMod (n / q) | ∃ i, i < n / q ∧ C 0 ((q * i : ℕ) : ℤ) ≠ 0 ∧ (i : ZMod (n / q)) = z} = ⊤
  land : ∀ w ≤ N, ∀ j < w, ∀ x y : ℤ, C j x ≠ 0 → x + y ≤ top n ct w → x + y + j ≤ n
  square : ∀ w, 1 ≤ w → w ≤ N → ∀ x y : ℤ, -(H : ℤ) - c ≤ x → x ≤ top n ct w →
    -(H : ℤ) - c ≤ y → y ≤ top n ct w → -(H : ℤ) - c ≤ x + y → x + y ≤ top n ct w →
    C 0 x * (W w y - W w (x + y)) + C 0 y * (W w x - W w (x + y))
      + ∑ j ∈ Ico 1 w, (C j x * (W (w - j) y - W (w - j) (x + y + j))
          + C j y * (W (w - j) x - W (w - j) (x + y + j))) = 0

namespace NonpositiveData

variable {C W : ℕ → ℤ → K} {n q p P H c ct N : ℕ}

/-- The positive layers of the row `x` on the cycle, at the grade `w`. -/
def R (C : ℕ → ℤ → K) (F : ℕ → ZMod q → K) (w : ℕ) (x : ℤ) (g : ZMod q) : K :=
  ∑ j ∈ Ico 1 w, C j x * (F (w - j) g - F (w - j) (g + ((x : ZMod q) + j)))

/-- All active shifts of the row `x` are periods, through the grade `w`. -/
def Settled (C : ℕ → ℤ → K) (F : ℕ → ZMod q → K) (w : ℕ) (x : ℤ) : Prop :=
  ∀ w' ≤ w, ∀ j, 0 < j → j < w' → C j x ≠ 0 → ∀ g : ZMod q,
    F (w' - j) (g + ((x : ZMod q) + j)) = F (w' - j) g

theorem Settled.R_eq_zero {F : ℕ → ZMod q → K} {w w' : ℕ} {x : ℤ} (s : Settled C F w x)
    (le : w' ≤ w) (g : ZMod q) : R C F w' x g = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [mem_Ico] at hj
  by_cases z : C j x = 0
  · rw [z, zero_mul]
  · rw [s w' le j (by omega) hj.2 z g, sub_self, mul_zero]

/-- **`lem:product` on a row**: if the positive layers of the row cancel at every grade, each
active shift is a period. -/
theorem settled_of_R [CharZero K] [NeZero q] {F : ℕ → ZMod q → K} {w : ℕ} {x : ℤ}
    (row : ∀ w' ≤ w, ∀ g, R C F w' x g = 0) : Settled C F w x := by
  intro w' le j j0 jw ne g
  have eqs : ∀ M ≤ w - 2, ∃ β : K, ∀ y : ZMod q, ∑ e ∈ antidiagonal M,
      C (1 + e.1) x * (F (e.2 + 1) (y + ((x : ZMod q) + (1 + e.1 : ℕ))) - F (e.2 + 1) y)
        = β := by
    intro M hM
    refine ⟨0, fun y => ?_⟩
    have h := row (M + 2) (by omega) y
    unfold R at h
    rw [sum_Ico_eq_sum_range, show M + 2 - 1 = M + 1 by omega] at h
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← neg_eq_zero, ← sum_neg_distrib, ← h]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show M + 2 - (1 + i) = M - i + 1 by omega]
    ring
  have key := mul_diff_eq_zero (fun a => C (1 + a) x) (fun a => (x : ZMod q) + (1 + a : ℕ))
    (fun b => F (b + 1)) (w - 2) eqs (a := j - 1) (b := w' - j - 1) (by omega) g
  simp only [show 1 + (j - 1) = j by omega, show w' - j - 1 + 1 = w' - j by omega] at key
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left ne)

theorem lead_zero (D : NonpositiveData C W n q p P H c ct N) {x : ℤ} (_h : x < q)
    (x0 : x ≤ 0 ∨ ¬(q : ℤ) ∣ x) : C 0 x = 0 := by
  by_contra ne
  have a := D.low 0 x ne
  have b := D.lead x ne
  rcases x0 with x0 | x0
  · omega
  · exact x0 b

theorem lead_off (D : NonpositiveData C W n q p P H c ct N) {x : ℤ} (x0 : ¬(q : ℤ) ∣ x) :
    C 0 x = 0 := by
  by_contra ne
  exact x0 (D.lead x ne)

/-- The positive layers of `eq:nonpositive-square` read on the cycle, the lower grades being
cyclic; at the landing `n` the two layers cancel. -/
theorem positive_eq (D : NonpositiveData C W n q p P H c ct N) {F : ℕ → ZMod q → K} {w : ℕ}
    (wN : w ≤ N)
    (per : ∀ w', 1 ≤ w' → w' < w → ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct w' → W w' z = F w' z)
    {x y : ℤ} (xl : -(H : ℤ) - c ≤ x) (xt : x ≤ top n ct w) (yl : -(H : ℤ) - c ≤ y)
    (yt : y ≤ top n ct w) (sl : -(H : ℤ) - c ≤ x + y) (st : x + y ≤ top n ct w) :
    ∑ j ∈ Ico 1 w, (C j x * (W (w - j) y - W (w - j) (x + y + j))
          + C j y * (W (w - j) x - W (w - j) (x + y + j)))
      = R C F w x y + R C F w y x := by
  unfold R
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  have mono : top n ct w ≤ top n ct (w - j) := by
    unfold top
    omega
  have px := per (w - j) (by omega) (by omega) x xl (xt.trans mono)
  have py := per (w - j) (by omega) (by omega) y yl (yt.trans mono)
  have cz : ((x + y + j : ℤ) : ZMod q) = (y : ZMod q) + ((x : ZMod q) + j) := by
    push_cast
    ring
  have cz' : (x : ZMod q) + ((y : ZMod q) + j) = (y : ZMod q) + ((x : ZMod q) + j) := by ring
  rw [px, py, cz', ← cz]
  by_cases za : C j x = 0 ∧ C j y = 0
  · rw [za.1, za.2]
    ring
  have le_n : x + y + j ≤ n := by
    rcases not_and_or.1 za with h | h
    · exact D.land w wN j hj.2 x y h st
    · have := D.land w wN j hj.2 y x h (by rwa [add_comm])
      omega
  rcases lt_or_eq_of_le le_n with lt' | eqn
  · have zt : x + y + j ≤ top n ct (w - j) := by
      unfold top at st ⊢
      omega
    rw [per (w - j) (by omega) (by omega) (x + y + j) (by omega) zt]
  · have sk : C j y = -C j x := by
      rw [D.skew j y, show (n : ℤ) - j - y = x by omega]
    rw [sk]
    ring

/-- The grade `w` is cyclic, given that the lower grades are. -/
theorem step [CharZero K] (D : NonpositiveData C W n q p P H c ct N) [NeZero q] {w : ℕ}
    (w1 : 1 ≤ w) (wN : w ≤ N) (F : ℕ → ZMod q → K)
    (per : ∀ w', 1 ≤ w' → w' < w → ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct w' →
      W w' z = F w' z) :
    ∃ Fw : ZMod q → K, ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct w → W w z = Fw z := by
  have q0 := D.q_pos
  have size := D.size
  have room := D.room
  have gr := D.grades
  have qP : q ≤ P := Nat.le_of_dvd D.P_pos D.q_P
  have qp : (q : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.q_p
  have cq : ∀ z : ℤ, (z : ZMod q) = 0 ↔ (q : ℤ) ∣ z := fun z =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have pz : ((p : ℤ) : ZMod q) = 0 := (cq _).2 qp
  have Pz : ((P : ℤ) : ZMod q) = 0 := (cq _).2 (Int.natCast_dvd_natCast.2 D.q_P)
  have nq : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  -- the fitted ranges
  have topn : top n ct w ≤ (n : ℤ) - 1 := min_le_left _ _
  have topq : (n : ℤ) - q ≤ top n ct w := by
    unfold top
    omega
  have topH : (n : ℤ) - H - 1 ≤ top n ct w := by
    unfold top
    omega
  have mono : ∀ w' ≤ w, top n ct w ≤ top n ct w' := fun w' h => by
    unfold top
    omega
  -- the square at a pair of fitted sites, on the cycle
  have E : ∀ w', 1 ≤ w' → w' ≤ w → (w' < w ∨ w' = w) → ∀ x y : ℤ, -(H : ℤ) - c ≤ x →
      x ≤ top n ct w → -(H : ℤ) - c ≤ y → y ≤ top n ct w → -(H : ℤ) - c ≤ x + y →
      x + y ≤ top n ct w →
      C 0 x * (W w' y - W w' (x + y)) + C 0 y * (W w' x - W w' (x + y))
        + (R C F w' x y + R C F w' y x) = 0 := by
    intro w' h1 h2 _ x y xl xt yl yt sl st
    have m := mono w' h2
    rw [← D.positive_eq (h2.trans wN) (fun a a1 a2 => per a a1 (by omega)) xl (xt.trans m) yl
      (yt.trans m) sl (st.trans m)]
    exact D.square w' h1 (h2.trans wN) x y xl (xt.trans m) yl (yt.trans m) sl (st.trans m)
  have R1 : ∀ x g, R C F 1 x g = 0 := fun x g => by
    simp [R]
  have R0 : ∀ x g, R C F 0 x g = 0 := fun x g => by
    simp [R]
  -- the small square
  have small : ∀ x : ℤ, 0 ≤ x → x < q → Settled C F w x := by
    have shifts := individual_shifts (G := ZMod q) (fun j g => C j (g.val : ℤ)) F
      (fun j => (j : ZMod q)) w (fun w' h2 x y _ => by
        rcases Nat.eq_zero_or_pos w' with h1 | h1
        · simp [h1]
        have vx := ZMod.val_lt x
        have vy := ZMod.val_lt y
        have h := E w' h1 h2 (by omega) x.val y.val (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [D.lead_zero (x := (x.val : ℤ)) (by omega) (by
            rcases Nat.eq_zero_or_pos x.val with z | z
            · left; omega
            · right
              intro d
              have := Int.le_of_dvd (by omega) d
              omega),
          D.lead_zero (x := (y.val : ℤ)) (by omega) (by
            rcases Nat.eq_zero_or_pos y.val with z | z
            · left; omega
            · right
              intro d
              have := Int.le_of_dvd (by omega) d
              omega), zero_mul, zero_mul, zero_add, zero_add] at h
        unfold R at h
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
        rw [← neg_eq_zero, ← h, ← sum_add_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [diffMatrix]
        rw [show y + x + (j : ZMod q) = y + (x + j) by ring,
          show x + y + (j : ZMod q) = x + (y + j) by ring]
        ring)
    intro x x0 xq w' h2 j j0 jw ne g
    have v : ((x : ZMod q).val : ℤ) = x := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt x0 xq]
    exact shifts w' h2 j j0 jw (x : ZMod q) (by rwa [v]) g
  -- the representatives of a class in `[s, s + q)`
  have repq : ∀ (s : ℤ) (g : ZMod q), ∃ y : ℤ, s ≤ y ∧ y < s + q ∧ (y : ZMod q) = g := by
    intro s g
    refine ⟨s + ((g - (s : ZMod q)).val : ℤ), by omega, ?_, ?_⟩
    · have := ZMod.val_lt (g - (s : ZMod q))
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  -- a row from a settled row
  have row : ∀ x y : ℤ, Settled C F w y → -(H : ℤ) - c ≤ x → x ≤ top n ct w →
      -(H : ℤ) - c ≤ y → y ≤ top n ct w → -(H : ℤ) - c ≤ x + y → x + y ≤ top n ct w →
      ∀ w', 1 ≤ w' → w' ≤ w →
      C 0 x * (W w' y - W w' (x + y)) + C 0 y * (W w' x - W w' (x + y))
        + R C F w' x y = 0 := by
    intro x y sy xl xt yl yt sl st w' h1 h2
    have h := E w' h1 h2 (by omega) x y xl xt yl yt sl st
    rwa [sy.R_eq_zero h2, add_zero] at h
  -- rows without leading coefficient
  have negative : ∀ x : ℤ, x < 0 → Settled C F w x := by
    intro x x0
    by_cases xH : -(H : ℤ) ≤ x
    swap
    · intro w' _ j _ _ ne
      refine absurd ?_ ne
      rcases lt_or_ge H j with h | h
      · exact D.high j x h
      · by_contra z
        have := D.low j x z
        omega
    refine settled_of_R fun w' h2 g => ?_
    rcases Nat.eq_zero_or_pos w' with h1 | h1
    · rw [h1, R0]
    obtain ⟨y, y0, y1, rfl⟩ := repq 0 g
    have h := row x y (small y y0 (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) w' h1 h2
    rwa [D.lead_zero (x := x) (by omega) (Or.inl (by omega)), zero_mul, zero_add,
      show C 0 y = 0 from D.lead_zero (by omega) (by
        rcases eq_or_lt_of_le y0 with z | z
        · left; omega
        · right
          intro d
          have := Int.le_of_dvd z d
          omega), zero_mul, zero_add] at h
  have low_row : ∀ y : ℤ, y < q → Settled C F w y := fun y yq => by
    by_cases y0 : y < 0
    · exact negative y y0
    · exact small y (by omega) yq
  have low_lead : ∀ y : ℤ, -(H : ℤ) ≤ y → y < -(H : ℤ) + q → C 0 y = 0 := fun y y0 y1 =>
    D.lead_zero (by omega) (by
      rcases le_or_gt y 0 with z | z
      · exact Or.inl z
      · right
        intro d
        have := Int.le_of_dvd z d
        omega)
  have inactive : ∀ x : ℤ, x ≤ (n : ℤ) - q → C 0 x = 0 → Settled C F w x := by
    intro x xn x0
    by_cases neg : x < 0
    · exact negative x neg
    refine settled_of_R fun w' h2 g => ?_
    rcases Nat.eq_zero_or_pos w' with h1 | h1
    · rw [h1, R0]
    obtain ⟨y, y0, y1, rfl⟩ := repq (-(H : ℤ)) g
    have h := row x y (low_row y (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) w' h1 h2
    rwa [x0, low_lead y y0 y1, zero_mul, zero_mul, zero_add, zero_add] at h
  have off_row : ∀ y : ℤ, y ≤ (n : ℤ) - q → ¬(q : ℤ) ∣ y → Settled C F w y := fun y yn yo =>
    inactive y yn (D.lead_off yo)
  -- the two probes
  have probeR : ∀ g, R C F w (P + p : ℕ) g = R C F w P g := by
    intro g
    refine sum_congr rfl fun j _ => ?_
    have e : (((P + p : ℕ) : ℤ) : ZMod q) = ((P : ℤ) : ZMod q) := by
      rw [Nat.cast_add, Int.cast_add, pz, add_zero]
    rw [e]
    by_cases qj : q ∣ j
    · have jz : (j : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 qj
      simp only [Pz, jz, add_zero, sub_self, mul_zero]
    · rw [D.probe j qj]
  have probes : ∀ y : ℤ, ¬(q : ℤ) ∣ y → -(H : ℤ) - c ≤ y → y ≤ top n ct w - P - p →
      W w (y + p) = W w y ∧ W w (y + P + p) = W w (y + P) := by
    intro y yo yl yt
    have ypo : ¬(q : ℤ) ∣ y + p := fun d => yo ((dvd_add_left qp).1 d)
    have s0 := off_row y (by omega) yo
    have s1 := off_row (y + p) (by omega) ypo
    have a := row P y s0 (by omega) (by omega) yl (by omega) (by omega) (by omega) w w1 le_rfl
    have b := row (P + p : ℕ) y s0 (by omega) (by omega) yl (by omega) (by omega) (by omega)
      w w1 le_rfl
    have d := row P (y + p) s1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) w w1 le_rfl
    rw [D.lead_off yo, zero_mul, add_zero] at a b
    rw [D.lead_off ypo, zero_mul, add_zero, Int.cast_add, pz, add_zero] at d
    rw [D.probe0, probeR, show ((P + p : ℕ) : ℤ) + y = y + P + p by push_cast; ring] at b
    rw [show (P : ℤ) + y = y + P by ring] at a
    rw [show (P : ℤ) + (y + p) = y + P + p by ring] at d
    constructor
    · refine mul_left_cancel₀ D.anchor ?_
      linear_combination d - b
    · refine mul_left_cancel₀ D.anchor ?_
      linear_combination a - b
  set V : ℤ → K := fun j => if (q : ℤ) ∣ j then 0 else W w j with hV
  have Vstep : ∀ j, -(H : ℤ) - c ≤ j → j + p ≤ top n ct w → V j = V (j + p) := by
    intro j jl jt
    have e : (q : ℤ) ∣ j + p ↔ (q : ℤ) ∣ j := dvd_add_left qp
    simp only [hV, e]
    split_ifs with h
    · rfl
    by_cases c1 : j ≤ top n ct w - P - p
    · exact (probes j h jl c1).1.symm
    · have o : ¬(q : ℤ) ∣ j - P := fun d => h (by
        have := dvd_add d (Int.natCast_dvd_natCast.2 D.q_P)
        rwa [sub_add_cancel] at this)
      have := (probes (j - P) o (by omega) (by omega)).2
      rwa [sub_add_cancel, eq_comm] at this
  have p0 : (0 : ℤ) < p := by omega
  obtain ⟨G0, ag0, per0⟩ := exists_periodic_of_steps (D := V) (lo := -(H : ℤ) - c)
    (hi := top n ct w) (P := p) (q := p) (T := ∅) p0 Vstep (fun _ h => h.elim)
    (AddSubgroup.subset_closure (Set.mem_insert _ _))
  -- a representative in one period
  have repp : ∀ z : ℤ, ∃ y k : ℤ, -(H : ℤ) - c ≤ y ∧ y < -(H : ℤ) - c + p ∧ z = y + k * p := by
    intro z
    have a := Int.emod_nonneg (z - (-(H : ℤ) - c)) p0.ne'
    have b := Int.emod_lt_of_pos (z - (-(H : ℤ) - c)) p0
    refine ⟨-(H : ℤ) - c + (z - (-(H : ℤ) - c)) % p, (z - (-(H : ℤ) - c)) / p, by omega,
      by omega, ?_⟩
    have := Int.emod_add_ediv_mul (z - (-(H : ℤ) - c)) p
    omega
  have G0per : ∀ y k : ℤ, G0 (y + k * p) = G0 y := fun y k => by
    have := per0.int_mul k y
    rwa [Int.cast_id] at this
  have small_top : -(H : ℤ) - c + p + p ≤ top n ct w := by omega
  have G0off : ∀ z : ℤ, (q : ℤ) ∣ z → G0 z = 0 := by
    intro z qz
    obtain ⟨y, k, y0, y1, e⟩ := repp z
    have qy : (q : ℤ) ∣ y := by
      rw [e] at qz
      exact (dvd_add_left (dvd_mul_of_dvd_right qp _)).1 qz
    rw [e, G0per, ← ag0 y y0 (by omega)]
    simp only [hV, qy, ite_true]
  -- the small active shifts
  have active : ∀ x : ℤ, 0 < x → x < p → C 0 x ≠ 0 → ∀ z, G0 (z + x) = G0 z := by
    intro x x0 xp ne z
    have qx : (q : ℤ) ∣ x := D.lead x ne
    have xz : (x : ZMod q) = 0 := (cq _).2 qx
    by_cases qz : (q : ℤ) ∣ z
    · rw [G0off _ (dvd_add qz qx), G0off _ qz]
    have one : ∀ z' : ℤ, ¬(q : ℤ) ∣ z' →
        C 0 x * (G0 z' - G0 (z' + x)) + R C F w x z' = 0 := by
      intro z' qz'
      obtain ⟨y, k, y0, y1, e⟩ := repp z'
      have qy : ¬(q : ℤ) ∣ y := fun d => qz' (by
        rw [e]
        exact dvd_add d (dvd_mul_of_dvd_right qp _))
      have h := row x y (off_row y (by omega) qy) (by omega) (by omega) y0 (by omega)
        (by omega) (by omega) w w1 le_rfl
      rw [D.lead_off qy, zero_mul, add_zero] at h
      have e1 : G0 z' = W w y := by
        rw [e, G0per, ← ag0 y y0 (by omega)]
        simp only [hV, ite_eq_right qy]
      have e2 : G0 (z' + x) = W w (x + y) := by
        rw [show z' + x = x + y + k * p by rw [e]; ring, G0per, ← ag0 (x + y) (by omega)
          (by omega)]
        have : ¬(q : ℤ) ∣ x + y := fun d => qy ((dvd_add_right qx).1 d)
        simp only [hV, ite_eq_right this]
      have e3 : (z' : ZMod q) = y := by
        rw [e, Int.cast_add, Int.cast_mul, pz, mul_zero, add_zero]
      rw [e1, e2, e3]
      exact h
    have tel : ∑ k ∈ range p, C 0 x * (G0 (z + k * x) - G0 (z + (k + 1 : ℕ) * x)) = 0 := by
      rw [← mul_sum, sum_range_sub' (fun k : ℕ => G0 (z + k * x)), Nat.cast_zero, zero_mul,
        add_zero, mul_comm (p : ℤ) x, G0per, sub_self, mul_zero]
    have each : ∀ k ∈ range p, C 0 x * (G0 (z + k * x) - G0 (z + (k + 1 : ℕ) * x))
        = -R C F w x z := by
      intro k _
      have o : ¬(q : ℤ) ∣ z + k * x := fun d =>
        qz ((dvd_add_left (dvd_mul_of_dvd_right qx _)).1 d)
      have h := one _ o
      have e : ((z + k * x : ℤ) : ZMod q) = z := by
        rw [Int.cast_add, Int.cast_mul, xz, mul_zero, add_zero]
      rw [e, show z + (k : ℤ) * x + x = z + (k + 1 : ℕ) * x by push_cast; ring] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [sum_congr rfl each, sum_const, card_range, nsmul_eq_mul, mul_neg, neg_eq_zero] at tel
    have R0' : R C F w x z = 0 :=
      (mul_eq_zero.1 tel).resolve_left (Nat.cast_ne_zero.2 (by omega))
    have h := one z qz
    rw [R0', add_zero] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ne)).symm
  have Vshift : ∀ τ : ℤ, (∀ z, G0 (z + τ) = G0 z) → ∀ j, -(H : ℤ) - c ≤ j → -(H : ℤ) - c ≤ j + τ →
      j ≤ top n ct w → j + τ ≤ top n ct w → V j = V (j + τ) := by
    intro τ h j a b d e
    rw [ag0 j a d, ag0 _ b e, h]
  obtain ⟨G, ag, Gper⟩ := exists_periodic_of_steps (D := V) (lo := -(H : ℤ) - c)
    (hi := top n ct w) (P := p) (q := q) (T := {x : ℤ | 0 < x ∧ x < p ∧ C 0 x ≠ 0}) p0 Vstep
    (fun τ ht => ⟨ht.1.le, by have := ht.2.1; omega, fun j jl jt =>
      Vshift τ (active τ ht.1 ht.2.1 ht.2.2) j jl (by have := ht.1; omega)
        (by have := ht.1; omega) jt⟩) D.gen
  have Gq : ∀ y k : ℤ, G (y + k * q) = G y := fun y k => by
    have := Gper.int_mul k y
    rwa [Int.cast_id] at this
  have offG : ∀ z : ℤ, ¬(q : ℤ) ∣ z → -(H : ℤ) - c ≤ z → z ≤ top n ct w → W w z = G z := by
    intro z qz a b
    rw [← ag z a b]
    simp only [hV, ite_eq_right qz]
  -- the active rows
  have leading : ∀ x : ℤ, x ≤ (n : ℤ) - q → Settled C F w x := by
    intro x xn
    by_cases x0 : C 0 x = 0
    · exact inactive x xn x0
    have qx : (q : ℤ) ∣ x := D.lead x x0
    have xz : (x : ZMod q) = 0 := (cq _).2 qx
    have xpos : 0 < x := by
      have := D.low 0 x x0
      omega
    refine settled_of_R fun w' h2 => ?_
    rcases Nat.eq_zero_or_pos w' with h1 | h1
    · intro g
      rw [h1, R0]
    have away : ∀ g : ZMod q, g ≠ 0 → R C F w' x g = 0 := by
      intro g g0
      obtain ⟨y, y0, y1, rfl⟩ := repq (-(H : ℤ)) g
      have qy : ¬(q : ℤ) ∣ y := fun d => g0 ((cq _).2 d)
      have qxy : ¬(q : ℤ) ∣ x + y := fun d => qy ((dvd_add_right qx).1 d)
      have h := row x y (off_row y (by omega) qy) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) w' h1 h2
      rw [D.lead_off qy, zero_mul, add_zero] at h
      have same : W w' y = W w' (x + y) := by
        have m := mono w' h2
        rcases lt_or_eq_of_le h2 with lt' | rfl
        · rw [per w' h1 lt' y (by omega) (by omega), per w' h1 lt' (x + y) (by omega) (by omega),
            Int.cast_add, xz, zero_add]
        · rw [offG y qy (by omega) (by omega), offG (x + y) qxy (by omega) (by omega)]
          have e : x + y = y + x / q * q := by
            rw [Int.ediv_mul_cancel qx, add_comm]
          rw [e, Gq]
      rwa [same, sub_self, mul_zero, zero_add] at h
    intro g
    by_cases g0 : g = 0
    swap
    · exact away g g0
    have total : ∑ g : ZMod q, R C F w' x g = 0 := by
      unfold R
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [← mul_sum, sum_sub_distrib]
      have := Equiv.sum_comp (Equiv.addRight ((x : ZMod q) + j)) (F (w' - j))
      simp only [Equiv.coe_addRight] at this
      rw [this, sub_self, mul_zero]
    rw [sum_eq_single (0 : ZMod q) (fun b _ b0 => away b b0)
      (fun h => absurd (mem_univ _) h)] at total
    rw [g0, total]
  -- the leading equation and `lem:age` on the multiples of `q`
  have pure : ∀ x y : ℤ, -(H : ℤ) - c ≤ x → x ≤ (n : ℤ) - q → -(H : ℤ) - c ≤ y →
      y ≤ (n : ℤ) - q → -(H : ℤ) - c ≤ x + y → x + y ≤ (n : ℤ) - q →
      C 0 x * (W w y - W w (x + y)) + C 0 y * (W w x - W w (x + y)) = 0 := by
    intro x y xl xn yl yn sl sn
    have h := row x y (leading y yn) xl (by omega) yl (by omega) sl (by omega) w w1 le_rfl
    rwa [(leading x xn).R_eq_zero le_rfl, add_zero] at h
  have nq3 : 3 * q ≤ n := by omega
  have qM : q * (n / q) = n := Nat.mul_div_cancel' D.q_n
  have M3 : 3 ≤ n / q := (Nat.le_div_iff_mul_le q0).2 nq3
  have fit : ∀ i : ℕ, i < n / q → ((q * i : ℕ) : ℤ) ≤ (n : ℤ) - q := by
    intro i hi
    have : q * (i + 1) ≤ q * (n / q) := Nat.mul_le_mul_left _ hi
    rw [qM, mul_add, mul_one] at this
    omega
  have C00 : C 0 0 = 0 := D.lead_zero (by omega) (Or.inl le_rfl)
  have age := age_eq_zero M3 (A := fun i => C 0 ((q * i : ℕ) : ℤ))
    (W := fun i => W w ((q * i : ℕ) : ℤ) - W w 0) (by simpa using C00) (by simp)
    (fun i _ iM ne => by
      have e : ((q * (n / q - i) : ℕ) : ℤ) = (n : ℤ) - (0 : ℕ) - ((q * i : ℕ) : ℤ) := by
        have h1 : q * (n / q - i) + q * i = n := by
          rw [← mul_add, Nat.sub_add_cancel iM.le, qM]
        omega
      change C 0 ((q * (n / q - i) : ℕ) : ℤ) ≠ 0
      rw [e]
      intro z
      exact ne (show C 0 ((q * i : ℕ) : ℤ) = 0 by rw [D.skew 0, z, neg_zero]))
    D.gen_scaled
    (fun i j ij => by
      have a := fit i (by omega)
      have b := fit j (by omega)
      have d := fit (i + j) ij
      have e : ((q * (i + j) : ℕ) : ℤ) = ((q * i : ℕ) : ℤ) + ((q * j : ℕ) : ℤ) := by
        rw [mul_add, Nat.cast_add]
      have h := pure ((q * i : ℕ) : ℤ) ((q * j : ℕ) : ℤ) (by omega) a (by omega) b (by omega)
        (by omega)
      rw [← e] at h
      linear_combination -h)
  have nonneg : ∀ z : ℤ, (q : ℤ) ∣ z → 0 ≤ z → z ≤ (n : ℤ) - 1 → W w z = W w 0 := by
    intro z qz z0 zn
    obtain ⟨t, rfl⟩ := qz
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_right z0 (by omega)
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le t0
    have iM : i < n / q := by
      refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
      rw [qM]
      have : ((q * i : ℕ) : ℤ) < n := by
        rw [Nat.cast_mul]
        omega
      exact_mod_cast this
    have := age i iM
    rw [sub_eq_zero, Nat.cast_mul] at this
    exact this
  have negq : ∀ k : ℕ, ∀ z : ℤ, -z ≤ k → (q : ℤ) ∣ z → -(H : ℤ) - c ≤ z → z ≤ 0 →
      W w z = W w 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z zk qz zl z0
      rcases eq_or_lt_of_le z0 with rfl | zneg
      · rfl
      have h := pure P z (by omega) (by omega) zl (by omega) (by omega) (by omega)
      rw [D.lead_zero (x := z) (by omega) (Or.inl z0), zero_mul, add_zero] at h
      have step : W w z = W w (P + z) :=
        sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D.anchor)
      have qPz : (q : ℤ) ∣ P + z := dvd_add (Int.natCast_dvd_natCast.2 D.q_P) qz
      have P0 := D.P_pos
      rw [step]
      rcases le_or_gt ((P : ℤ) + z) 0 with c1 | c1
      · exact ih (-(P + z)).toNat (by omega) _ (by omega) qPz (by omega) c1
      · exact nonneg _ qPz c1.le (by omega)
  refine ⟨fun g => if g = 0 then W w 0 else G (g.val : ℤ), fun z zl zt => ?_⟩
  by_cases qz : (q : ℤ) ∣ z
  · simp only [(cq z).2 qz, ite_true]
    rcases le_or_gt 0 z with z0 | z0
    · exact nonneg z qz z0 (zt.trans topn)
    · exact negq (-z).toNat z (by omega) qz zl z0.le
  · simp only [ite_eq_right (fun h => qz ((cq z).1 h))]
    rw [offG z qz zl zt]
    have e : z = ((z : ZMod q).val : ℤ) + z / q * q := by
      rw [ZMod.val_intCast]
      exact (Int.emod_add_ediv_mul z q).symm
    conv_lhs => rw [e]
    rw [Gq]

/-- **The induction for `eq:nonpositive-square`.**  Every grade `1 ≤ w ≤ N` is read on the cycle
`ZMod q` on its whole fitted range; in particular it is constant on the multiples of `q`.

**Differs from the paper's route.**  Once every row below `n - q` is settled, the multiples of `q`
are handled by `lem:age` on the whole range up to `n - q`, then by the step `P` on the negative
sites, instead of the walk through safe sites.  This uses `N ≤ ct + q`. -/
theorem cyclic [CharZero K] (D : NonpositiveData C W n q p P H c ct N) :
    ∀ w, 1 ≤ w → w ≤ N →
      ∃ F : ZMod q → K, ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct w → W w z = F z := by
  have : NeZero q := ⟨D.q_pos.ne'⟩
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro w1 wN
    have low : ∀ w', ∃ F : ZMod q → K, 1 ≤ w' → w' < w →
        ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct w' → W w' z = F z := by
      intro w'
      by_cases h : 1 ≤ w' ∧ w' < w
      · obtain ⟨F, hF⟩ := ih w' h.2 h.1 (by omega)
        exact ⟨F, fun _ _ => hF⟩
      · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
    choose F hF using low
    exact D.step w1 wN F hF

end NonpositiveData

end SkewExistenceAyb.ChangeWords
