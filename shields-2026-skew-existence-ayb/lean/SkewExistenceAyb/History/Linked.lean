/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# `subsec:cutoff-selection`: the linked equations on the regular lists

`A j y = A_{a+j, y}` are the direct scores `a + j`, `0 ≤ j ≤ W`, with `a + W = R`, and `V v` is the
table `V_v` on `[H + v, B]`, `H = H₀`.  From `eq:cutoff-sum` on its ranges every table has period
`P`, and every term of every equation vanishes on the whole `P`-cycle of its partner
(`linked_lists`).

The frequency step is `lem:product`.  The rest is the count of the starts which fit: a periodic
function of zero sum over a period vanishes if it vanishes at all but one point of the period.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- A periodic function with zero sum over a period which vanishes at `p - 1` consecutive points
vanishes. -/
theorem eq_zero_of_periodic_window (f : ℤ → K) (p : ℕ) (p0 : 0 < p)
    (per : Function.Periodic f (p : ℤ)) (sum : ∀ x, ∑ m ∈ range p, f (x + m) = 0) (lo : ℤ)
    (zero : ∀ i, lo ≤ i → i < lo + p - 1 → f i = 0) : ∀ x, f x = 0 := by
  have last : f (lo + p - 1) = 0 := by
    have h := sum lo
    rw [sum_eq_single (p - 1) (fun m hm hne => ?_) (fun h => absurd (mem_range.2 (by omega)) h)]
      at h
    · rwa [show lo + ((p - 1 : ℕ) : ℤ) = lo + p - 1 by omega] at h
    · have := mem_range.1 hm
      exact zero _ (by omega) (by omega)
  intro x
  have p0' : (0 : ℤ) < p := by exact_mod_cast p0
  have m0 := Int.emod_nonneg (x - lo) p0'.ne'
  have m1 := Int.emod_lt_of_pos (x - lo) p0'
  have e : f x = f (lo + (x - lo) % p) := by
    have h := per.int_mul ((x - lo) / p) (lo + (x - lo) % p)
    rw [Int.cast_id] at h
    rw [← h]
    congr 1
    have := Int.emod_add_mul_ediv (x - lo) p
    linear_combination -this
  rw [e]
  rcases eq_or_lt_of_le (show (x - lo) % p ≤ p - 1 by omega) with h | h
  · rw [h, show lo + ((p : ℤ) - 1) = lo + p - 1 by ring, last]
  · exact zero _ (by omega) (by omega)

omit [Field K] [CharZero K] in
/-- A function with step `p` on `[lo, hi]`, an interval containing a period, is the restriction of
a periodic function. -/
theorem exists_periodic_extension (f : ℤ → K) (p : ℕ) (p0 : 0 < p) (lo hi : ℤ)
    (step : ∀ i, lo + p ≤ i → i ≤ hi → f i = f (i - p)) :
    ∃ g : ℤ → K, Function.Periodic g (p : ℤ) ∧ ∀ i, lo ≤ i → i ≤ hi → g i = f i := by
  have p0' : (0 : ℤ) < p := by exact_mod_cast p0
  refine ⟨fun x => f (lo + (x - lo) % p), fun x => ?_, fun i il ih => ?_⟩
  · change f (lo + (x + p - lo) % p) = f (lo + (x - lo) % p)
    rw [show x + p - lo = x - lo + p by ring, Int.add_emod_right]
  have back : ∀ n : ℕ, ∀ j, j = lo + (i - lo) % p + p * n → j ≤ hi →
      f j = f (lo + (i - lo) % p) := by
    intro n
    induction n with
    | zero => intro j e _; rw [e, Nat.cast_zero, mul_zero, add_zero]
    | succ n ih' =>
      intro j e jh
      have m0 := Int.emod_nonneg (i - lo) p0'.ne'
      have nn : (0 : ℤ) ≤ (p : ℤ) * n := by positivity
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at e
      rw [step j (by omega) jh]
      exact ih' _ (by omega) (by omega)
  have d0 : 0 ≤ (i - lo) / p := Int.ediv_nonneg (by omega) p0'.le
  refine (back ((i - lo) / p).toNat i ?_ ih).symm
  rw [Int.toNat_of_nonneg d0]
  have := Int.emod_add_mul_ediv (i - lo) p
  linear_combination -this

/-- The hypotheses of the linked equations on the regular lists. -/
structure LinkedLists (a q P R W : ℕ) (H B l : ℤ) (A : ℕ → ℕ → K) (V : ℕ → ℤ → K) : Prop where
  P_pos : 0 < P
  q_pos : 0 < q
  P_dvd : P ∣ q
  large : 2 * q + P ≤ a
  total : a + W = R
  H_lo : -1 ≤ H
  H_hi : H ≤ 1
  B_le : B ≤ l + 1
  /-- The initial length is at least `R - 1`. -/
  length : (R : ℤ) - 1 ≤ B - H + 1
  /-- A multiplier sits at a proper site of its score. -/
  sites : ∀ j y, A j y ≠ 0 → 0 < y ∧ y < a + j
  /-- The mirror of a small site of a later score. -/
  mirror : ∀ j y, 0 < j → y ≤ P → A j y ≠ 0 → A j (a + j - y) ≠ 0
  /-- The anchor. -/
  anchor : A 0 (a - q) ≠ 0
  anchor_only : ∀ j, 0 < j → ¬P ∣ j → A j (a - q) = 0
  /-- The leading sites repeat with `q`. -/
  repeats : ∀ y, 0 < y → y < q → A 0 y ≠ 0 → A 0 (y + q) ≠ 0
  /-- The leading shifts and `q` give the period `P`. -/
  generate : ∀ f : ℤ → K, Function.Periodic f (q : ℤ) →
    (∀ y, q ≤ y → A 0 y ≠ 0 → Function.Periodic f ((a : ℤ) - y)) → Function.Periodic f (P : ℤ)
  /-- `eq:cutoff-sum` on its ranges. -/
  equation : ∀ w ≤ W, ∀ y, 0 < y → y < a + w → ∀ i : ℤ, 0 ≤ i → (a : ℤ) + w + H - y ≤ i →
    i ≤ B → i ≤ (a : ℤ) + w + l - y →
    ∑ j ∈ range (w + 1), A j y * (V (w - j) i - V (w - j) (i + y - a - j)) = 0

/-- The `P`-periodic extension of the table `v`. -/
def tableExt (V : ℕ → ℤ → K) (H : ℤ) (P v : ℕ) (x : ℤ) : K := V v (H + v + (x - (H + v)) % P)

omit [Field K] [CharZero K] in
theorem tableExt_periodic (V : ℕ → ℤ → K) (H : ℤ) (P v : ℕ) :
    Function.Periodic (tableExt V H P v) (P : ℤ) := fun x => by
  unfold tableExt
  rw [show x + P - (H + v) = x - (H + v) + P by ring, Int.add_emod_right]

private theorem linked_step {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : LinkedLists a q P R W H B l A V) (w : ℕ) (wW : w ≤ W)
    (ih : ∀ v < w, (∀ i, H + v ≤ i → i ≤ B → tableExt V H P v i = V v i) ∧
      ∀ j ≤ v, ∀ y x, A j y * (tableExt V H P (v - j) x
        - tableExt V H P (v - j) (x + y - a - j)) = 0) :
    (∀ i, H + w ≤ i → i ≤ B → tableExt V H P w i = V w i) ∧
      ∀ j ≤ w, ∀ y x, A j y * (tableExt V H P (w - j) x
        - tableExt V H P (w - j) (x + y - a - j)) = 0 := by
  have P0 := h.P_pos
  have q0 := h.q_pos
  have large := h.large
  have total := h.total
  have H0 := h.H_lo
  have H1 := h.H_hi
  have Bl := h.B_le
  have len := h.length
  have Pq : P ≤ q := Nat.le_of_dvd q0 h.P_dvd
  obtain ⟨Vt, hVt⟩ : ∃ Vt, Vt = tableExt V H P := ⟨_, rfl⟩
  have VtP : ∀ v, Function.Periodic (Vt v) (P : ℤ) := fun v => hVt ▸ tableExt_periodic V H P v
  have agreeV : ∀ v < w, ∀ i, H + v ≤ i → i ≤ B → Vt v i = V v i := fun v vw => hVt ▸ (ih v vw).1
  have terms : ∀ v < w, ∀ j ≤ v, ∀ y x, A j y * (Vt (v - j) x - Vt (v - j) (x + y - a - j)) = 0 :=
    fun v vw => hVt ▸ (ih v vw).2
  have lead0 : ∀ v < w, ∀ y x, A 0 y * (Vt v x - Vt v (x + y - a)) = 0 := fun v vw y x => by
    have e := terms v vw 0 (Nat.zero_le _) y x
    rwa [Nat.sub_zero, Nat.cast_zero, sub_zero] at e
  rw [← hVt]
  set T : ℕ → ℤ → K := fun y x =>
    ∑ j ∈ Ico 1 (w + 1), A j y * (Vt (w - j) x - Vt (w - j) (x + y - a - j)) with hT
  have TP : ∀ y, Function.Periodic (T y) (P : ℤ) := fun y x => by
    refine sum_congr rfl fun j hj => ?_
    have := mem_Ico.1 hj
    have per := (VtP (w - j))
    rw [show x + P + y - a - j = x + y - a - j + P by ring, per, per]
  -- the equation with the earlier tables in the later terms
  have eqn : ∀ y, 0 < y → y < a + w → ∀ i : ℤ, (a : ℤ) + w + H - y ≤ i → i ≤ B →
      A 0 y * (V w i - V w (i + y - a)) + T y i = 0 := by
    intro y y0 yw i il iB
    have e := h.equation w wW y y0 yw i (by omega) il iB (by omega)
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_zero, Nat.cast_zero,
      sub_zero, zero_add] at e
    refine Eq.trans (congrArg _ (sum_congr rfl fun j hj => ?_)) e
    have jw := mem_Ico.1 hj
    by_cases z : A j y = 0
    · rw [z, zero_mul, zero_mul]
    obtain ⟨-, yj⟩ := h.sites j y z
    have agree := agreeV (w - j) (by omega)
    rw [agree i (by omega) iB, agree (i + y - a - j) (by omega) (by omega)]
  -- the anchor
  have anchorT : ∀ x, T (a - q) x = 0 := fun x => by
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ico.1 hj
    by_cases jP : P ∣ j
    · have per := (VtP (w - j))
      have dvd : (P : ℤ) ∣ (q : ℤ) + j :=
        Int.dvd_add (Int.natCast_dvd_natCast.2 h.P_dvd) (Int.natCast_dvd_natCast.2 jP)
      obtain ⟨m, hm⟩ := dvd
      have e := per.sub_int_mul_eq (x := x) m
      rw [Int.cast_id] at e
      rw [show x + ((a - q : ℕ) : ℤ) - a - j = x - m * P by
        rw [Nat.cast_sub (by omega)]; linear_combination -hm, e, sub_self, mul_zero]
    · rw [h.anchor_only j (by omega) jP, zero_mul]
  have qstep : ∀ i, H + w + q ≤ i → i ≤ B → V w i = V w (i - q) := by
    intro i il iB
    have cast : ((a - q : ℕ) : ℤ) = a - q := Nat.cast_sub (by omega)
    have e := eqn (a - q) (by omega) (by omega) i (by omega) iB
    rw [anchorT, add_zero, show i + ((a - q : ℕ) : ℤ) - a = i - q by omega] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left h.anchor)
  obtain ⟨U, Uq, Uv⟩ := exists_periodic_extension (V w) q q0 (H + w) B qstep
  -- the equation on the cycle
  have eqU : ∀ y, 0 < y → y < a + w → ∀ i : ℤ, (a : ℤ) + w + H - y ≤ i → i ≤ B →
      A 0 y * (U i - U (i + y - a)) + T y i = 0 := by
    intro y y0 yw i il iB
    by_cases z : A 0 y = 0
    · have e := eqn y y0 yw i il iB
      rw [z, zero_mul] at e ⊢
      exact e
    obtain ⟨-, ya⟩ := h.sites 0 y z
    rw [Uv i (by omega) iB, Uv (i + y - a) (by omega) (by omega)]
    exact eqn y y0 yw i il iB
  -- earlier tables have the leading shifts
  have earlier : ∀ y, A 0 y ≠ 0 → Function.Periodic (T y) ((a : ℤ) - y) := by
    intro y ay x
    refine sum_congr rfl fun j hj => ?_
    have := mem_Ico.1 hj
    have per : Function.Periodic (Vt (w - j)) ((a : ℤ) - y) := fun z => by
      have e := (mul_eq_zero.1 (lead0 (w - j) (by omega) y
        (z + ((a : ℤ) - y)))).resolve_left ay
      rw [show z + ((a : ℤ) - y) + y - a = z by ring] at e
      exact sub_eq_zero.1 e
    rw [show x + ((a : ℤ) - y) + y - a - j = x + y - a - j + ((a : ℤ) - y) by ring, per, per]
  have Tsum : ∀ y (p : ℕ), (∀ j ∈ Ico 1 (w + 1), A j y ≠ 0 →
      Function.Periodic (Vt (w - j)) (p : ℤ)) → ∀ x, ∑ m ∈ range p, T y (x + m) = 0 := by
    intro y p per x
    simp only [hT]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum]
    by_cases z : A j y = 0
    · rw [z, zero_mul]
    have shift : ∀ c : ℤ, ∑ m ∈ range p, Vt (w - j) (x + m + c)
        = ∑ m ∈ range p, Vt (w - j) (x + m) := by
      intro c
      have one : ∀ t : ℤ, ∑ m ∈ range p, Vt (w - j) (t + 1 + m)
          = ∑ m ∈ range p, Vt (w - j) (t + m) := by
        intro t
        have l := sum_range_succ' (fun m : ℕ => Vt (w - j) (t + m)) p
        have r := sum_range_succ (fun m : ℕ => Vt (w - j) (t + m)) p
        rw [r, Nat.cast_zero, add_zero, per j hj z t] at l
        refine (sum_congr rfl fun m _ => ?_).trans (add_right_cancel l).symm
        rw [Nat.cast_add, Nat.cast_one]
        ring_nf
      have all : ∀ c : ℤ, ∑ m ∈ range p, Vt (w - j) (x + c + m)
          = ∑ m ∈ range p, Vt (w - j) (x + m) := by
        intro c
        induction c using Int.induction_on with
        | zero => rw [add_zero]
        | succ n ihn => rw [← add_assoc, one, ihn]
        | pred n ihn =>
          rw [← ihn, ← one (x + (-n - 1))]
          refine sum_congr rfl fun m _ => ?_
          ring_nf
      rw [← all c]
      exact sum_congr rfl fun m _ => by ring_nf
    rw [sum_sub_distrib,
      sum_congr rfl (fun m _ => by
        rw [show x + m + y - a - j = x + m + ((y : ℤ) - a - j) by ring] :
        ∀ m ∈ range p, Vt (w - j) (x + m + y - a - j)
          = Vt (w - j) (x + m + ((y : ℤ) - a - j))),
      shift, sub_self, mul_zero]
  -- `eqn` holds at `y - 1` consecutive starts at least
  have starts : ∀ y : ℕ, y < a + w → (a : ℤ) + w + H - y + y - 1 ≤ B + 1 := by
    intro y _
    omega
  -- the leading sites from `q` on
  have big : ∀ y, q ≤ y → A 0 y ≠ 0 →
      (∀ x, T y x = 0) ∧ Function.Periodic U ((a : ℤ) - y) := by
    intro y qy ay
    obtain ⟨-, ya⟩ := h.sites 0 y ay
    have ya' : y < a := by simpa using ya
    set F : ℤ → K := fun x => A 0 y * (U x - U (x + y - a)) + T y x with hF
    have Fq : Function.Periodic F (q : ℤ) := fun x => by
      obtain ⟨m, hm⟩ := h.P_dvd
      have Tq := (TP y).nat_mul m x
      rw [show (m : ℤ) * P = q by rw [hm]; push_cast; ring] at Tq
      simp only [hF]
      rw [show x + q + y - a = x + y - a + q by ring, Uq, Uq, Tq]
    have Fsum : ∀ x, ∑ m ∈ range q, F (x + m) = 0 := fun x => by
      simp only [hF]
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      have Us : ∑ m ∈ range q, U (x + m + y - a) = ∑ m ∈ range q, U (x + m) := by
        have one : ∀ c : ℤ, ∑ m ∈ range q, U (x + c + m) = ∑ m ∈ range q, U (x + m) := by
          have s1 : ∀ t : ℤ, ∑ m ∈ range q, U (t + 1 + m) = ∑ m ∈ range q, U (t + m) := by
            intro t
            have l := sum_range_succ' (fun m : ℕ => U (t + m)) q
            have r := sum_range_succ (fun m : ℕ => U (t + m)) q
            rw [r, Nat.cast_zero, add_zero, Uq t] at l
            refine (sum_congr rfl fun m _ => ?_).trans (add_right_cancel l).symm
            rw [Nat.cast_add, Nat.cast_one]
            ring_nf
          intro c
          induction c using Int.induction_on with
          | zero => rw [add_zero]
          | succ n ihn => rw [← add_assoc, s1, ihn]
          | pred n ihn =>
            rw [← ihn, ← s1 (x + (-n - 1))]
            refine sum_congr rfl fun m _ => ?_
            ring_nf
        rw [← one ((y : ℤ) - a)]
        exact sum_congr rfl fun m _ => by ring_nf
      rw [Us, sub_self, mul_zero, zero_add]
      refine Tsum y q (fun j hj _ => ?_) x
      have := mem_Ico.1 hj
      obtain ⟨m, hm⟩ := h.P_dvd
      have per := (VtP (w - j)).nat_mul m
      rwa [show (m : ℤ) * P = q by rw [hm]; push_cast; ring] at per
    have F0 := eq_zero_of_periodic_window F q q0 Fq Fsum ((a : ℤ) + w + H - y)
      fun i il iu => eqU y (by omega) (by omega) i il (by omega)
    have T0 : ∀ x, T y x = 0 := fun x => by
      have Tc := earlier y ay
      have tel : ∀ n : ℕ, A 0 y * (U (x + n * ((a : ℤ) - y)) - U (x - ((a : ℤ) - y)
          )) + (n + 1 : ℕ) * T y x = 0 := by
        intro n
        have at_ : ∀ m : ℕ, A 0 y * (U (x + m * ((a : ℤ) - y))
            - U (x + m * ((a : ℤ) - y) - ((a : ℤ) - y))) + T y x = 0 := by
          intro m
          have e := F0 (x + m * ((a : ℤ) - y))
          simp only [hF] at e
          rwa [Tc.nat_mul m x, show x + m * ((a : ℤ) - y) + y - a
            = x + m * ((a : ℤ) - y) - ((a : ℤ) - y) by ring] at e
        induction n with
        | zero =>
          have e := at_ 0
          rw [Nat.cast_zero, zero_mul, add_zero] at e
          rw [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
          exact e
        | succ n ihn =>
          have e := at_ (n + 1)
          rw [show x + ((n + 1 : ℕ) : ℤ) * ((a : ℤ) - y) - ((a : ℤ) - y)
            = x + n * ((a : ℤ) - y) by push_cast; ring] at e
          push_cast at e ihn ⊢
          linear_combination e + ihn
      have e := tel (q - 1)
      have back : U (x + ((q - 1 : ℕ) : ℤ) * ((a : ℤ) - y)) = U (x - ((a : ℤ) - y)) := by
        have p := Uq.int_mul ((a : ℤ) - y) (x - ((a : ℤ) - y))
        rw [Int.cast_id] at p
        rw [← p]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        ring
      rw [back, sub_self, mul_zero, zero_add, show q - 1 + 1 = q by omega] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 q0.ne')
    refine ⟨T0, fun x => ?_⟩
    have e := F0 (x + ((a : ℤ) - y))
    simp only [hF] at e
    rw [T0, add_zero, show x + ((a : ℤ) - y) + y - a = x by ring] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ay)
  have UP : Function.Periodic U (P : ℤ) := h.generate U Uq fun y qy ay => (big y qy ay).2
  -- the leading term at every other site
  have lead : ∀ y x, A 0 y * (U x - U (x + y - a)) = 0 := by
    intro y x
    by_cases z : A 0 y = 0
    · rw [z, zero_mul]
    obtain ⟨y0, ya⟩ := h.sites 0 y z
    have per : Function.Periodic U ((a : ℤ) - y) := by
      by_cases qy : q ≤ y
      · exact (big y qy z).2
      have p := (big (y + q) (by omega) (h.repeats y y0 (by omega) z)).2
      have := p.add_period Uq
      rwa [show (a : ℤ) - ((y + q : ℕ) : ℤ) + q = a - y by push_cast; ring] at this
    have e := per (x + y - a)
    rw [show x + y - a + ((a : ℤ) - y) = x by ring] at e
    rw [e, sub_self, mul_zero]
  have Tzero_of : ∀ y, 0 < y → y < a + w → ∀ i : ℤ, (a : ℤ) + w + H - y ≤ i → i ≤ B →
      T y i = 0 := by
    intro y y0 yw i il iB
    have e := eqU y y0 yw i il iB
    rwa [lead, zero_add] at e
  have large_site : ∀ y, P < y → y < a + w → ∀ x, T y x = 0 := by
    intro y Py yw
    by_cases c : q ≤ y ∧ A 0 y ≠ 0
    · exact (big y c.1 c.2).1
    refine eq_zero_of_periodic_window (T y) P P0 (TP y) (fun x => ?_) ((a : ℤ) + w + H - y)
      fun i il iu => Tzero_of y (by omega) yw i il (by omega)
    exact Tsum y P (fun j hj _ => by
      have := mem_Ico.1 hj
      exact (VtP (w - j))) x
  -- products separate at a site whose later sum vanishes
  have separate : ∀ y, (∀ x, T y x = 0) → ∀ j, 0 < j → j ≤ w → ∀ x,
      A j y * (Vt (w - j) x - Vt (w - j) (x + y - a - j)) = 0 := by
    intro y Ty j j0 jw x
    have : NeZero P := ⟨P0.ne'⟩
    have red : ∀ v < w, ∀ z : ℤ, Vt v (((z : ZMod P)).val : ℤ) = Vt v z := by
      intro v _ z
      have p := (VtP v).sub_int_mul_eq (x := z) (z / P)
      rw [Int.cast_id] at p
      rw [ZMod.val_intCast, ← p, Int.emod_def, mul_comm]
    set c : ℕ → K := fun j => if j = 0 then 0 else A j y with hc
    set s : ℕ → ZMod P := fun j => (((y : ℤ) - a - j : ℤ) : ZMod P) with hs
    set F : ℕ → ZMod P → K := fun v z => if v < w then Vt v (z.val : ℤ) else 0 with hF
    have term : ∀ j v, v < w → ∀ z : ℤ, F v ((z : ZMod P) + s j) - F v (z : ZMod P)
        = Vt v (z + y - a - j) - Vt v z := by
      intro j v vw z
      simp only [hF, hs, ite_eq_left vw]
      rw [← Int.cast_add, red v vw, red v vw, show z + ((y : ℤ) - a - j) = z + y - a - j by ring]
    have key := mul_diff_eq_zero c s F w (fun n nw => ⟨0, fun z => ?_⟩) (a := j) (b := w - j)
      (by omega) ((x : ℤ) : ZMod P)
    · rw [term j (w - j) (by omega), hc] at key
      simp only [ite_eq_right (show j ≠ 0 by omega)] at key
      linear_combination -key
    obtain ⟨z', rfl⟩ := ZMod.intCast_surjective z
    rcases eq_or_lt_of_le nw with rfl | nw
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_eq_Ico,
        sum_eq_sum_Ico_succ_bot (by omega), zero_add]
      simp only [hc, ite_true, zero_mul, zero_add]
      rw [← neg_eq_zero, ← sum_neg_distrib]
      refine Eq.trans (sum_congr rfl fun i hi => ?_) (Ty z')
      have := mem_Ico.1 hi
      rw [ite_eq_right (show i ≠ 0 by omega), term i (n - i) (by omega)]
      ring
    refine sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases p0 : p.1 = 0
    · rw [hc]
      simp only [ite_eq_left p0, zero_mul]
    rw [term p.1 p.2 (by omega), hc]
    simp only [ite_eq_right p0]
    have e := terms n nw p.1 (by omega) y z'
    rw [show n - p.1 = p.2 by omega] at e
    linear_combination -e
  have allT : ∀ y, 0 < y → y < a + w → ∀ x, T y x = 0 := by
    intro y y0 yw
    by_cases Py : P < y
    · exact large_site y Py yw
    have yP : y ≤ P := by omega
    have per : ∀ j ∈ Ico 1 (w + 1), A j y ≠ 0 → Function.Periodic (Vt (w - j)) (y : ℤ) := by
      intro j hj z x
      have := mem_Ico.1 hj
      have m := h.mirror j y (by omega) yP z
      have T' := large_site (a + j - y) (by omega) (by omega)
      have e := separate (a + j - y) T' j (by omega) (by omega) (x + y)
      rw [show x + y + ((a + j - y : ℕ) : ℤ) - a - j = x by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at e
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left m)
    have Ty : Function.Periodic (T y) (y : ℤ) := fun x => by
      refine sum_congr rfl fun j hj => ?_
      by_cases z : A j y = 0
      · rw [z, zero_mul, zero_mul]
      rw [show x + y + y - a - j = x + y - a - j + y by ring, per j hj z, per j hj z]
    have nb : ¬(q ≤ y ∧ A 0 y ≠ 0) ∨ (q ≤ y ∧ A 0 y ≠ 0) := (em _).symm
    rcases nb with c | c
    · exact eq_zero_of_periodic_window (T y) y y0 Ty (Tsum y y per) ((a : ℤ) + w + H - y)
        fun i il iu => Tzero_of y y0 yw i il (by omega)
    · exact (big y c.1 c.2).1
  have Ueq : ∀ x, Vt w x = U x := by
    intro x
    have P0' : (0 : ℤ) < P := by exact_mod_cast P0
    have m0 := Int.emod_nonneg (x - (H + w)) P0'.ne'
    have m1 := Int.emod_lt_of_pos (x - (H + w)) P0'
    have red : U (H + w + (x - (H + w)) % P) = U x := by
      have p := UP.sub_int_mul_eq (x := x) ((x - (H + w)) / P)
      rw [Int.cast_id] at p
      rw [← p]
      congr 1
      have := Int.emod_add_mul_ediv (x - (H + w)) P
      linear_combination this
    rw [hVt, ← red]
    exact (Uv _ (by omega) (by omega)).symm
  refine ⟨fun i il iB => by rw [Ueq, Uv i il iB], fun j jw y x => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · rw [Nat.sub_zero, Nat.cast_zero, sub_zero, Ueq, Ueq]
    exact lead y x
  by_cases z : A j y = 0
  · rw [z, zero_mul]
  obtain ⟨y0, yj⟩ := h.sites j y z
  exact separate y (allT y y0 (by omega)) j j0 jw x

/-- **The linked equations on the regular lists.**  Under the direct-cost exclusion and
`eq:cutoff-sum` on its ranges, every table `V_w` has period `P`, and every term of the equation
of `w` vanishes on the whole `P`-cycle of its partner `V_{w-j}`. -/
theorem linked_lists {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : LinkedLists a q P R W H B l A V) (w : ℕ) (wW : w ≤ W) :
    (∀ i, H + w ≤ i → i ≤ B → tableExt V H P w i = V w i) ∧
      ∀ j ≤ w, ∀ y x, A j y * (tableExt V H P (w - j) x
        - tableExt V H P (w - j) (x + y - a - j)) = 0 := by
  induction w using Nat.strong_induction_on with
  | _ w ih => exact linked_step h w wW fun v vw => ih v vw (by omega)

/-- **The periods of `V_0`.**  `V_0` has the period `y` for every counted score `a + j ≤ R` and
site `y` whose mirror carries a multiplier, besides the period `P`.  With the scores below `R` this
is the list before the terminal test; the score `R` adds the sites of the terminal test. -/
theorem linked_V0_period {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : LinkedLists a q P R W H B l A V) (j : ℕ) (jW : j ≤ W) (y : ℕ)
    (mirror : A j (a + j - y) ≠ 0) : Function.Periodic (tableExt V H P 0) (y : ℤ) := by
  intro x
  have pos := (h.sites j _ mirror).1
  have e := (linked_lists h j jW).2 j le_rfl (a + j - y) (x + y)
  rw [Nat.sub_self, show x + y + ((a + j - y : ℕ) : ℤ) - a - j = x by
    rw [Nat.cast_sub (by omega)]; push_cast; ring] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left mirror)

/-- The hypotheses are satisfiable with a nonzero leading list and a nonzero table. -/
example : LinkedLists (K := ℚ) 3 1 1 5 2 0 4 3 (fun j y => if j = 0 ∧ (y = 1 ∨ y = 2) then 1
    else 0) (fun _ _ => 1) where
  P_pos := one_pos
  q_pos := one_pos
  P_dvd := dvd_rfl
  large := le_rfl
  total := rfl
  H_lo := by norm_num
  H_hi := by norm_num
  B_le := by norm_num
  length := by norm_num
  sites j y h := by
    split_ifs at h with c
    · omega
    · exact absurd rfl h
  mirror j y j0 _ h := by
    split_ifs at h with c
    · omega
    · exact absurd rfl h
  anchor := by norm_num
  anchor_only j j0 _ := by
    split_ifs with c
    · omega
    · rfl
  repeats y y0 y1 _ := by omega
  generate _ h _ := h
  equation := by
    intro w _ y _ _ i _ _ _ _
    simp

end SkewExistenceAyb.History
