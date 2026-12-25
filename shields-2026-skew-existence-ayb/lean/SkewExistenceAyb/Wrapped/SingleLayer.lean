/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Age
import SkewExistenceAyb.History.Linked
import SkewExistenceAyb.History.Mixed
import SkewExistenceAyb.Cutoffs.Periods

/-!
# A single visible layer

The two solves of "A single visible layer" in `app:cutoffs`, on abstract lists: `R = ⌊N / p⌋`,
`q = Q / p`, `A y = A_y`, `c y = λ_{y p}(τ)` the charge, `V = V_0`.  The derivation of the
equations from the arrays is not part of this file.
-/

namespace SkewExistenceAyb.Wrapped

open Finset SkewExistenceAyb.History SkewExistenceAyb.Cutoffs

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Periods containing `R` and every active site, which generate `ℤ / R`, give period one. -/
private theorem periodic_one_of_generate {R : ℕ} (A : ℕ → K) (U : ℤ → K)
    (perR : Function.Periodic U (R : ℤ)) (act : ∀ y, y < R → A y ≠ 0 → Function.Periodic U (y : ℤ))
    (generate : AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ A y ≠ 0 ∧ (y : ZMod R) = z} = ⊤) :
    Function.Periodic U (1 : ℕ) := by
  classical
  set T : Finset ℕ := (range R).filter fun y : ℕ => Function.Periodic U (y : ℤ) with hT
  have g := periodic_finset_gcd perR T fun y hy => (mem_filter.1 hy).2
  set d := Nat.gcd R (T.gcd id) with hd
  have dR : d ∣ R := Nat.gcd_dvd_left _ _
  have le : AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ A y ≠ 0 ∧ (y : ZMod R) = z}
      ≤ (ZMod.castHom dR (ZMod d)).toAddMonoidHom.ker := by
    rw [AddSubgroup.closure_le]
    rintro z ⟨y, yR, ne, rfl⟩
    have mem : y ∈ T := mem_filter.2 ⟨mem_range.2 yR, act y yR ne⟩
    have : d ∣ y := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd mem)
    change ZMod.castHom dR (ZMod d) (y : ZMod R) = 0
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 this
  rw [generate, top_le_iff] at le
  have one : (1 : ZMod R) ∈ (ZMod.castHom dR (ZMod d)).toAddMonoidHom.ker := by
    rw [le]
    trivial
  have d1 : d = 1 := by
    change ZMod.castHom dR (ZMod d) 1 = 0 at one
    rw [map_one, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at one
    exact Nat.dvd_one.1 one
  rwa [d1] at g

/-- **The regular lists of a single visible layer.**  `V` on `len ≥ R - 1` consecutive lifts from
`lo`, the charged equations at `2 ≤ y < R`, the anchor at `R - q` uncharged, and at `q > 1` an
interior reflected pair.  Then `V` is constant on those lifts and every charge at `y ≥ 2`
vanishes. -/
theorem single_layer_regular {R q len : ℕ} {lo : ℤ} (A c : ℕ → K) (V : ℤ → K)
    (R3 : 3 ≤ R) (q0 : 0 < q) (large : 2 * q < R) (length : R - 1 ≤ len)
    (skew : ∀ y, 0 < y → y < R → A (R - y) = -A y)
    (below : ∀ y, A y ≠ 0 → 0 < y ∧ y < R ∧ q ≤ y)
    (anchor : A (R - q) ≠ 0) (anchor_charge : c (R - q) = 0)
    (inner : q = 1 ∨ ∃ y, q < y ∧ y < R - q ∧ A y ≠ 0)
    (generate : AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ A y ≠ 0 ∧ (y : ZMod R) = z} = ⊤)
    (equation : ∀ y, 2 ≤ y → y < R → ∀ i : ℤ, lo ≤ i → i < lo + len → lo ≤ i + y - R →
      A y * (V i - V (i + y - R)) + c y = 0) :
    (∀ i, lo ≤ i → i < lo + len → V i = V lo) ∧ ∀ y, 2 ≤ y → y < R → c y = 0 := by
  have y2 : 2 ≤ R - q := by omega
  -- the anchor gives the step `q`
  have step : ∀ i, lo + q ≤ i → i ≤ lo + len - 1 → V i = V (i - q) := by
    intro i il iu
    have back : i + ((R - q : ℕ) : ℤ) - R = i - q := by
      rw [Nat.cast_sub (by omega)]
      ring
    have e := equation (R - q) y2 (by omega) i (by omega) (by omega) (by omega)
    rw [back, anchor_charge, add_zero] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left anchor)
  obtain ⟨U, per, UV⟩ := exists_periodic_extension V q q0 lo (lo + len - 1) step
  -- an active site beyond `q` gives its shift
  have shift : ∀ y, q < y → y < R → A y ≠ 0 → Function.Periodic U ((R - y : ℕ) : ℤ) := by
    intro y qy yR ne
    set d := R - y with hd
    have dy : (d : ℤ) = R - y := by omega
    have eq : ∀ m ∈ range q,
        A y * (U (lo + d + m) - U (lo + m)) + c y = 0 := by
      intro m hm
      have := mem_range.1 hm
      have back : lo + d + m + y - R = lo + m := by omega
      have e := equation y (by omega) yR (lo + d + m) (by omega) (by omega) (by omega)
      rwa [back, ← UV (lo + d + m) (by omega) (by omega),
        ← UV (lo + m) (by omega) (by omega)] at e
    have cy : c y = 0 := by
      have s := sum_eq_zero eq
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at s
      have sh := sum_range_periodic_shift U q per lo d
      have : ∑ m ∈ range q, U (lo + d + m) = ∑ m ∈ range q, U (lo + m) := by
        rw [← sh]
        exact sum_congr rfl fun m _ => by ring_nf
      rw [this, sub_self, mul_zero, zero_add, sum_const, card_range, nsmul_eq_mul] at s
      exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 q0.ne')
    have diff : Function.Periodic (fun x => U (x + d) - U x) (q : ℤ) := fun x => by
      change U (x + q + d) - U (x + q) = U (x + d) - U x
      rw [add_right_comm, per, per]
    have zero : ∀ m : ℕ, m < q → U (lo + m + d) - U (lo + m) = 0 := by
      intro m mq
      have e := eq m (mem_range.2 mq)
      rw [cy, add_zero, add_right_comm] at e
      exact (mul_eq_zero.1 e).resolve_left ne
    intro x
    have q0' : (0 : ℤ) < q := by exact_mod_cast q0
    have m0 := Int.emod_nonneg (x - lo) q0'.ne'
    have m1 := Int.emod_lt_of_pos (x - lo) q0'
    have e := zero ((x - lo) % q).toNat (by omega)
    rw [Int.toNat_of_nonneg m0] at e
    have p := diff.int_mul ((x - lo) / q) (lo + (x - lo) % q)
    rw [Int.cast_id] at p
    have ex : lo + (x - lo) % q + (x - lo) / q * q = x := by
      have := Int.emod_add_mul_ediv (x - lo) q
      linear_combination this
    rw [ex] at p
    exact sub_eq_zero.1 (p.trans e)
  have one : Function.Periodic U (1 : ℕ) := by
    rcases inner with q1 | ⟨y, qy, yR, ne⟩
    · rwa [q1] at per
    have ne' : A (R - y) ≠ 0 := by
      rw [skew y (by omega) (by omega)]
      exact neg_ne_zero.2 ne
    have p1 := shift y qy (by omega) ne
    have p2 := shift (R - y) (by omega) (by omega) ne'
    rw [show R - (R - y) = y by omega] at p2
    have perR : Function.Periodic U (R : ℤ) := by
      have := p1.add_period p2
      rwa [show ((R - y : ℕ) : ℤ) + (y : ℤ) = R by omega] at this
    refine periodic_one_of_generate A U perR (fun z zR nz => ?_) generate
    obtain ⟨-, -, qz⟩ := below z nz
    rcases eq_or_lt_of_le qz with rfl | qz
    · exact per
    have := perR.sub_period (shift z qz zR nz)
    rwa [show (R : ℤ) - ((R - z : ℕ) : ℤ) = z by omega] at this
  have const : ∀ i, lo ≤ i → i < lo + len → V i = V lo := by
    intro i il iu
    have h : ∀ z : ℤ, U z = U 0 := fun z => by
      have := one.int_mul z 0
      simpa using this
    rw [← UV i il (by omega), ← UV lo le_rfl (by omega), h i, h lo]
  refine ⟨const, fun y y1 yR => ?_⟩
  have e := equation y y1 yR (lo + len - 1) (by omega) (by omega) (by omega)
  rw [const (lo + len - 1) (by omega) (by omega),
    const (lo + len - 1 + y - R) (by omega) (by omega), sub_self, mul_zero, zero_add] at e
  exact e

/-- **The mixed lists of a single visible layer.**  With the charges gone, the mixed tests at
`1 ≤ i, y ≤ R`, `i + y ≥ R + 1`, omitting the argument `1` at `q = 1`, give the age equation
`eq:full-ages` by reflection about `R`.  Then `V` is constant on `[1, R]`. -/
theorem single_layer_mixed {R q : ℕ} (A : ℕ → K) (V : ℕ → K) (R3 : 3 ≤ R)
    (skew : ∀ y, 0 < y → y < R → A (R - y) = -A y) (below : ∀ y, A y ≠ 0 → 0 < y ∧ y < R)
    (anchor : A (R - q) ≠ 0)
    (generate : AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ A y ≠ 0 ∧ (y : ZMod R) = z} = ⊤)
    (equation : ∀ i y, 1 ≤ i → i ≤ R → 1 ≤ y → y ≤ R → R + 1 ≤ i + y → (q = 1 → 2 ≤ i ∧ 2 ≤ y) →
      A y * (V i - V (i + y - R)) + A i * (V y - V (i + y - R)) = 0) :
    ∀ j, 1 ≤ j → j ≤ R → V j = V R := by
  set W : ℕ → K := fun j => V (R - j) - V R with hW
  have A0 : A 0 = 0 := by_contra fun ne => by
    have := (below 0 ne).1
    omega
  have AR : A R = 0 := by_contra fun ne => by
    have := (below R ne).2
    omega
  have W0 : W 0 = 0 := by simp [hW]
  have refl : ∀ j, j < R → A (R - j) = -A j := by
    intro j jR
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [Nat.sub_zero, AR, A0, neg_zero]
    · exact skew j j0 jR
  -- the age equation on arguments whose reflections are tested
  have age : ∀ i j, i + j < R → (q = 1 → i + 2 ≤ R ∧ j + 2 ≤ R) →
      (A i + A j) * W (i + j) = A i * W j + A j * W i := by
    intro i j ij om
    have e := equation (R - i) (R - j) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => by have := om h; omega)
    rw [show R - i + (R - j) - R = R - (i + j) by omega, refl i (by omega), refl j (by omega)] at e
    simp only [hW]
    linear_combination e
  have zero : ∀ j, j < R → W j = 0 := by
    by_cases q1 : q = 1
    · refine age_eq_zero_of_skew R3 A0 W0 skew ?_ fun i j i2 j2 ij => age i j ij fun _ => ⟨i2, j2⟩
      intro a1
      rw [q1, skew 1 one_pos (by omega), a1, neg_zero] at anchor
      exact anchor rfl
    · refine age_eq_zero R3 A0 W0 (fun i i0 iR ne => ?_) generate
        fun i j ij => age i j ij fun h => absurd h q1
      rw [skew i i0 iR]
      exact neg_ne_zero.2 ne
  intro j j1 jR
  have := zero (R - j) (by omega)
  simp only [hW, show R - (R - j) = j by omega] at this
  exact sub_eq_zero.1 this

/-- **The hypotheses of `single_layer_regular` are satisfiable**: `R = 5`, `q = 1`, the list
`1, -1` at `1, 4`, a constant table. -/
example : (∀ i : ℤ, 0 ≤ i → i < 0 + 4 → (fun _ => (1 : ℚ)) i = 1) ∧
    ∀ y, 2 ≤ y → y < 5 → (fun _ => (0 : ℚ)) y = 0 := by
  refine single_layer_regular (R := 5) (q := 1) (len := 4) (lo := 0)
    (fun y => if y = 1 then (1 : ℚ) else if y = 4 then -1 else 0) (fun _ => 0) (fun _ => 1)
    (by omega) one_pos (by omega) (by omega) (fun y y0 y5 => ?_) (fun y ne => ?_)
    (by norm_num) rfl (Or.inl rfl) ?_ (fun y _ _ i _ _ _ => by simp)
  · interval_cases y <;> norm_num
  · split_ifs at ne with a b
    · omega
    · omega
    · exact absurd rfl ne
  · refine top_le_iff.1 fun z _ => ?_
    have one : (1 : ZMod 5) ∈ AddSubgroup.closure {z : ZMod 5 | ∃ y : ℕ, y < 5 ∧
        (if y = 1 then (1 : ℚ) else if y = 4 then -1 else 0) ≠ 0 ∧ (y : ZMod 5) = z} :=
      AddSubgroup.subset_closure ⟨1, by omega, by norm_num, by norm_num⟩
    have := AddSubgroup.nsmul_mem _ one z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this

/-- **The hypotheses of `single_layer_mixed` are satisfiable**, on the same list. -/
example : ∀ j, 1 ≤ j → j ≤ 5 → (fun _ : ℕ => (1 : ℚ)) j = 1 := by
  refine single_layer_mixed (R := 5) (q := 1)
    (fun y => if y = 1 then (1 : ℚ) else if y = 4 then -1 else 0) (fun _ => 1)
    (by omega) (fun y y0 y5 => ?_) (fun y ne => ?_) (by norm_num) ?_
    (fun i y _ _ _ _ _ _ => by simp)
  · interval_cases y <;> norm_num
  · split_ifs at ne with a b
    · omega
    · omega
    · exact absurd rfl ne
  · refine top_le_iff.1 fun z _ => ?_
    have one : (1 : ZMod 5) ∈ AddSubgroup.closure {z : ZMod 5 | ∃ y : ℕ, y < 5 ∧
        (if y = 1 then (1 : ℚ) else if y = 4 then -1 else 0) ≠ 0 ∧ (y : ZMod 5) = z} :=
      AddSubgroup.subset_closure ⟨1, by omega, by norm_num, by norm_num⟩
    have := AddSubgroup.nsmul_mem _ one z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this

end SkewExistenceAyb.Wrapped
