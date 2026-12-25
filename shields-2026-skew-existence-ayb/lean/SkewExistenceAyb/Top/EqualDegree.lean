/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.LowestStatement

/-!
# The equal-degree case of the support-minimum lemma

Formalizes `lem:lowest` of `shields-2026-skew-existence-ayb.tex` in equal degree, on two odd lists
of degree `M` whose first one starts at `1`: the supports are disjoint and the other list is
supported on a proper subgroup.

* `EqualDegree.disjoint`, `EqualDegree.of_ne_zero`.
-/

namespace SkewExistenceAyb.Top

open Function

variable {K : Type*} [Field K] [CharZero K]

/-- Two odd lists of degree `M` with `∑_cyc A_i (V_j + V_k) = 0` on `i + j + k = M`. -/
structure EqualDegree (M : ℕ) (A V : ℕ → K) : Prop where
  A_zero : A 0 = 0
  V_zero : V 0 = 0
  A_odd : ∀ i ≤ M, A (M - i) = -A i
  V_odd : ∀ i ≤ M, V (M - i) = -V i
  eq : ∀ i j k, i + j + k = M →
    A i * (V j + V k) + A j * (V k + V i) + A k * (V i + V j) = 0

variable {M : ℕ} {A V : ℕ → K}

/-- The supports of the two lists are disjoint. -/
theorem EqualDegree.disjoint (E : EqualDegree M A V) {i : ℕ} (hi : i ≤ M) : A i * V i = 0 := by
  have h := E.eq i (M - i) 0 (by omega)
  rw [E.A_odd i hi, E.V_odd i hi, E.A_zero, E.V_zero] at h
  have : (2 : K) * (A i * V i) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- A list on `0, …, M` extended to `ℤ` by zero. -/
private def ext (M : ℕ) (A : ℕ → K) (z : ℤ) : K :=
  if 0 ≤ z ∧ z ≤ M then A z.toNat else 0

omit [CharZero K] in
private theorem ext_natCast {i : ℕ} (hi : i ≤ M) : ext M A i = A i := by
  rw [ext, ite_eq_left (by omega), Int.toNat_natCast]

omit [CharZero K] in
private theorem ext_ne_zero {z : ℤ} (h : ext M A z ≠ 0) :
    ∃ i : ℕ, (i : ℤ) = z ∧ i ≤ M ∧ A i ≠ 0 := by
  by_cases hz : 0 ≤ z ∧ z ≤ M
  · rw [ext, ite_eq_left hz] at h
    exact ⟨z.toNat, by omega, by omega, h⟩
  · rw [ext, ite_eq_right hz] at h
    exact absurd rfl h

omit [CharZero K] in
private theorem skew_ext (h0 : A 0 = 0) (hodd : ∀ i ≤ M, A (M - i) = -A i) :
    SkewList (ext M A) M := by
  have hM : A M = 0 := by
    have := hodd 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, h0, neg_zero] at this
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨i, rfl, -, hi⟩ := ext_ne_zero hz
    have : i ≠ 0 := fun e => hi (e ▸ h0)
    omega
  · obtain ⟨i, rfl, hiM, hi⟩ := ext_ne_zero hz
    have : i ≠ M := fun e => hi (e ▸ hM)
    omega
  · by_cases hz : 0 ≤ z ∧ z ≤ M
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hz.1
      have hiM : i ≤ M := by omega
      rw [← Nat.cast_sub hiM, ext_natCast (by omega), ext_natCast hiM, hodd i hiM]
    · rw [ext, ite_eq_right (by omega), ext, ite_eq_right hz, neg_zero]

omit [CharZero K] in
private theorem exists_closure (s : Set ℤ) {x : ℤ} (hx : x ∈ s) (hx0 : x ≠ 0) :
    ∃ p : ℤ, 0 < p ∧ AddSubgroup.closure s = AddSubgroup.zmultiples p := by
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure s)
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
  refine ⟨d.natAbs, Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_), hd⟩
  have h1 : x ∈ AddSubgroup.zmultiples (d.natAbs : ℤ) := hd ▸ AddSubgroup.subset_closure hx
  rw [c, Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h1
  exact hx0 h1

/-- The equal-degree assertion of `lem:lowest` when `A 1 ≠ 0` and `V ≠ 0`: `V` is supported on
the multiples of some `e ≥ 2`, and `A (e - 1) = -A 1`. -/
theorem EqualDegree.of_ne_zero (E : EqualDegree M A V) (hA1 : A 1 ≠ 0) (h1M : 1 ≤ M)
    (hV : ∃ i ≤ M, V i ≠ 0) :
    ∃ e, 2 ≤ e ∧ e < M ∧ (∀ i ≤ M, V i ≠ 0 → e ∣ i) ∧ A (e - 1) = -A 1 := by
  have ha := skew_ext E.V_zero E.V_odd
  have hb := skew_ext E.A_zero E.A_odd
  -- `eq:lowest` for the two extended lists, at total `2 M`
  have hE : LowestEq (ext M V) (ext M A) M (M + M) := by
    intro i j k hi hiM hj hjM hk hkM hs
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hi' : i ≤ M := by omega
    have hj' : j ≤ M := by omega
    have hk' : k ≤ M := by omega
    have h := E.eq (M - i) (M - j) (M - k) (by omega)
    rw [E.A_odd i hi', E.A_odd j hj', E.A_odd k hk', E.V_odd i hi', E.V_odd j hj',
      E.V_odd k hk'] at h
    simp only [ext_natCast hi', ext_natCast hj', ext_natCast hk']
    linear_combination h
  -- the two minima
  classical
  have hex : ∃ i, i ≤ M ∧ V i ≠ 0 := hV
  obtain ⟨htM, hVt⟩ := Nat.find_spec hex
  set t := Nat.find hex with ht
  have htmin : ∀ i ≤ M, V i ≠ 0 → t ≤ i := fun i hi h => Nat.find_min' hex ⟨hi, h⟩
  have hV1 : V 1 = 0 := (mul_eq_zero.1 (E.disjoint h1M)).resolve_left hA1
  have ht0 : t ≠ 0 := fun e => hVt (e ▸ E.V_zero)
  have ht1 : t ≠ 1 := fun e => hVt (e ▸ hV1)
  have htlt : t < M := by
    have h1 := ha.lt t (by rwa [ext_natCast htM])
    omega
  have hat : ext M V t ≠ 0 := by rwa [ext_natCast htM]
  have hb1 : ext M A (1 : ℕ) ≠ 0 := by rwa [ext_natCast h1M]
  obtain ⟨p, hp, hAp⟩ := exists_closure (support (ext M V)) (x := t) hat (by omega)
  have hBq : AddSubgroup.closure (support (ext M A)) = AddSubgroup.zmultiples 1 := by
    refine le_antisymm (fun x _ => ?_) ?_
    · exact Int.mem_zmultiples_iff.2 (one_dvd x)
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure (by simpa using hb1)
  obtain ⟨B, l, -, hBp, -, hBl, -, h1l, hlp, hpt, -, h1l', hpM, -, hBodd, -, hcase, -⟩ :=
    lowest_profile ha hb hE le_rfl le_rfl (p := p) (q₀ := 1) (q := t) (t := 1) hp one_pos hAp
      hBq hat (fun x hx => by
        obtain ⟨i, rfl, hi, h⟩ := ext_ne_zero hx
        exact_mod_cast htmin i hi h)
      (by simpa using hb1) (fun y hy => by
        have := hb.pos y hy
        omega) (by omega)
  obtain ⟨-, -, hrep, -⟩ := hcase hpM
  have hp2 : 1 < p := lt_of_lt_of_le h1l' (Int.le_of_dvd hp hlp)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  have het : e ≤ t := by
    have := Int.le_of_dvd (by omega : (0 : ℤ) < t) hpt
    omega
  have hsupp : ∀ i ≤ M, V i ≠ 0 → e ∣ i := fun i hi h => by
    have h1 : (i : ℤ) ∈ AddSubgroup.zmultiples (e : ℤ) :=
      hAp ▸ AddSubgroup.subset_closure (by simpa [mem_support, ext_natCast hi] using h)
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h1)
  refine ⟨e, by omega, by omega, hsupp, ?_⟩
  have hndvd : ∀ x : ℤ, 0 < x → x < e → ¬(e : ℤ) ∣ x := fun x h0 h c => by
    have := Int.le_of_dvd h0 c
    omega
  have e1 : ext M A 1 = B 1 := hrep 1 one_pos (by omega) (hndvd 1 one_pos hp2)
  have e2 : ext M A (e - 1 : ℕ) = B (e - 1 : ℕ) := by
    refine hrep _ (by omega) (by omega) fun c => ?_
    exact hndvd (e - 1 : ℕ) (by omega) (by omega) c
  have e3 : B (e - 1 : ℕ) = -B 1 := by
    have h1 := hBodd 1
    have h2 : B ((M : ℤ) - 1) = B ((e - 1 : ℕ) : ℤ) := by
      obtain ⟨c, hc⟩ := hpM
      have := Periodic.int_mul hBp (c - 1) ((e - 1 : ℕ) : ℤ)
      simp only [Int.cast_id] at this
      rw [← this]
      congr 1
      rw [hc, Nat.cast_sub (by omega : 1 ≤ e)]
      push_cast
      ring
    rw [← h2, h1]
  have e4 : ext M A ((1 : ℕ) : ℤ) = A 1 := ext_natCast h1M
  rw [ext_natCast (by omega : e - 1 ≤ M)] at e2
  rw [Nat.cast_one] at e4
  rw [e2, e3, ← e1, e4]

/-- The hypotheses on `A`, `V` are satisfiable with `A 1 ≠ 0` and `V ≠ 0`. -/
example : EqualDegree (K := ℚ) 9 (fun i => [0, 1, -1, 0, 1, -1, 0, 1, -1, 0].getD i 0)
    (fun i => [0, 0, 0, 1, 0, 0, -1, 0, 0, 0].getD i 0) := by
  refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun i j k h => ?_⟩
  · interval_cases i <;> norm_num
  · interval_cases i <;> norm_num
  · have hi : i ≤ 9 := by omega
    have hj : j ≤ 9 := by omega
    obtain rfl : k = 9 - i - j := by omega
    interval_cases i <;> interval_cases j <;> first | omega | norm_num

end SkewExistenceAyb.Top
