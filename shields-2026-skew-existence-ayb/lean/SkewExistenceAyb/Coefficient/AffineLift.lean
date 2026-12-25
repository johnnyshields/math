/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The affine lift

The finite statement closing `eq:affine-lift` of `shields-2026-skew-existence-ayb.tex`: a list of
length `M` whose increments along every shift of a set `S`, closed under `j ↦ M - j` and coprime
to `M`, are constant, is affine.
-/

namespace SkewExistenceAyb.Coefficient

open Finset

/-- Two proper divisors of `M` which differ have sum less than `M`. -/
private theorem add_lt_of_dvd {a b M : ℕ} (ha : a ∣ M) (hb : b ∣ M) (haM : a < M) (hbM : b < M)
    (hab : a ≠ b) : a + b < M := by
  have half : ∀ c, c ∣ M → c < M → 2 * c ≤ M := by
    rintro c ⟨t, rfl⟩ h
    rcases t with _ | _ | t
    · omega
    · omega
    · rw [mul_comm 2 c]
      exact Nat.mul_le_mul_left c (by omega)
  have h1 := half a ha haM
  have h2 := half b hb hbM
  omega

variable {K : Type*} [Field K] [CharZero K]

/-- **`eq:affine-lift`**: if `E (i + j) - E i = D j` for `j ∈ S` and `i + j < M`, where the
shifts `S ⊆ (0, M)` are closed under `j ↦ M - j` and generate the unit ideal with `M`, then `E`
is affine on `[0, M)`. -/
theorem affine_lift {M : ℕ} (hM : 2 ≤ M) (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j ∧ j < M)
    (hsym : ∀ j ∈ S, M - j ∈ S) (hgcd : Nat.gcd M (S.gcd id) = 1) (E D : ℕ → K)
    (h : ∀ j ∈ S, ∀ i, i + j < M → E (i + j) - E i = D j) :
    ∃ κ : K, ∀ i < M, E i = E 0 + κ * i := by
  classical
  set w : List K := (List.range (M - 1)).map (fun i => E (i + 1) - E i) with hw
  have wlen : w.length = M - 1 := by simp [hw]
  have wget : ∀ i < M - 1, w[i]? = some (E (i + 1) - E i) := by
    intro i hi
    simp [hw, hi]
  -- each shift gives a period of the first differences
  have period : ∀ j ∈ S, w.HasPeriod (Nat.gcd M j) := by
    intro j hj
    obtain ⟨hj0, hjM⟩ := hS j hj
    have hj' := hsym j hj
    have total : ((M - j : ℕ) : K) * D j = (j : K) * D (M - j) := by
      have s1 : ∑ i ∈ range (M - j), (E (i + j) - E i) = ((M - j : ℕ) : K) * D j := by
        rw [sum_congr rfl fun i hi => h j hj i (by have := mem_range.mp hi; omega), sum_const,
          card_range, nsmul_eq_mul]
      have s2 : ∑ i ∈ range j, (E (i + (M - j)) - E i) = (j : K) * D (M - j) := by
        rw [sum_congr rfl fun i hi => h (M - j) hj' i (by have := mem_range.mp hi; omega),
          sum_const, card_range, nsmul_eq_mul]
      rw [← s1, ← s2, sum_sub_distrib, sum_sub_distrib]
      have t1 := sum_range_add E j (M - j)
      have t2 := sum_range_add E (M - j) j
      rw [show j + (M - j) = M by omega] at t1
      rw [show M - j + j = M by omega] at t2
      have c1 : ∑ i ∈ range (M - j), E (i + j) = ∑ i ∈ range (M - j), E (j + i) :=
        sum_congr rfl fun i _ => by rw [add_comm]
      have c2 : ∑ i ∈ range j, E (i + (M - j)) = ∑ i ∈ range j, E (M - j + i) :=
        sum_congr rfl fun i _ => by rw [add_comm]
      rw [c1, c2]
      linear_combination t2 - t1
    set c : K := D j / j with hc
    have hjK : (j : K) ≠ 0 := by exact_mod_cast hj0.ne'
    have hD : D j = c * j := by rw [hc, div_mul_cancel₀ _ hjK]
    have hD' : D (M - j) = c * ((M - j : ℕ) : K) := by
      refine mul_left_cancel₀ hjK ?_
      rw [← total, hD]
      ring
    set F : List K := (List.range M).map (fun i => E i - c * i) with hF
    have Fget : ∀ i < M, F[i]? = some (E i - c * i) := by
      intro i hi
      simp [hF, hi]
    have Flen : F.length = M := by simp [hF]
    have Fper : ∀ t, D t = c * t → (∀ i, i + t < M → E (i + t) - E i = D t) →
        F.HasPeriod t := by
      intro t ht hstep
      rw [List.hasPeriod_iff_getElem?]
      intro i hi
      rw [Flen] at hi
      rw [Fget i (by omega), Fget (i + t) (by omega)]
      have := hstep i (by omega)
      rw [ht] at this
      congr 1
      push_cast
      linear_combination -this
    have g : Nat.gcd j (M - j) = Nat.gcd M j := by
      rw [Nat.gcd_sub_self_right hjM.le, Nat.gcd_comm]
    have Fg := (Fper j hD (h j hj)).gcd (Fper (M - j) hD' (h (M - j) hj'))
      (by rw [Flen]; omega)
    rw [g, List.hasPeriod_iff_getElem?, Flen] at Fg
    rw [List.hasPeriod_iff_getElem?, wlen]
    intro i hi
    have hg : 0 < Nat.gcd M j := Nat.gcd_pos_of_pos_right _ hj0
    have e1 := Fg i (by omega)
    have e2 := Fg (i + 1) (by omega)
    rw [Fget i (by omega), Fget (i + _) (by omega), Option.some.injEq] at e1
    rw [Fget (i + 1) (by omega), Fget (i + 1 + _) (by omega), Option.some.injEq] at e2
    rw [wget i (by omega), wget (i + _) (by omega), Option.some.injEq]
    rw [show i + 1 + Nat.gcd M j = i + Nat.gcd M j + 1 by omega] at e2
    push_cast at e1 e2
    linear_combination e2 - e1
  -- combine the periods
  have combine : ∀ T ⊆ S, T.Nonempty → w.HasPeriod (Nat.gcd M (T.gcd id)) := by
    intro T hT hne
    induction hne using Finset.Nonempty.cons_induction with
    | singleton a =>
      rw [gcd_singleton]
      simpa using period a (hT (mem_singleton_self a))
    | cons a T ha hne ih =>
      have haS : a ∈ S := hT (mem_cons_self _ _)
      have hTS : T ⊆ S := fun x hx => hT (mem_cons_of_mem hx)
      have p1 := period a haS
      have p2 := ih hTS
      have e : Nat.gcd M ((cons a T ha).gcd id)
          = Nat.gcd (Nat.gcd M a) (Nat.gcd M (T.gcd id)) := by
        rw [cons_eq_insert, gcd_insert]
        change Nat.gcd M (Nat.gcd a (T.gcd id)) = _
        rw [Nat.gcd_assoc M a, Nat.gcd_left_comm a M, ← Nat.gcd_assoc M M, Nat.gcd_self]
      rw [e]
      by_cases heq : Nat.gcd M a = Nat.gcd M (T.gcd id)
      · rw [← heq, Nat.gcd_self]; exact p1
      refine p1.gcd p2 ?_
      have lt1 : Nat.gcd M a < M :=
        lt_of_le_of_lt (Nat.gcd_le_right _ (hS a haS).1) (hS a haS).2
      have lt2 : Nat.gcd M (T.gcd id) < M := by
        obtain ⟨b, hb⟩ := hne
        have hb' := hS b (hTS hb)
        have d : Nat.gcd M (T.gcd id) ∣ b :=
          (Nat.gcd_dvd_right _ _).trans (gcd_dvd (f := id) hb)
        exact lt_of_le_of_lt (Nat.le_of_dvd hb'.1 d) hb'.2
      have := add_lt_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) lt1 lt2 heq
      rw [wlen]
      omega
  have hne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, gcd_empty] at hgcd
    change Nat.gcd M 0 = 1 at hgcd
    rw [Nat.gcd_zero_right] at hgcd
    omega
  have one := combine S subset_rfl hne
  rw [hgcd, List.hasPeriod_iff_getElem?, wlen] at one
  have const : ∀ i < M - 1, E (i + 1) - E i = E 1 - E 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e := one i (by omega)
      rw [wget i (by omega), wget (i + 1) hi, Option.some.injEq] at e
      rw [← e]
      exact ih (by omega)
  refine ⟨E 1 - E 0, fun i => ?_⟩
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have e := const i (by omega)
    have f := ih (by omega)
    push_cast
    linear_combination e + f

end SkewExistenceAyb.Coefficient
