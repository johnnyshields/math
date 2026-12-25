/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Data
import SkewExistenceAyb.Periods.SafeAscent

/-!
# Safe lifts of `lem:original-stop`

Given the true lifts of the smaller grades of the progression, the list `Z^r` takes at every safe
grid position of the box the value at the positive representative.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The true lifts at grade `t`: at every grid position of the box, below the axis when the
position is on `H` modulo `L`, the list `Z^t` takes the value at the positive representative. -/
def Lifted (X : ℕ → ℕ → K) (n e a H q ℓ P t : ℕ) : Prop :=
  ∀ s : ℤ, -(e : ℤ) ≤ s → s + a + t ≤ n + e → (q : ℤ) ∣ s → (Safe q ℓ H s ∨ s < n) →
    tabZ X n a t s = cycW X n a q (ℓ * P) t (cls q (ℓ * P) s)

/-- The lifts at the safe positions alone. -/
def SafeLifted (X : ℕ → ℕ → K) (n e a H q ℓ P t : ℕ) : Prop :=
  ∀ s : ℤ, -(e : ℤ) ≤ s → s + a + t ≤ n + e → (q : ℤ) ∣ s → Safe q ℓ H s →
    tabZ X n a t s = cycW X n a q (ℓ * P) t (cls q (ℓ * P) s)

/-- The position of the probe: `L` when `j₀ = 0`, and `j₀` otherwise. -/
def probe (q ℓ j0 : ℕ) : ℕ := if j0 = 0 then q * ℓ else j0

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero P]

theorem probe_facts [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    0 < probe q ℓ j0 ∧ probe q ℓ j0 ≤ q * ℓ ∧ q ≤ probe q ℓ j0 ∧ q ∣ probe q ℓ j0 ∧
      Safe q ℓ H (probe q ℓ j0) ∧ c (((probe q ℓ j0 : ℤ) / q : ℤ) : ZMod ℓ) ≠ 0 := by
  have hq := D.q_pos
  have hℓ := NeZero.pos ℓ
  have qL : q ≤ q * ℓ := Nat.le_mul_of_pos_right q hℓ
  have j0lt := D.j0_lt
  have main : 0 < probe q ℓ j0 ∧ probe q ℓ j0 ≤ q * ℓ ∧ q ≤ probe q ℓ j0 ∧ q ∣ probe q ℓ j0 ∧
      (((probe q ℓ j0 : ℤ) / q : ℤ) : ZMod ℓ) = ((j0 / q : ℕ) : ZMod ℓ) := by
    unfold probe
    split_ifs with h0
    · refine ⟨Nat.mul_pos hq hℓ, le_rfl, qL, dvd_mul_right q ℓ, ?_⟩
      rw [Nat.cast_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq.ne'), h0, Nat.zero_div,
        Int.cast_natCast, ZMod.natCast_self, Nat.cast_zero]
    · exact ⟨by omega, by omega, Nat.le_of_dvd (by omega) D.q_j0, D.q_j0,
        by rw [← Int.natCast_ediv, Int.cast_natCast]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := main
  have nz : c (((probe q ℓ j0 : ℤ) / q : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [h5]
    exact D.c_j0
  refine ⟨h1, h2, h3, h4, ?_, nz⟩
  refine (D.safe_iff (Int.natCast_dvd_natCast.2 h4)).2 fun hh => ?_
  rw [h5] at hh
  have o := D.odd ((j0 / q : ℕ) : ZMod ℓ)
  rw [hh, sub_self] at o
  have c0 : c 0 ≠ 0 := fun z => D.c_j0 <| by
    rw [hh]
    exact neg_eq_zero.1 (o.symm.trans z)
  have j00 := D.j0_zero c0
  rw [j00, Nat.zero_div, Nat.cast_zero] at hh
  rw [← hh] at o
  exact c0 (by
    have : (2 : K) * c 0 = 0 := by linear_combination o
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero)

/-- The facts of `FirstSteps` with the probe. -/
theorem firstSteps [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    FirstSteps X Y n e a H (q * (ℓ * P)) q (q * ℓ) R (probe q ℓ j0) := by
  obtain ⟨i0, iL, iq, idvd, isafe, inz⟩ := D.probe_facts
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.e_lt
  have := D.e_lt_L
  have := D.a_lt
  have := D.R_lt
  have := D.H_pos
  refine
    { X_skew := D.X_skew
      Y_skew := D.Y_skew
      X_zero := D.X_zero
      X_low := D.X_low
      Y_low := D.Y_low
      pol := D.pol
      H_le := D.H_le
      q_n := D.q_n
      q_H := Int.natCast_dvd_natCast.1 D.q_H
      q_p := Int.natCast_dvd_natCast.1 D.q_p
      q_L := Int.natCast_dvd_natCast.1 D.q_L
      L_p := Int.natCast_dvd_natCast.1 D.L_p
      L_m := (mul_dvd_mul_left q (dvd_mul_right ℓ P)).trans D.p_m
      a_lt := D.a_lt
      old_on_L := D.old_on_L
      grid := D.grid
      q_i := idvd
      i_safe := isafe
      e_le := by omega
      i_fit := by omega
      i_le := by omega
      anchor := ?_
      lead := ?_ }
  · intro z hz
    have qi : (q : ℤ) ∣ probe q ℓ j0 := Int.natCast_dvd_natCast.2 idvd
    rcases Nat.eq_zero_or_pos z with rfl | z0
    · have qip : (q : ℤ) ∣ (probe q ℓ j0 : ℤ) + (q * (ℓ * P) : ℕ) := dvd_add qi D.q_p
      have sip : Safe q ℓ H ((probe q ℓ j0 : ℤ) + (q * (ℓ * P) : ℕ)) :=
        (D.safe_congr (by simp)).2 isafe
      rw [Nat.cast_add, D.leading _ (by omega) (by omega) (by omega) qip (Or.inl sip),
        D.leading _ (by omega) (by omega) (by omega) qi (Or.inl isafe)]
      congr 1
      have hq : (q : ℤ) ≠ 0 := by exact_mod_cast D.q_pos.ne'
      rw [Int.add_ediv_of_dvd_left qi, Nat.cast_mul q, Int.mul_ediv_cancel_left _ hq,
        Int.cast_add, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · rw [Nat.cast_add]
      refine D.periodGrid z z0 hz _ (by omega) (by omega) (by omega) (by omega) qi
        fun c1 => isafe ?_
      have := dvd_sub D.L_nH (D.L_p.trans c1.1)
      rwa [show (n : ℤ) - H - (n - (probe q ℓ j0 : ℤ)) = probe q ℓ j0 - H by ring] at this
  · obtain ⟨u, hu⟩ := idvd
    have qi : (q : ℤ) ∣ probe q ℓ j0 := Int.natCast_dvd_natCast.2 ⟨u, hu⟩
    rw [D.leading _ (by omega) (by omega) (by omega) qi (Or.inl isafe)]
    exact inz

/-- The step `p` of a lifted smaller grade. -/
theorem low_step (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ}
    (L : Lifted X n e a H q ℓ P w) {t : ℤ} (t0 : -(e : ℤ) ≤ t)
    (t1 : t + (q * (ℓ * P) : ℕ) + a + w ≤ n + e) (qt : (q : ℤ) ∣ t)
    (st : Safe q ℓ H t ∨ t + (q * (ℓ * P) : ℕ) < n) :
    tabZ X n a w (t + (q * (ℓ * P) : ℕ)) = tabZ X n a w t := by
  have dv : ((q * (ℓ * P) : ℕ) : ℤ) ∣ t + (q * (ℓ * P) : ℕ) - t := by simp
  rw [L _ (by omega) t1 (dvd_add qt D.q_p) (st.imp (D.safe_congr dv).2 id),
    L t t0 (by omega) qt (st.imp id (by omega)), D.cls_add_p qt]

/-- **Safe lifts.** -/
theorem safeLifted [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w) :
    SafeLifted X n e a H q ℓ P r := by
  classical
  obtain ⟨i0, iL, iq, idvd, isafe, inz⟩ := D.probe_facts
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have F := D.firstSteps
  have := D.a_le
  have := D.e_lt
  have := D.e_lt_L
  have := D.a_lt
  have := D.R_lt
  have := D.R_old
  have := D.H_pos
  set i := probe q ℓ j0 with hi
  set p := q * (ℓ * P) with hp
  have pZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast p0
  have qi : (q : ℤ) ∣ i := Int.natCast_dvd_natCast.2 idvd
  have qp : (q : ℤ) ∣ p := D.q_p
  have qip : (q : ℤ) ∣ (i : ℤ) + p := dvd_add qi qp
  have safep : ∀ s : ℤ, Safe q ℓ H s → Safe q ℓ H (s + p) := fun s hs =>
    (D.safe_congr (by rw [← hp]; simp)).2 hs
  have iC : tabC Y n 0 i ≠ 0 := F.lead
  -- the leading value and the lower values of `C` are `p`-periodic at safe positions
  have Cstep : ∀ z ≤ r, ∀ s : ℤ, -(e : ℤ) ≤ s → s + p < n → (q : ℤ) ∣ s → s + p + z ≤ n + e →
      Safe q ℓ H s →
      s + z ≠ 0 → tabC Y n z (s + p) = tabC Y n z s := by
    intro z hz s s0 s1 qs sz ss sne
    rcases Nat.eq_zero_or_pos z with rfl | z0
    · replace sne : s ≠ 0 := fun c1 => sne (by omega)
      have sp : s + p ≠ 0 := fun e0 => sne (by omega)
      rw [D.leading _ (by omega) s1 sp (dvd_add qs qp) (Or.inl (safep _ ss)),
        D.leading _ s0 (by omega) sne qs (Or.inl ss)]
      congr 1
      have hq : (q : ℤ) ≠ 0 := by exact_mod_cast D.q_pos.ne'
      rw [Int.add_ediv_of_dvd_left qs, hp, Nat.cast_mul q, Int.mul_ediv_cancel_left _ hq,
        Int.cast_add, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · exact D.periodSafe z z0 (by omega) s s0 (by rw [← hp]; omega) (by rw [← hp]; omega)
        (by omega) ss (Or.inl (by omega))
  have Cstep' : ∀ z, 1 ≤ z → z ≤ r → ∀ s : ℤ, -(e : ℤ) ≤ s → s + p ≤ n → s + p + z ≤ n + e →
      s + z ≠ 0 → Safe q ℓ H s →
      tabC Y n z (s + p) = tabC Y n z s := fun z z1 hz s s0 s1 sz s0z ss =>
    D.periodSafe z z1 (by omega) s s0 s1 sz s0z ss (Or.inl (by omega))
  -- the step of a smaller grade
  have lowStep : ∀ z, 1 ≤ z → z ≤ r → q ∣ z → ∀ t : ℤ, -(e : ℤ) ≤ t →
      t + p + a + (r - z : ℕ) ≤ n + e → (q : ℤ) ∣ t → (Safe q ℓ H t ∨ t + p < n) →
      tabZ X n a (r - z) (t + p) = tabZ X n a (r - z) t := fun z z1 hz qz t t0 t1 qt st =>
    D.low_step (low (r - z) (by omega) (by rwa [show r - (r - z) = z by omega])) t0
      (by rw [← hp]; exact t1) qt (by rw [← hp]; exact st)
  have qz : ∀ z ≤ r, ∀ s : ℤ, tabC Y n z s ≠ 0 → q ∣ z := fun z hz s hs =>
    (D.C_support (by omega) hs).2
  have both := fun (u v : ℤ) => F.safe_both (r := r) hr off (u := u) (v := v)
  -- the anchor, from the two comparisons with the literal zero
  have anchor : tabZ X n a r (i + p) = tabZ X n a r i := by
    have h1 := both i 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qi
      (dvd_zero _) (Or.inr isafe) (Or.inl rfl)
    have h2 := both (i + p) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qip
      (dvd_zero _) (Or.inr (safep _ isafe)) (Or.inl rfl)
    have h := congrArg₂ (· - ·) h1 h2
    simp only [sub_zero, add_zero] at h
    rw [← sum_sub_distrib, sum_eq_single 0] at h
    · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
      have C0 : tabC Y n 0 (i + p) = tabC Y n 0 i := by
        have := F.anchor 0 (Nat.zero_le _)
        rwa [Nat.cast_add] at this
      rw [C0] at h
      have : tabC Y n 0 i * (tabZ X n a r (i + p) - tabZ X n a r i) = 0 := by
        linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left iC)
    · intro z hz hz0
      have hzr := mem_range.1 hz
      have z1 : 1 ≤ z := by omega
      have Ci : tabC Y n z (i + p) = tabC Y n z i := by
        have := F.anchor z (by omega)
        rwa [Nat.cast_add] at this
      rw [Ci]
      by_cases hC : tabC Y n z i = 0 ∧ tabC Y n z 0 = 0
      · rw [hC.1, hC.2]
        ring
      have q_z : q ∣ z := by
        rcases not_and_or.1 hC with c | c
        · exact qz z (by omega) _ c
        · exact qz z (by omega) _ c
      have qz' : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 q_z
      have e1 := lowStep z z1 (by omega) q_z i (by omega) (by omega) qi (Or.inr (by omega))
      have e2 := lowStep z z1 (by omega) q_z (i + z) (by omega) (by omega) (dvd_add qi qz')
        (Or.inr (by omega))
      rw [show (i : ℤ) + p + z = i + z + p by ring, e1, e2]
      ring
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  -- the common landing subtraction
  have near : ∀ j : ℤ, -(e : ℤ) ≤ j → j + a + r + i + p ≤ n + e → (q : ℤ) ∣ j →
      Safe q ℓ H j → tabZ X n a r (j + p) = tabZ X n a r j := by
    intro j j0' hj qj sj
    have jp : j + p < n := by omega
    have h1 := both (i + p) j (by omega) (by omega) j0' (by omega) (by omega) (by omega) qip qj
      (Or.inr (safep _ isafe)) (Or.inr sj)
    have h2 := both i (j + p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qi
      (dvd_add qj qp) (Or.inr isafe) (Or.inr (safep _ sj))
    have h := congrArg₂ (· - ·) h1 h2
    simp only [sub_zero] at h
    rw [← sum_sub_distrib, sum_eq_single 0] at h
    · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
      have C0 : tabC Y n 0 (i + p) = tabC Y n 0 i := by
        have := F.anchor 0 (Nat.zero_le _)
        rwa [Nat.cast_add] at this
      have other : (tabC Y n 0 j - tabC Y n 0 (j + p))
          * (tabZ X n a r i - tabZ X n a r (i + (j + p))) = 0 := by
        by_cases j00 : j = 0
        · subst j00
          rw [zero_add, anchor, sub_self, mul_zero]
        · rw [Cstep 0 (by omega) j j0' jp qj (by omega) sj (by omega), sub_self, zero_mul]
      rw [C0, anchor, show (i : ℤ) + p + j = i + (j + p) by ring] at h
      have : tabC Y n 0 i * (tabZ X n a r j - tabZ X n a r (j + p)) = 0 := by
        linear_combination h - other
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left iC)).symm
    · intro z hz hz0
      have hzr := mem_range.1 hz
      have z1 : 1 ≤ z := by omega
      have Ci : tabC Y n z (i + p) = tabC Y n z i := by
        have := F.anchor z (by omega)
        rwa [Nat.cast_add] at this
      by_cases jz : j + z = 0
      · -- at the axis the two older factors multiply a vanishing difference
        have q_z : q ∣ z := Int.natCast_dvd_natCast.1 (by
          rw [show (z : ℤ) = -j by omega]
          exact qj.neg_right)
        have e1 := lowStep z z1 (by omega) q_z j j0' (by omega) qj (Or.inl sj)
        have e2 := lowStep z z1 (by omega) q_z i (by omega) (by omega) qi (Or.inr (by omega))
        rw [Ci, show (i : ℤ) + p + j + z = i + p by omega,
          show (i : ℤ) + (j + p) + z = i + p by omega, e1, e2]
        ring
      rw [Ci, Cstep' z z1 (by omega) j j0' (by omega) (by omega) jz sj,
        show (i : ℤ) + p + j + z = i + (j + p) + z by ring]
      by_cases hC : tabC Y n z i = 0 ∧ tabC Y n z j = 0
      · rw [hC.1, hC.2]
        ring
      have q_z : q ∣ z := by
        rcases not_and_or.1 hC with c | c
        · exact qz z (by omega) _ c
        · exact qz z (by omega) _ c
      have e1 := lowStep z z1 (by omega) q_z j j0' (by omega) qj (Or.inl sj)
      have e2 := lowStep z z1 (by omega) q_z i (by omega) (by omega) qi (Or.inr (by omega))
      rw [e1, e2]
      ring
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  -- ascent through a split at a higher safe start
  have step : ∀ j : ℤ, -(e : ℤ) ≤ j → j + a + r + p ≤ n + e → (q : ℤ) ∣ j →
      Safe q ℓ H j → tabZ X n a r (j + p) = tabZ X n a r j := by
    suffices H' : ∀ k : ℕ, ∀ j : ℤ, (j + e).toNat = k → -(e : ℤ) ≤ j → j + a + r + p ≤ n + e →
        (q : ℤ) ∣ j → Safe q ℓ H j → tabZ X n a r (j + p) = tabZ X n a r j from
      fun j => H' (j + e).toNat j rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk hj hfit qj sj
      by_cases hjN : j + a + r + i + p ≤ n + e
      · exact near j hj hjN qj sj
      have qle : q ≤ p := qL.trans Lp
      have := D.e_lt
      have hjn : j ≤ n := by omega
      -- a split of the start into two safe positions
      obtain ⟨s, s0, sL, qs, ss, sv, v0, hC⟩ : ∃ s : ℕ, 0 < s ∧ s ≤ q * ℓ ∧ q ∣ s ∧
          Safe q ℓ H s ∧ Safe q ℓ H (j - s) ∧ -(e : ℤ) ≤ j - s ∧
          tabC Y n 0 s + tabC Y n 0 (j - s + p) ≠ 0 := by
        by_cases hjL : ((q * ℓ : ℕ) : ℤ) < j
        · obtain ⟨s, s0, sL, qs, ss, sv, hC⟩ := FirstSteps.split_of_cycle (M := ℓ) (H0 := h)
            (L := q * ℓ) (H := H) (n := n) (Y := Y) rfl D.q_pos D.H_eq c D.odd D.least
            (fun t t0 t1 qt st => by
              have tn : t < n := lt_of_le_of_ne t1 fun e0 => st <| by
                rw [e0]; exact D.L_nH
              exact D.leading t (by omega) tn (by omega) qt (Or.inl st))
            hjL hjn qj sj
          have qs' : (q : ℤ) ∣ s := Int.natCast_dvd_natCast.2 qs
          have hqs : q ≤ s := Nat.le_of_dvd s0 qs
          have := D.e_lt
          have tn : j - s + p < n := by omega
          refine ⟨s, s0, sL, qs, ss, sv, by omega, ?_⟩
          rwa [Cstep 0 (by omega) (j - s) (by omega) tn (dvd_sub qj qs') (by omega) sv (by omega)]
        -- below the modulus the probe range is left only when `p = L` and `j₀ = 0`
        push Not at hjL
        have j00 : j0 = 0 := by
          by_contra j00
          have ij : i = j0 := by rw [hi, probe, ite_eq_right j00]
          have := D.j0_lt
          omega
        have iL : i = q * ℓ := by rw [hi, probe, ite_eq_left j00]
        have pL : p = q * ℓ := by
          have two : 2 ≤ P → 2 * (q * ℓ) ≤ p := fun hP => by
            calc 2 * (q * ℓ) ≤ P * (q * ℓ) := Nat.mul_le_mul_right _ hP
              _ = p := by rw [hp]; ring
          have : P < 2 := by
            by_contra hP
            have := two (by omega)
            omega
          have P1 : P = 1 := by
            have := NeZero.pos P
            omega
          rw [hp, P1, mul_one]
        have c0 : c 0 ≠ 0 := by
          have := D.c_j0
          rwa [j00, Nat.zero_div, Nat.cast_zero] at this
        have qLz : (q : ℤ) ∣ ((q * ℓ : ℕ) : ℤ) := D.q_L
        have qv : (q : ℤ) ∣ j - (q * ℓ : ℕ) := dvd_sub qj qLz
        have v0 : -(e : ℤ) ≤ j - (q * ℓ : ℕ) := by omega
        have sv : Safe q ℓ H (j - (q * ℓ : ℕ)) :=
          (D.safe_congr (show ((p : ℕ) : ℤ) ∣ j - (q * ℓ : ℕ) - j by
            rw [pL, show j - ((q * ℓ : ℕ) : ℤ) - j = -((q * ℓ : ℕ) : ℤ) by ring]
            exact (dvd_refl _).neg_right)).2 sj
        have sL : Safe q ℓ H (q * ℓ : ℕ) := by
          rw [← iL]
          exact isafe
        have CL : tabC Y n 0 (q * ℓ : ℕ) ≠ 0 := by
          rw [← iL]
          exact iC
        refine ⟨q * ℓ, Nat.mul_pos D.q_pos (NeZero.pos ℓ), le_rfl, dvd_mul_right q ℓ, sL, sv,
          v0, ?_⟩
        rw [show j - ((q * ℓ : ℕ) : ℤ) + p = j by omega]
        rcases hjL.lt_or_eq with lt | eq
        · have Cj : tabC Y n 0 j = 0 := by
            have vneg : j - (q * ℓ : ℕ) < 0 := by omega
            have h1 := Cstep 0 (by omega) _ v0 (by omega) qv (by omega) sv (by omega)
            rw [show j - ((q * ℓ : ℕ) : ℤ) + p = j by omega] at h1
            rw [h1]
            exact zent_neg_right Y (by simpa using vneg)
          rwa [Cj, add_zero]
        · rw [eq, ← two_mul]
          exact mul_ne_zero two_ne_zero CL
      have qs' : (q : ℤ) ∣ s := Int.natCast_dvd_natCast.2 qs
      have hqs : q ≤ s := Nat.le_of_dvd s0 qs
      set v : ℤ := j - s with hv
      have qv : (q : ℤ) ∣ v := dvd_sub qj qs'
      have qvp : (q : ℤ) ∣ v + p := dvd_add qv qp
      have svp : Safe q ℓ H (v + p) := safep _ sv
      have prev : tabZ X n a r (v + p) = tabZ X n a r v :=
        ih (v + e).toNat (by omega) v rfl v0 (by omega) qv sv
      have h1 := both s v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qs' qv
        (Or.inr ss) (Or.inr sv)
      have h2 := both s (v + p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        qs' qvp (Or.inr ss) (Or.inr svp)
      have h := congrArg₂ (· - ·) h2 h1
      simp only [sub_zero] at h
      rw [← sum_sub_distrib, sum_eq_single 0] at h
      · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
        have vn : v + p < n := by omega
        have other : (tabC Y n 0 (v + p) - tabC Y n 0 v)
            * (tabZ X n a r s - tabZ X n a r j) = 0 := by
          by_cases v00 : v = 0
          · rw [show (s : ℤ) = j by omega, sub_self, mul_zero]
          · rw [Cstep 0 (by omega) v v0 vn qv (by omega) sv (by omega), sub_self, zero_mul]
        rw [prev, show (s : ℤ) + (v + p) = j + p by omega, show (s : ℤ) + v = j by omega] at h
        have : (tabC Y n 0 s + tabC Y n 0 (v + p))
            * (tabZ X n a r (j + p) - tabZ X n a r j) = 0 := by
          linear_combination -h + other
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hC)
      · intro z hz hz0
        have hzr := mem_range.1 hz
        have z1 : 1 ≤ z := by omega
        by_cases vz : v + z = 0
        · have q_z : q ∣ z := Int.natCast_dvd_natCast.1 (by
            rw [show (z : ℤ) = -v by omega]
            exact qv.neg_right)
          have e1 := lowStep z z1 (by omega) q_z v (by omega) (by omega) qv (Or.inl sv)
          have e2 := lowStep z z1 (by omega) q_z s (by omega) (by omega) qs' (Or.inl ss)
          rw [show (s : ℤ) + (v + p) + z = s + p by omega, show (s : ℤ) + v + z = s by omega, e1,
            e2]
          ring
        rw [Cstep' z z1 (by omega) v (by omega) (by omega) (by omega) vz sv,
          show (s : ℤ) + (v + p) + z = j + z + p by omega,
          show (s : ℤ) + v + z = j + z by omega]
        by_cases hC' : tabC Y n z s = 0 ∧ tabC Y n z v = 0
        · rw [hC'.1, hC'.2]
          ring
        have q_z : q ∣ z := by
          rcases not_and_or.1 hC' with c | c
          · exact qz z (by omega) _ c
          · exact qz z (by omega) _ c
        have qz' : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 q_z
        have e1 := lowStep z z1 (by omega) q_z v (by omega) (by omega) qv (Or.inl sv)
        rw [e1]
        by_cases land : Safe q ℓ H (j + z) ∨ j + z + p < n
        · rw [lowStep z z1 (by omega) q_z (j + z) (by omega) (by omega) (dvd_add qj qz') land]
          ring
        -- the landing is the axis, where the two coefficients cancel
        push Not at land
        obtain ⟨unsafe_, top⟩ := land
        have unsafe' : ((q * ℓ : ℕ) : ℤ) ∣ j + z + p - H := by
          unfold Safe at unsafe_
          have := dvd_add (not_not.1 unsafe_) D.L_p
          rwa [← hp, show j + z - H + p = j + z + p - H by ring] at this
        have atn : j + z + p = n := by
          have d := dvd_sub unsafe' D.L_nH
          rw [show j + z + p - H - ((n : ℤ) - H) = j + z + p - n by ring] at d
          have lt : j + z + p - n < (q * ℓ : ℕ) := by omega
          have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) lt d
          omega
        have cancel : tabC Y n z s + tabC Y n z v = 0 := by
          rw [← Cstep' z z1 (by omega) v (by omega) (by omega) (by omega) vz sv,
            D.C_reflect z (v + p),
            show (n : ℤ) - z - (v + p) = s by omega, add_neg_cancel]
        linear_combination (tabZ X n a (r - z) (j + z) - tabZ X n a (r - z) (j + z + p)) * cancel
      · intro h
        exact absurd (mem_range.2 (by omega)) h
  -- from the step to the lifts
  intro s s0 s1 qs ss
  obtain ⟨b1, b2, b3⟩ := D.rep_bounds (cls q (ℓ * P) s)
  have dv := D.rep_cls (s := s) qs
  rw [← hp] at b2 dv
  unfold cycW
  refine eq_of_step pZ (tabZ X n a r) (-(e : ℤ)) (n + e - a - r)
    (fun t => (q : ℤ) ∣ t ∧ Safe q ℓ H t) (fun x y dv => ?_) (fun t t0 t1 ht => ?_) s0 (by omega)
    (by omega) (by omega) dv ⟨qs, ss⟩
  · refine and_congr ?_ (D.safe_congr (by rwa [← hp]))
    have := qp.trans dv
    exact ⟨fun h => by simpa using dvd_sub h this, fun h => by simpa using dvd_add this h⟩
  · exact step t t0 (by omega) ht.1 ht.2

end StopData

end SkewExistenceAyb.OriginalStop
