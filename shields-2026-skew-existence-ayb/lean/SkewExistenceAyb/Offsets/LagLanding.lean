/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.LateExtension

/-!
# `eq:reflected-landing`: the inactive dates, before any change

In the proof of `lem:lag-slice` a list may differ from its value at zero on the class
`J ≡ H` only at an active date `J = H + x`.  At an inactive unsafe date the argument of
`lem:late-extension` applies without the anchor `eq:late-anchor`, that is before any change of
variable.

* `inactive_landing`: at an unsafe date with `x 0 J = 0` the new list takes its value at zero.
* `active_of_ne`: a difference at an unsafe date forces the date to be active.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.Layers

variable {K : Type*} [Field K] [CharZero K] (L : Late K)

theorem inactive_near_period (i : ℤ)
    (hi : L.Unsafe i) (hI : (L.m : ℤ) + L.H - i < L.p) (w₀ : ℕ) (hw₀ : w₀ < L.R)
    (hw₀0 : 0 < w₀) (hx : L.x w₀ i ≠ 0) (s₀ : ℕ) (hs₀ : (s₀ : ℤ) * L.P = (L.m : ℤ) + L.H - i) :
    Function.Periodic (L.cyc (L.R + L.v - w₀)) s₀ := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  obtain ⟨Id, IP, il, ib⟩ := hi.facts
  have hQ := L.hQ
  have hQm := L.hQm
  have hpQ : L.p ≤ L.Q := Nat.le_of_dvd hQ L.hpQ
  have hbp := L.hbp
  have k0 := L.k_pos
  have haR := L.haR
  have haR' := L.haR'
  have hvb := L.hvb
  have heb := L.heb
  obtain ⟨-, hPw₀, -⟩ := L.x_supp w₀ hw₀ i hx
  have hw₀P : L.P ≤ w₀ := Nat.le_of_dvd hw₀0 hPw₀
  set I : ℤ := (L.m : ℤ) + L.H - i with hIdef
  set i' : ℤ := L.H + I - w₀ with hi'def
  have hi' : L.Unsafe i' := by
    refine ⟨by omega, by omega, ?_⟩
    rw [show i' - (L.H : ℤ) = I - w₀ by omega]
    exact dvd_sub Id (Int.natCast_dvd_natCast.2 hPw₀)
  have hI' : (L.p : ℤ) ≤ (L.m : ℤ) + L.H - i' := by omega
  have x0' : L.x 0 i' = 0 := by
    by_contra h
    have := (L.x_lead i' h).2.1
    omega
  have settled := L.far_inactive i' hi' hI' (Or.inl x0')
  have x0 : L.x 0 i' = 0 := by
    by_contra h
    have := (L.x_lead i' h).2.1
    omega
  have skew : L.x w₀ i' = -L.x w₀ i := by
    rw [hi'def, L.x_skew w₀ hw₀ I]
    congr 2
    omega
  -- the list of the costs
  have Δ0 : ¬ L.P ∣ L.R + L.v := by
    intro h
    apply L.hbu
    have h1 := Int.natCast_dvd_natCast.2 (dvd_trans (dvd_trans L.hbl L.hlP) h)
    rw [Nat.cast_add] at h1
    exact dvd_sub h1 (Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlH))
  set v₀ := (L.R + L.v) % L.P with hv₀
  set T := (L.R + L.v) / L.P with hT
  have Δeq : v₀ + L.P * T = L.R + L.v := Nat.mod_add_div _ _
  have v₀P : v₀ < L.P := Nat.mod_lt _ P0
  have v₀0 : 0 < v₀ := Nat.pos_of_ne_zero fun h => Δ0 (Nat.dvd_of_mod_eq_zero h)
  set k := L.p / L.P with hk
  have : NeZero k := ⟨k0.ne'⟩
  set c : ℕ → K := fun α => if L.P * α < L.R then L.x (L.P * α) i' else 0 with hc
  set sh : ℕ → ZMod k := fun α => (((I - w₀ + L.P * α) / L.P : ℤ) : ZMod k) with hsh
  set F : ℕ → ZMod k → K := fun γ y =>
    if v₀ + L.P * γ < L.R then L.cyc (v₀ + L.P * γ) y.val else 0 with hF
  have cyc_cast : ∀ (z y : ℕ), L.cyc z ((y : ZMod k)).val = L.cyc z y := fun z y => by
    rw [ZMod.val_natCast]
    exact (L.cyc_periodic z).map_mod_nat y
  have eqs : ∀ n ≤ T, ∃ γ : K, ∀ y : ZMod k,
      ∑ q ∈ antidiagonal n, c q.1 * (F q.2 (y + sh q.1) - F q.2 y) = γ := by
    intro n hn
    refine ⟨0, fun y => ?_⟩
    set r := v₀ + L.P * n with hr
    set j : ℤ := L.j₀ + y.val * L.P with hj
    have yk : y.val < k := ZMod.val_lt y
    have jp : j < L.p := L.class_lt_p y.val yk
    have j0 : 0 ≤ j := by positivity
    have rΔ : r ≤ L.R + L.v := by
      have : L.P * n ≤ L.P * T := Nat.mul_le_mul_left _ hn
      omega
    -- the equation of total `r` at the mirrored date
    have equation : ∑ w ∈ (range (r + 1)).filter (· < L.R),
        L.x w i' * (L.C (r - w) j - L.C (r - w) (j + i' - L.H + w)) = 0 := by
      rcases lt_or_eq_of_le hn with h | h
      · have rR : r < L.R := by
          have : L.P * (n + 1) ≤ L.P * T := Nat.mul_le_mul_left _ h
          rw [mul_add, mul_one] at this
          omega
        rw [filter_true_of_mem fun w hw => by rw [mem_range] at hw; omega]
        have rd : (L.P : ℤ) ∣ (L.R : ℤ) + L.v - r := by
          have : (L.R : ℤ) + L.v - r = L.P * ((T : ℤ) - n) := by
            have e1 : ((L.R : ℤ) + L.v) = v₀ + L.P * T := by exact_mod_cast Δeq.symm
            rw [e1, hr]; push_cast; ring
          rw [this]
          exact dvd_mul_right _ _
        by_cases hk' : (L.m : ℤ) + L.H + L.H - i' - j - r ≤ L.m + L.H
        · exact L.early r rR rd i' hi'.pos hi'.lt hi'.dvd j (L.class_mem _) j0 jp (by omega) hk'
        refine sum_eq_zero fun w hw => ?_
        rw [mem_range] at hw
        have : L.x w i' = 0 := by
          by_contra h
          have := (L.x_supp w (by omega) i' h).2.2
          omega
        rw [this, zero_mul]
      · have rR : r = L.R + L.v := by rw [hr, h, Δeq]
        have e : (range (r + 1)).filter (· < L.R) = range L.R := by
          ext w
          simp only [mem_filter, mem_range]
          omega
        rw [e, rR]
        have h := L.residual i' hi' j (L.class_mem _) j0 (by omega)
        rw [settled, sub_self, mul_zero, zero_add] at h
        exact h
    -- only the multiples of `Π` contribute
    have reindex : ∑ w ∈ (range (r + 1)).filter (· < L.R),
          L.x w i' * (L.C (r - w) j - L.C (r - w) (j + i' - L.H + w))
        = ∑ α ∈ range (n + 1), if L.P * α < L.R then
            L.x (L.P * α) i' * (L.C (r - L.P * α) j - L.C (r - L.P * α) (j + i' - L.H + (L.P * α :
                ℕ)))
          else 0 := by
      rw [← sum_filter]
      symm
      refine sum_bij_ne_zero (fun α _ _ => L.P * α) (fun α hα _ => ?_)
        (fun a _ _ a' _ _ h => Nat.eq_of_mul_eq_mul_left P0 h) (fun w hw hne => ?_)
        fun α _ _ => rfl
      · rw [mem_filter, mem_range] at hα ⊢
        have : L.P * α ≤ L.P * n := Nat.mul_le_mul_left _ (by omega)
        exact ⟨by omega, hα.2⟩
      · rw [mem_filter, mem_range] at hw
        have hxw : L.x w i' ≠ 0 := left_ne_zero_of_mul hne
        obtain ⟨α, rfl⟩ := (L.x_supp w hw.2 i' hxw).2.1
        have hα : α < n + 1 := by
          by_contra h
          have : L.P * (n + 1) ≤ L.P * α := Nat.mul_le_mul_left _ (by omega)
          rw [mul_add, mul_one] at this
          omega
        exact ⟨α, mem_filter.2 ⟨mem_range.2 hα, hw.2⟩, hne, rfl⟩
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have each : ∀ α ∈ range (n + 1), c α * (F (n - α) (y + sh α) - F (n - α) y)
        = -(if L.P * α < L.R then
            L.x (L.P * α) i' * (L.C (r - L.P * α) j - L.C (r - L.P * α) (j + i' - L.H + (L.P * α :
                ℕ)))
          else 0) := by
      intro α hα
      rw [mem_range] at hα
      simp only [hc]
      split_ifs with hαR
      swap
      · simp
      by_cases hxα : L.x (L.P * α) i' = 0
      · simp [hxα]
      have hle : L.P * α ≤ L.P * n := Nat.mul_le_mul_left _ (by omega)
      have hz : v₀ + L.P * (n - α) = r - L.P * α := by
        rw [Nat.mul_sub]; omega
      have hzR : r - L.P * α < L.R := by
        by_contra h
        have h1 : L.P * α < L.P := by omega
        have : α = 0 := by
          by_contra h2
          have : L.P * 1 ≤ L.P * α := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [this, mul_zero] at hxα
        exact hxα x0
      have hz0 : 0 < r - L.P * α := by omega
      have hzd : (L.P : ℤ) ∣ (L.R : ℤ) + L.v - ((r - L.P * α : ℕ) : ℤ) := by
        have : (L.R : ℤ) + L.v - ((r - L.P * α : ℕ) : ℤ) = L.P * ((T : ℤ) - n + α) := by
          have e1 : ((L.R : ℤ) + L.v) = v₀ + L.P * T := by exact_mod_cast Δeq.symm
          rw [e1, Nat.cast_sub (by omega), hr]; push_cast; ring
        rw [this]
        exact dvd_mul_right _ _
      obtain ⟨-, -, hpos⟩ := L.x_supp _ hαR i' hxα
      have sd : (L.P : ℤ) ∣ I - w₀ + (L.P * α : ℕ) := by
        refine dvd_add (dvd_sub Id (Int.natCast_dvd_natCast.2 hPw₀)) ?_
        exact Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)
      obtain ⟨s, hs⟩ := sd
      have hsv : I - w₀ + (L.P * α : ℕ) = i' - L.H + (L.P * α : ℕ) := by omega
      have s0 : 0 ≤ s := by
        by_contra h
        have : (L.P : ℤ) * s ≤ L.P * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      lift s to ℕ using s0
      have shα : sh α = (s : ZMod k) := by
        simp only [hsh]
        rw [Nat.cast_mul] at hs
        rw [hs, Int.mul_ediv_cancel_left _ (by omega), Int.cast_natCast]
      have e : j + i' - L.H + (L.P * α : ℕ) = L.j₀ + ((y.val + s : ℕ) : ℤ) * L.P := by
        rw [hj, Nat.cast_add, add_mul, mul_comm (s : ℤ), ← hs, hsv]; ring
      have fit1 : (L.j₀ : ℤ) + y.val * L.P ≤ (L.m : ℤ) + L.H + L.e - (r - L.P * α : ℕ) := by
        rw [← hj]; omega
      have fit2 : (L.j₀ : ℤ) + ((y.val + s : ℕ) : ℤ) * L.P
          ≤ (L.m : ℤ) + L.H + L.e - (r - L.P * α : ℕ) := by
        rw [← e]; omega
      have F1 : F (n - α) y = L.C (r - L.P * α) j := by
        simp only [hF, hz, ite_eq_left hzR]
        exact (L.eq_cyc _ hz0 hzR hzd _ fit1).symm
      have F2 : F (n - α) (y + sh α) = L.C (r - L.P * α) (j + i' - L.H + (L.P * α : ℕ)) := by
        simp only [hF, hz, ite_eq_left hzR]
        rw [e, L.eq_cyc _ hz0 hzR hzd _ fit2, shα,
          show y + (s : ZMod k) = ((y.val + s : ℕ) : ZMod k) by
            rw [Nat.cast_add, ZMod.natCast_zmod_val], cyc_cast]
      rw [F1, F2]; ring
    rw [sum_congr rfl each, sum_neg_distrib, ← reindex, equation, neg_zero]
  -- the product rule
  obtain ⟨α₀, hα₀⟩ := hPw₀
  have α₀T : α₀ ≤ T := by
    by_contra h
    have : L.P * (T + 1) ≤ L.P * α₀ := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  have hz₀ : v₀ + L.P * (T - α₀) = L.R + L.v - w₀ := by
    have : L.P * α₀ ≤ L.P * T := Nat.mul_le_mul_left _ α₀T
    rw [Nat.mul_sub]; omega
  have hz₀R : L.R + L.v - w₀ < L.R := by omega
  have cα : c α₀ = -L.x w₀ i := by
    simp only [hc, ← hα₀, ite_eq_left hw₀, skew]
  have shα : sh α₀ = (s₀ : ZMod k) := by
    have : (L.P : ℤ) * α₀ = w₀ := by exact_mod_cast hα₀.symm
    simp only [hsh, this, sub_add_cancel]
    rw [← hs₀, Int.mul_ediv_cancel _ (by omega), Int.cast_natCast]
  intro y
  have h := SkewExistenceAyb.mul_diff_eq_zero c sh F T eqs (a := α₀) (b := T - α₀) (by omega) (y :
      ZMod k)
  rw [cα, shα] at h
  have h2 := (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hx)
  simp only [hF, hz₀, ite_eq_left hz₀R] at h2
  rw [sub_eq_zero, ← Nat.cast_add, cyc_cast, cyc_cast] at h2
  exact h2

theorem inactive_landing (i : ℤ) (hi : L.Unsafe i) (x0 : L.x 0 i = 0) :
    L.W i = L.W 0 := by
  by_cases hI : (L.p : ℤ) ≤ (L.m : ℤ) + L.H - i
  · exact L.far_inactive i hi hI (Or.inl x0)
  push Not at hI
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  obtain ⟨Id, IP, il, ib⟩ := hi.facts
  have hQ := L.hQ
  have hpQ : L.p ≤ L.Q := Nat.le_of_dvd hQ L.hpQ
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) * L.P = (L.m : ℤ) + L.H - i := by
    obtain ⟨q, hq⟩ := Id
    have q0 : 0 ≤ q := by
      by_contra h
      have : (L.P : ℤ) * q ≤ L.P * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    lift q to ℕ using q0
    exact ⟨q, by rw [hq, mul_comm]⟩
  have s₀0 : 0 < s₀ := by
    rcases Nat.eq_zero_or_pos s₀ with h | h
    · rw [h] at hs₀; simp at hs₀; omega
    · exact h
  set k := L.p / L.P with hk
  set g := Nat.gcd k s₀ with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ s₀0
  -- the positions of the shorter cycle lie below `I`
  have fit : ∀ y < g, (L.j₀ : ℤ) + y * L.P < (L.m : ℤ) + L.H - i := by
    intro y hy
    have h1 : g ≤ s₀ := Nat.le_of_dvd s₀0 (Nat.gcd_dvd_right _ _)
    have h2 : (y + 1) * L.P ≤ s₀ * L.P := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at h2
    have : L.j₀ + y * L.P < s₀ * L.P := by omega
    rw [← hs₀]
    exact_mod_cast this
  have res : ∀ y ∈ range g,
      L.β * (L.W i - L.W 0) + ∑ w ∈ range L.R, L.x w i *
        (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
          - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) = 0 := fun y hy =>
    L.residual i hi _ (L.class_mem y) (by positivity) (fit y (mem_range.1 hy))
  have total := sum_eq_zero res
  rw [sum_add_distrib, sum_const, card_range, sum_comm] at total
  have z : ∑ w ∈ range L.R, ∑ y ∈ range g, L.x w i *
      (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
        - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [mem_range] at hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp [x0]
    refine L.mean_zero i w hw hw0 _ (fun hx => ?_) fun y hy => L.shift_fit hi y (fit y hy)
    have p1 := inactive_near_period L i hi hI w hw hw0 hx s₀ hs₀
    have p2 := L.cyc_periodic (L.R + L.v - w)
    exact periodic_gcd k s₀ p2 p1
  rw [z, add_zero, nsmul_eq_mul] at total
  have := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 g0.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left L.hβ)

/-- **`eq:reflected-landing`**: an unsafe date at which the new list differs from its value at
zero is an active date of the old leading list. -/
theorem active_of_ne {i : ℤ} (hi : L.Unsafe i) (ne : L.W i ≠ L.W 0) : L.x 0 i ≠ 0 :=
  fun x0 => ne (inactive_landing L i hi x0)

/-- The hypotheses of `inactive_landing` hold at an inactive unsafe date. -/
theorem inactive_landing_witness :
    ∃ (L : Late ℚ) (i : ℤ), L.Unsafe i ∧ L.x 0 i = 0 ∧ ∃ j, L.x 0 j ≠ 0 := by
  refine ⟨LateWitness.late, 2, ⟨by norm_num, by decide, by decide⟩, ?_,
    _, LateWitness.late.x_least⟩
  by_contra h
  have := (LateWitness.late.x_lead 2 h).2.1
  revert this
  decide

end SkewExistenceAyb.Offsets
