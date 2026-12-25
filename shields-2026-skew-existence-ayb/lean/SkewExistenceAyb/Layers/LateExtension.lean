/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# Extension across the earlier grid

`lem:late-extension`, on the coefficient lists.  `Late` is the data of `subsec:earlier-grid` at one
grade `v` of the new layer: the old carrier lists `x^w`, the opposite lists `C^z` and the new list
`W = W^v`, with `eq:late-full`, the earlier equations, the earlier `p`-steps and one of the two
probes.  Once the new list is anchored at `H + Q`, it takes its value at zero at every unsafe
proper date.
-/

namespace SkewExistenceAyb.Layers

open Finset

variable {K : Type*} [Field K]

/-- The data of `subsec:earlier-grid` at one grade `v` of the new layer.  Here `n = m + H`, the
new layer sits at carrier cost `R = H + a`, the tested cost is `Δ = R + v`, and `j₀` is the probe
residue modulo `Π`. -/
structure Late (K : Type*) [Field K] where
  m : ℕ
  H : ℕ
  e : ℕ
  b : ℕ
  l : ℕ
  P : ℕ
  p : ℕ
  t : ℕ
  Q : ℕ
  R : ℕ
  v : ℕ
  j₀ : ℕ
  β : K
  x : ℕ → ℤ → K
  C : ℕ → ℤ → K
  W : ℤ → K
  hbl : b ∣ l
  hlH : l ∣ H
  hlt : l ∣ t
  hlP : l ∣ P
  hPp : P ∣ p
  hpm : p ∣ m
  hpQ : p ∣ Q
  ht : 0 < t
  htl : t + l ≤ P
  hbp : b ≤ p
  hQ : 0 < Q
  hQm : Q + 2 * p ≤ m
  hv : 0 < v
  hvb : v < b
  heb : e < b
  /-- `0 ≤ e - a < b` with `a = R - H`. -/
  haR : R ≤ H + e
  haR' : H + e < R + b
  hRe : e < R
  /-- `b ∤ u` with `u = Δ - H`. -/
  hbu : ¬ (b : ℤ) ∣ (R : ℤ) + v - H
  x_supp : ∀ w < R, ∀ j, x w j ≠ 0 → (P : ℤ) ∣ j - H ∧ P ∣ w ∧ 0 < j - H + w
  x_lead : ∀ j, x 0 j ≠ 0 → (p : ℤ) ∣ j - H ∧ (Q : ℤ) ≤ j - H ∧ j - H ≤ (m : ℤ) - Q
  x_least : x 0 (H + Q) ≠ 0
  x_skew : ∀ w < R, ∀ I : ℤ, x w (H + I - w) = -x w (m + H - I)
  /-- The lists before the lag have both exponents on `l`. -/
  C_early : ∀ z < t, ∀ y, C z y ≠ 0 → l ∣ z
  /-- The earlier `p`-steps on the probe class, over the fitting interval. -/
  C_step : ∀ z, 0 < z → z < R → (P : ℤ) ∣ (R : ℤ) + v - z → ∀ y : ℤ, (P : ℤ) ∣ y - j₀ →
    -(e : ℤ) ≤ y → y + p ≤ (m : ℤ) + H + e - z → C z (y + p) = C z y
  /-- One of the two probes. -/
  probe :
    (j₀ = 0 ∧ ¬ P ∣ H ∧ C 0 0 = 0 ∧
        (∀ j : ℤ, 0 < j → j < (m : ℤ) + H → (P : ℤ) ∣ j → C 0 j = β) ∧
        (∀ i : ℤ, 0 < i → i < (m : ℤ) + H → (P : ℤ) ∣ i - H → C 0 i = -β)) ∨
      (j₀ = t ∧ ¬ (P : ℤ) ∣ (t : ℤ) - H ∧
        ∀ j : ℤ, 0 < j → j < (m : ℤ) + H → (P : ℤ) ∣ j - t → C 0 j = β)
  hβ : β ≠ 0
  /-- `eq:late-safe`. -/
  safe : ∀ i : ℤ, 0 < i → i < (m : ℤ) + H → (b : ℤ) ∣ i → ¬ (P : ℤ) ∣ i - H → W i = W 0
  /-- `eq:late-full`, with `i`, `j` and `k = n - u - i - j` in the true box. -/
  full : ∀ i j : ℤ, (b : ℤ) ∣ i → (b : ℤ) ∣ j →
    -(e : ℤ) ≤ i → i ≤ (m : ℤ) + H → -(e : ℤ) ≤ j → j ≤ (m : ℤ) + H →
    -(e : ℤ) ≤ (m : ℤ) + H + H - i - j - (R + v) → (m : ℤ) + H + H - i - j - (R + v) ≤ m + H →
    C 0 i * (W j - W (i + j)) + C 0 j * (W i - W (i + j))
      + ∑ w ∈ range R, x w i * (C (R + v - w) j - C (R + v - w) (j + i - H + w))
      + ∑ w ∈ range R, x w j * (C (R + v - w) i - C (R + v - w) (i + j - H + w)) = 0
  /-- The equations at the earlier totals, where there is no new layer. -/
  early : ∀ r < R, (P : ℤ) ∣ (R : ℤ) + v - r → ∀ i : ℤ, 0 < i → i < (m : ℤ) + H →
    (P : ℤ) ∣ i - H → ∀ j : ℤ, (P : ℤ) ∣ j - j₀ → 0 ≤ j → j < p →
    -(e : ℤ) ≤ (m : ℤ) + H + H - i - j - r → (m : ℤ) + H + H - i - j - r ≤ m + H →
    ∑ w ∈ range (r + 1), x w i * (C (r - w) j - C (r - w) (j + i - H + w)) = 0

/-- A periodic list has the same sum over every window of one period. -/
theorem sum_range_shift {M : Type*} [AddCommGroup M] {f : ℕ → M} {k : ℕ}
    (h : Function.Periodic f k) (s : ℕ) :
    ∑ τ ∈ range k, f (τ + s) = ∑ τ ∈ range k, f τ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 := sum_range_succ' (fun τ => f (τ + s)) k
    have h2 := sum_range_succ (fun τ => f (τ + s)) k
    have e : f (k + s) = f (0 + s) := by rw [zero_add, add_comm, h]
    rw [h2, e] at h1
    have : ∑ τ ∈ range k, f (τ + (s + 1)) = ∑ τ ∈ range k, f (τ + 1 + s) :=
      sum_congr rfl fun τ _ => by rw [add_assoc, add_comm 1 s]
    rw [this]
    exact (add_right_cancel h1).symm

/-- The periods of a list are closed under the greatest common divisor. -/
theorem periodic_gcd {M : Type*} {f : ℕ → M} (a b : ℕ) (ha : Function.Periodic f a)
    (hb : Function.Periodic f b) : Function.Periodic f (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    refine ih (fun x => ?_) ha
    have h := (ha.nat_mul (n / m)) (x + n % m)
    simp only [Nat.cast_id] at h
    rw [← h, add_assoc, mul_comm, Nat.mod_add_div]
    exact hb x

namespace Late

variable (L : Late K)

theorem facts : 0 < L.b ∧ 0 < L.l ∧ L.b ≤ L.l ∧ L.l ≤ L.P ∧ 0 < L.P ∧ L.P ≤ L.p ∧ 0 < L.p ∧
    L.t < L.P ∧ L.j₀ < L.P ∧ L.j₀ + L.l ≤ L.P := by
  have h1 : 0 < L.b := lt_of_le_of_lt (Nat.zero_le _) L.hvb
  have h2 : 0 < L.l := by
    rcases Nat.eq_zero_or_pos L.l with h | h
    · have := L.htl
      have := L.ht
      have hp : 0 < L.p := lt_of_lt_of_le h1 L.hbp
      have : L.P ≠ 0 := fun e => by
        have := L.hPp
        rw [e, zero_dvd_iff] at this
        omega
      have := L.hlP
      rw [h, zero_dvd_iff] at this
      omega
    · exact h
  have h3 : L.b ≤ L.l := Nat.le_of_dvd h2 L.hbl
  have h4 := L.htl
  have h5 : 0 < L.p := lt_of_lt_of_le h1 L.hbp
  have h6 : L.P ≤ L.p := Nat.le_of_dvd h5 L.hPp
  have h7 := L.ht
  have h8 : L.j₀ + L.l ≤ L.P := by
    rcases L.probe with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  exact ⟨h1, h2, h3, by omega, by omega, h6, h5, by omega, by omega, h8⟩

theorem j0_safe : ¬ (L.P : ℤ) ∣ (L.j₀ : ℤ) - L.H := by
  rcases L.probe with ⟨h, hn, -⟩ | ⟨h, hn, -⟩
  · rw [h, Nat.cast_zero, zero_sub, dvd_neg]
    exact_mod_cast hn
  · rwa [h]

/-- An unsafe proper date. -/
structure Unsafe (i : ℤ) : Prop where
  pos : 0 < i
  lt : i < (L.m : ℤ) + L.H
  dvd : (L.P : ℤ) ∣ i - L.H

variable {L}

theorem Unsafe.facts {i : ℤ} (hi : L.Unsafe i) :
    (L.P : ℤ) ∣ (L.m : ℤ) + L.H - i ∧ (L.P : ℤ) ≤ (L.m : ℤ) + L.H - i ∧ (L.l : ℤ) ≤ i ∧
      (L.b : ℤ) ∣ i := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, -⟩ := L.facts
  have hm : (L.P : ℤ) ∣ (L.m : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans L.hPp L.hpm)
  have h1 : (L.P : ℤ) ∣ (L.m : ℤ) + L.H - i := by
    rw [show (L.m : ℤ) + L.H - i = L.m - (i - L.H) by ring]
    exact dvd_sub hm hi.dvd
  have h2 : (L.l : ℤ) ∣ i := by
    have := dvd_add (dvd_trans (Int.natCast_dvd_natCast.2 L.hlP) hi.dvd)
      (Int.natCast_dvd_natCast.2 L.hlH)
    rwa [sub_add_cancel] at this
  exact ⟨h1, Int.le_of_dvd (by have := hi.lt; omega) h1, Int.le_of_dvd hi.pos h2,
    dvd_trans (Int.natCast_dvd_natCast.2 L.hbl) h2⟩

variable (L)

/-- `eq:late-residual`. -/
theorem residual (i : ℤ) (hi : L.Unsafe i) (j : ℤ) (hj : (L.P : ℤ) ∣ j - L.j₀) (hj0 : 0 ≤ j)
    (hjI : j < (L.m : ℤ) + L.H - i) :
    L.β * (L.W i - L.W 0)
      + ∑ w ∈ range L.R, L.x w i *
          (L.C (L.R + L.v - w) j - L.C (L.R + L.v - w) (j + i - L.H + w)) = 0 := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  obtain ⟨Id, IP, il, ib⟩ := hi.facts
  have haR := L.haR
  have haR' := L.haR'
  have hvb := L.hvb
  have heb := L.heb
  -- the distance from `j` to `I` is at least `l`
  have gap : (L.l : ℤ) ≤ (L.m : ℤ) + L.H - i - j := by
    have d : (L.P : ℤ) ∣ (L.m : ℤ) + L.H - i - j + L.j₀ := by
      rw [show (L.m : ℤ) + L.H - i - j + L.j₀ = (L.m + L.H - i) - (j - L.j₀) by ring]
      exact dvd_sub Id hj
    have := Int.le_of_dvd (by omega) d
    omega
  have jb : (L.b : ℤ) ∣ j := by
    have hj0d : (L.b : ℤ) ∣ (L.j₀ : ℤ) := by
      rcases L.probe with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, Nat.cast_zero]; exact dvd_zero _
      · rw [h]; exact Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlt)
    have := dvd_add (dvd_trans (Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlP)) hj) hj0d
    rwa [sub_add_cancel] at this
  have second : ∑ w ∈ range L.R, L.x w j *
      (L.C (L.R + L.v - w) i - L.C (L.R + L.v - w) (i + j - L.H + w)) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    have : L.x w j = 0 := by
      by_contra h
      have := (L.x_supp w (mem_range.1 hw) j h).1
      apply L.j0_safe
      have := dvd_sub this hj
      rwa [show j - (L.H : ℤ) - (j - L.j₀) = L.j₀ - L.H by ring] at this
    rw [this, zero_mul]
  have f := L.full i j ib jb (by have := hi.pos; omega) (by have := hi.lt; omega) (by omega)
    (by have := hi.pos; omega) (by omega) (by omega)
  rw [second, add_zero] at f
  have lead : L.C 0 i * (L.W j - L.W (i + j)) + L.C 0 j * (L.W i - L.W (i + j))
      = L.β * (L.W i - L.W 0) := by
    have ij : i + j < (L.m : ℤ) + L.H := by omega
    rcases L.probe with ⟨h0, hn, c0, cj, ci⟩ | ⟨h0, hn, cj⟩
    · rw [h0, Nat.cast_zero, sub_zero] at hj
      rw [ci i hi.pos hi.lt hi.dvd]
      rcases eq_or_lt_of_le hj0 with h | h
      · rw [← h, add_zero, c0]; ring
      rw [cj j h (by omega) hj]
      have wj : L.W j = L.W 0 := by
        refine L.safe j h (by omega) jb fun hc => hn ?_
        have := dvd_sub hj hc
        rw [sub_sub_cancel] at this
        exact_mod_cast this
      rw [wj]; ring
    · rw [h0] at hj
      have hjpos : 0 < j := by
        rcases eq_or_lt_of_le hj0 with h | h
        · rw [← h, zero_sub, dvd_neg, Int.natCast_dvd_natCast] at hj
          exact absurd (Nat.le_of_dvd L.ht hj) (by omega)
        · exact h
      rw [cj j hjpos (by omega) hj]
      have wj : L.W j = L.W 0 := by
        refine L.safe j hjpos (by omega) jb fun hc => hn ?_
        have := dvd_sub hc hj
        rwa [show j - (L.H : ℤ) - (j - L.t) = L.t - L.H by ring] at this
      have wij : L.W (i + j) = L.W 0 := by
        refine L.safe (i + j) (by have := hi.pos; omega) ij (dvd_add ib jb) fun hc => ?_
        have h1 := dvd_sub (dvd_sub hc hi.dvd) hj
        rw [show i + j - (L.H : ℤ) - (i - L.H) - (j - L.t) = L.t by ring,
          Int.natCast_dvd_natCast] at h1
        exact absurd (Nat.le_of_dvd L.ht h1) (by omega)
      rw [wj, wij]; ring
  rw [lead] at f
  exact f

/-- The probe class of the list of cost `z` as a cycle of length `p / Π`. -/
def cyc (z : ℕ) (y : ℕ) : K := L.C z (L.j₀ + (y % (L.p / L.P) : ℕ) * L.P)

theorem cyc_periodic (z : ℕ) : Function.Periodic (L.cyc z) (L.p / L.P) := fun y => by
  unfold cyc
  rw [Nat.add_mod_right]

theorem p_eq : L.p / L.P * L.P = L.p := Nat.div_mul_cancel L.hPp

theorem k_pos : 0 < L.p / L.P := by
  obtain ⟨-, -, -, -, P0, Pp, -⟩ := L.facts
  exact Nat.div_pos Pp P0

/-- The `p`-steps unfold the cycle over the whole fitting interval. -/
theorem eq_cyc (z : ℕ) (hz : 0 < z) (hzR : z < L.R) (hzd : (L.P : ℤ) ∣ (L.R : ℤ) + L.v - z)
    (y : ℕ) (hy : (L.j₀ : ℤ) + y * L.P ≤ (L.m : ℤ) + L.H + L.e - z) :
    L.C z (L.j₀ + y * L.P) = L.cyc z y := by
  have k0 := L.k_pos
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : y < L.p / L.P
    · unfold cyc
      rw [Nat.mod_eq_of_lt h]
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + L.p / L.P := ⟨y - L.p / L.P, by omega⟩
    have e : (L.j₀ : ℤ) + ((y' + L.p / L.P : ℕ) : ℤ) * L.P = L.j₀ + y' * L.P + L.p := by
      have : ((L.p / L.P : ℕ) : ℤ) * L.P = L.p := by exact_mod_cast L.p_eq
      rw [Nat.cast_add, add_mul, this, add_assoc]
    rw [e] at hy ⊢
    have h0 : 0 ≤ (y' : ℤ) * L.P := by positivity
    rw [L.C_step z hz hzR hzd _ (by
      rw [add_sub_cancel_left]; exact dvd_mul_left _ _) (by omega) hy, L.cyc_periodic z y']
    exact ih y' (by omega) (by omega)

/-- A position of the probe class. -/
theorem class_mem (y : ℕ) : (L.P : ℤ) ∣ (L.j₀ : ℤ) + y * L.P - L.j₀ := by
  rw [add_sub_cancel_left]
  exact dvd_mul_left _ _

/-- An old carrier difference of positive cost, on the cycle. -/
theorem old_term (i : ℤ) (w : ℕ) (hw : w < L.R) (hw0 : 0 < w) (hx : L.x w i ≠ 0)
    (y : ℕ) (hy : (L.j₀ : ℤ) + y * L.P + i ≤ (L.m : ℤ) + L.H + L.e - L.R - L.v + L.H) :
    ∃ s : ℕ, (s : ℤ) * L.P = i - L.H + w ∧
      L.C (L.R + L.v - w) (L.j₀ + y * L.P)
          - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)
        = L.cyc (L.R + L.v - w) y - L.cyc (L.R + L.v - w) (y + s) := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, -⟩ := L.facts
  obtain ⟨hd, hPw, hpos⟩ := L.x_supp w hw i hx
  have hvb := L.hvb
  have hwP : L.P ≤ w := Nat.le_of_dvd hw0 hPw
  have hz : 0 < L.R + L.v - w := by omega
  have hzR : L.R + L.v - w < L.R := by omega
  have hzd : (L.P : ℤ) ∣ (L.R : ℤ) + L.v - ((L.R + L.v - w : ℕ) : ℤ) := by
    rw [show (L.R : ℤ) + L.v - ((L.R + L.v - w : ℕ) : ℤ) = w by omega]
    exact Int.natCast_dvd_natCast.2 hPw
  have sd : (L.P : ℤ) ∣ i - L.H + w := dvd_add hd (Int.natCast_dvd_natCast.2 hPw)
  obtain ⟨s, hs⟩ := sd
  have s0 : 0 ≤ s := by
    by_contra h
    have : (L.P : ℤ) * s ≤ L.P * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  lift s to ℕ using s0
  have hs' : (s : ℤ) * L.P = i - L.H + w := by rw [mul_comm, ← hs]
  have e : (L.j₀ : ℤ) + y * L.P + i - L.H + w = L.j₀ + ((y + s : ℕ) : ℤ) * L.P := by
    rw [Nat.cast_add, add_mul, hs']; ring
  refine ⟨s, hs', ?_⟩
  rw [e, L.eq_cyc _ hz hzR hzd y (by omega), L.eq_cyc _ hz hzR hzd (y + s) (by omega)]

/-- The old differences of positive cost have mean zero over every common period of their
cycles. -/
theorem mean_zero (i : ℤ) (w : ℕ) (hw : w < L.R) (hw0 : 0 < w) (k : ℕ)
    (per : L.x w i ≠ 0 → Function.Periodic (L.cyc (L.R + L.v - w)) k)
    (fit : ∀ y < k, (L.j₀ : ℤ) + y * L.P + i ≤ (L.m : ℤ) + L.H + L.e - L.R - L.v + L.H) :
    ∑ y ∈ range k, L.x w i * (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
      - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) = 0 := by
  rw [← mul_sum]
  by_cases hx : L.x w i = 0
  · rw [hx, zero_mul]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk]; simp
  obtain ⟨s, hs, -⟩ := L.old_term i w hw hw0 hx 0 (fit 0 hk)
  have each : ∀ y ∈ range k, L.C (L.R + L.v - w) (L.j₀ + y * L.P)
      - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)
      = L.cyc (L.R + L.v - w) y - L.cyc (L.R + L.v - w) (y + s) := by
    intro y hy
    obtain ⟨s', hs', h⟩ := L.old_term i w hw hw0 hx y (fit y (mem_range.1 hy))
    have : s' = s := by
      obtain ⟨-, -, -, -, P0, -⟩ := L.facts
      have h2 : s' * L.P = s * L.P := by exact_mod_cast hs'.trans hs.symm
      exact Nat.eq_of_mul_eq_mul_right P0 h2
    rw [h, this]
  rw [sum_congr rfl each, sum_sub_distrib, sum_range_shift (per hx), sub_self, mul_zero]

theorem shift_fit {i : ℤ} (hi : L.Unsafe i) (y : ℕ)
    (hy : (L.j₀ : ℤ) + y * L.P < (L.m : ℤ) + L.H - i) :
    (L.j₀ : ℤ) + y * L.P + i ≤ (L.m : ℤ) + L.H + L.e - L.R - L.v + L.H := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  have Id := hi.facts.1
  have haR := L.haR
  have hvb := L.hvb
  have : (L.l : ℤ) ≤ (L.m : ℤ) + L.H - i - (L.j₀ + y * L.P) := by
    have d : (L.P : ℤ) ∣ (L.m : ℤ) + L.H - i - (L.j₀ + y * L.P) + L.j₀ := by
      rw [show (L.m : ℤ) + L.H - i - (L.j₀ + y * L.P) + L.j₀ = (L.m + L.H - i) - y * L.P by ring]
      exact dvd_sub Id (dvd_mul_left _ _)
    have := Int.le_of_dvd (by omega) d
    omega
  omega

theorem class_lt_p (y : ℕ) (hy : y < L.p / L.P) : (L.j₀ : ℤ) + y * L.P < L.p := by
  obtain ⟨-, -, -, -, P0, Pp, p0, tP, jP, -⟩ := L.facts
  have h : (y + 1) * L.P ≤ L.p / L.P * L.P := Nat.mul_le_mul_right _ hy
  rw [L.p_eq, add_mul, one_mul] at h
  have : L.j₀ + y * L.P < L.p := by omega
  exact_mod_cast this

variable [CharZero K]

/-- Unsafe dates at distance at least `p` from `n`, where the old leading term is absent or its
cost precedes the lag. -/
theorem far_inactive (i : ℤ) (hi : L.Unsafe i) (hI : (L.p : ℤ) ≤ (L.m : ℤ) + L.H - i)
    (h0 : L.x 0 i = 0 ∨ L.R + L.v < L.t) : L.W i = L.W 0 := by
  have res : ∀ y ∈ range (L.p / L.P),
      L.β * (L.W i - L.W 0) + ∑ w ∈ range L.R, L.x w i *
        (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
          - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) = 0 := fun y hy =>
    L.residual i hi _ (L.class_mem y) (by positivity)
      (lt_of_lt_of_le (L.class_lt_p y (mem_range.1 hy)) hI)
  have total := sum_eq_zero res
  rw [sum_add_distrib, sum_const, card_range, sum_comm] at total
  have z : ∑ w ∈ range L.R, ∑ y ∈ range (L.p / L.P), L.x w i *
      (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
        - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [mem_range] at hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · rcases h0 with h0 | h0
      · simp [h0]
      have zero : ∀ y, L.C (L.R + L.v - 0) y = 0 := by
        intro y
        by_contra h
        have hl := L.C_early _ (by omega) y h
        apply L.hbu
        have h1 := dvd_trans (Int.natCast_dvd_natCast.2 L.hbl) (Int.natCast_dvd_natCast.2 hl)
        rw [Nat.sub_zero, Nat.cast_add] at h1
        exact dvd_sub h1 (Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlH))
      simp only [zero, sub_self, mul_zero, sum_const_zero]
    refine L.mean_zero i w hw hw0 _ (fun _ => L.cyc_periodic _) fun y hy => ?_
    exact L.shift_fit hi y (lt_of_lt_of_le (L.class_lt_p y hy) hI)
  rw [z, add_zero, nsmul_eq_mul] at total
  have := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 L.k_pos.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left L.hβ)

/-- **The walk at the active dates.** -/
theorem active (anchor : L.t < L.R + L.v → L.W (L.H + L.Q) = L.W 0) (i : ℤ) (hi : L.Unsafe i)
    (h0 : L.x 0 i ≠ 0) (ht : L.t < L.R + L.v) : L.W i = L.W 0 := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  have hQ := L.hQ
  have hQm := L.hQm
  have hpQ : L.p ≤ L.Q := Nat.le_of_dvd hQ L.hpQ
  have k0 := L.k_pos
  have haR := L.haR
  have haR' := L.haR'
  have hvb := L.hvb
  have heb := L.heb
  have hR : 0 < L.R := lt_of_le_of_lt (Nat.zero_le _) L.hRe
  obtain ⟨hpx, hQx, hxm⟩ := L.x_lead i h0
  obtain ⟨q, hq⟩ := L.hpQ
  have hiQ : L.Unsafe (L.H + L.Q) := by
    refine ⟨by omega, by omega, ?_⟩
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.2 (dvd_trans L.hPp L.hpQ)
  -- the difference of the list of cost `Δ`
  set D : ℤ → ℤ → K := fun x y => L.C (L.R + L.v) y - L.C (L.R + L.v) (y + x) with hD
  set rest : ℤ → ℕ → K := fun i y => ∑ w ∈ (range L.R).erase 0, L.x w i *
    (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
      - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i - L.H + w)) with hrest
  have res : ∀ i', L.Unsafe i' → ∀ y : ℕ, (L.j₀ : ℤ) + y * L.P < (L.m : ℤ) + L.H - i' →
      L.β * (L.W i' - L.W 0) + L.x 0 i' * D (i' - L.H) (L.j₀ + y * L.P) + rest i' y = 0 := by
    intro i' hi' y hy
    have h := L.residual i' hi' _ (L.class_mem y) (by positivity) hy
    rw [← add_sum_erase (range L.R) _ (mem_range.2 hR)] at h
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
    rw [show (L.j₀ : ℤ) + y * L.P + i' - L.H = L.j₀ + y * L.P + (i' - L.H) by ring] at h
    simp only [hD, hrest]
    rw [show (∑ w ∈ (range L.R).erase 0, L.x w i' *
        (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
          - L.C (L.R + L.v - w) (L.j₀ + y * L.P + i' - L.H + w)))
      = ∑ w ∈ (range L.R).erase 0, L.x w i' *
        (L.C (L.R + L.v - w) (L.j₀ + y * L.P)
          - L.C (L.R + L.v - w) (L.j₀ + y * L.P + (i' - L.H) + w)) from
      sum_congr rfl fun w _ => by
        rw [show (L.j₀ : ℤ) + y * L.P + i' - L.H = L.j₀ + y * L.P + (i' - L.H) by ring]]
    linear_combination h
  -- the older terms are periodic
  have rest_per : ∀ i', L.Unsafe i' → ∀ y : ℕ,
      (L.j₀ : ℤ) + (y + L.p / L.P : ℕ) * L.P < (L.m : ℤ) + L.H - i' →
      rest i' (y + L.p / L.P) = rest i' y := by
    intro i' hi' y hy
    simp only [hrest]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_erase, mem_range] at hw
    by_cases hx : L.x w i' = 0
    · rw [hx, zero_mul, zero_mul]
    have hmono : (y : ℤ) * L.P ≤ ((y + L.p / L.P : ℕ) : ℤ) * L.P :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    obtain ⟨s, hs, h1⟩ := L.old_term i' w hw.2 (by omega) hx (y + L.p / L.P)
      (L.shift_fit hi' _ hy)
    obtain ⟨s', hs', h2⟩ := L.old_term i' w hw.2 (by omega) hx y (L.shift_fit hi' _ (by omega))
    have : s' = s := by
      have e : s' * L.P = s * L.P := by exact_mod_cast hs'.trans hs.symm
      exact Nat.eq_of_mul_eq_mul_right P0 e
    rw [h1, h2, this, add_right_comm, L.cyc_periodic, L.cyc_periodic]
  have D_per : ∀ i', L.Unsafe i' → L.x 0 i' ≠ 0 → ∀ y τ : ℕ,
      (L.j₀ : ℤ) + y * L.P + τ * L.p < (L.m : ℤ) + L.H - i' →
      D (i' - L.H) (L.j₀ + y * L.P + τ * L.p) = D (i' - L.H) (L.j₀ + y * L.P) := by
    intro i' hi' hx y τ
    have step : ∀ τ : ℕ, (L.j₀ : ℤ) + y * L.P + τ * L.p
        = L.j₀ + ((y + τ * (L.p / L.P) : ℕ) : ℤ) * L.P := fun τ => by
      have : ((L.p / L.P : ℕ) : ℤ) * L.P = L.p := by exact_mod_cast L.p_eq
      rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, this]; ring
    induction τ with
    | zero => simp
    | succ τ ih =>
      intro h
      have mono : (L.j₀ : ℤ) + y * L.P + τ * L.p < (L.m : ℤ) + L.H - i' := by
        have : (τ : ℤ) * L.p ≤ (τ + 1 : ℕ) * L.p :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
      rw [← ih mono]
      have e : y + (τ + 1) * (L.p / L.P) = y + τ * (L.p / L.P) + L.p / L.P := by ring
      rw [step, e] at h ⊢
      have r := res i' hi' (y + τ * (L.p / L.P) + L.p / L.P) h
      rw [step τ] at mono ⊢
      have r' := res i' hi' (y + τ * (L.p / L.P)) mono
      rw [rest_per i' hi' _ h] at r
      exact mul_left_cancel₀ hx (by linear_combination r - r')
  -- the mean of the difference at `Q` vanishes
  have meanQ : ∑ y ∈ range (L.p / L.P), D L.Q (L.j₀ + y * L.P) = 0 := by
    have each : ∀ y ∈ range (L.p / L.P),
        L.x 0 (L.H + L.Q) * D L.Q (L.j₀ + y * L.P) + rest (L.H + L.Q) y = 0 := by
      intro y hy
      have h := res _ hiQ y (by
        have := L.class_lt_p y (mem_range.1 hy)
        omega)
      rw [anchor ht, sub_self, mul_zero, zero_add, add_sub_cancel_left] at h
      exact h
    have total := sum_eq_zero each
    have z : ∑ y ∈ range (L.p / L.P), rest (L.H + L.Q) y = 0 := by
      simp only [hrest]
      rw [sum_comm]
      refine sum_eq_zero fun w hw => ?_
      rw [mem_erase, mem_range] at hw
      refine L.mean_zero _ w hw.2 (by omega) _ (fun _ => L.cyc_periodic _) fun y hy => ?_
      refine L.shift_fit hiQ y ?_
      have := L.class_lt_p y hy
      omega
    rw [sum_add_distrib, z, add_zero, ← mul_sum] at total
    exact (mul_eq_zero.1 total).resolve_left L.x_least
  -- the two walks
  obtain ⟨xq, hxq⟩ := hpx
  have xq0 : 0 ≤ xq := by
    by_contra h
    have : (L.p : ℤ) * xq ≤ L.p * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  lift xq to ℕ using xq0
  have walk : ∀ y ∈ range (L.p / L.P),
      (q : K) * D (i - L.H) (L.j₀ + y * L.P) = (xq : K) * D L.Q (L.j₀ + y * L.P) := by
    intro y hy
    have yp := L.class_lt_p y (mem_range.1 hy)
    set j : ℤ := L.j₀ + y * L.P with hj
    set c : ℕ → K := fun τ => L.C (L.R + L.v) (j + τ * L.p) with hc
    have telescope : ∑ τ ∈ range q, D (i - L.H) (j + τ * L.p)
        = ∑ τ ∈ range xq, D L.Q (j + τ * L.p) := by
      have e1 : ∀ τ : ℕ, D (i - L.H) (j + τ * L.p) = c τ - c (xq + τ) := fun τ => by
        simp only [hD, hc]
        congr 2
        rw [hxq, Nat.cast_add]; ring
      have e2 : ∀ τ : ℕ, D L.Q (j + τ * L.p) = c τ - c (q + τ) := fun τ => by
        simp only [hD, hc]
        congr 2
        rw [hq]; push_cast; ring
      simp only [e1, e2, sum_sub_distrib]
      have a1 := sum_range_add c q xq
      have a2 := sum_range_add c xq q
      rw [add_comm xq q] at a2
      linear_combination a2 - a1
    have l1 : ∀ τ ∈ range q, D (i - L.H) (j + τ * L.p) = D (i - L.H) j := by
      intro τ hτ
      rw [mem_range] at hτ
      refine D_per i hi h0 y τ ?_
      have h1 : (τ : ℤ) * L.p + L.p ≤ L.Q := by
        have : ((τ : ℤ) + 1) * L.p ≤ q * L.p :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have e : (L.Q : ℤ) = q * L.p := by rw [hq]; push_cast; ring
        rw [e]; linear_combination this
      rw [← hj]
      omega
    have l2 : ∀ τ ∈ range xq, D L.Q (j + τ * L.p) = D L.Q j := by
      intro τ hτ
      rw [mem_range] at hτ
      have h := D_per _ hiQ L.x_least y τ (by
        have h1 : (τ : ℤ) * L.p + L.p ≤ i - L.H := by
          have : ((τ : ℤ) + 1) * L.p ≤ xq * L.p :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          rw [hxq]; linear_combination this
        rw [← hj]
        omega)
      rwa [add_sub_cancel_left] at h
    rw [sum_congr rfl l1, sum_congr rfl l2, sum_const, sum_const, card_range, card_range,
      nsmul_eq_mul, nsmul_eq_mul] at telescope
    exact telescope
  have meanx : ∑ y ∈ range (L.p / L.P), D (i - L.H) (L.j₀ + y * L.P) = 0 := by
    have h := sum_congr rfl walk
    rw [← mul_sum, ← mul_sum, meanQ, mul_zero] at h
    refine (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 fun e => ?_)
    rw [e, mul_zero] at hq
    omega
  have fit : ∀ y < L.p / L.P, (L.j₀ : ℤ) + y * L.P < (L.m : ℤ) + L.H - i := fun y hy => by
    have := L.class_lt_p y hy
    omega
  have total := sum_eq_zero (s := range (L.p / L.P)) fun y hy => res i hi y (fit y (mem_range.1 hy))
  have z : ∑ y ∈ range (L.p / L.P), rest i y = 0 := by
    simp only [hrest]
    rw [sum_comm]
    refine sum_eq_zero fun w hw => ?_
    rw [mem_erase, mem_range] at hw
    exact L.mean_zero _ w hw.2 (by omega) _ (fun _ => L.cyc_periodic _)
      fun y hy => L.shift_fit hi y (fit y hy)
  have zx : ∑ y ∈ range (L.p / L.P), L.x 0 i * D (i - L.H) (L.j₀ + y * L.P) = 0 := by
    rw [← mul_sum, meanx, mul_zero]
  rw [sum_add_distrib, sum_add_distrib, z, add_zero, zx, add_zero, sum_const, card_range,
    nsmul_eq_mul] at total
  have := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 k0.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left L.hβ)

/-- Every unsafe date at distance at least `p` from `n`. -/
theorem far (anchor : L.t < L.R + L.v → L.W (L.H + L.Q) = L.W 0) (i : ℤ) (hi : L.Unsafe i)
    (hI : (L.p : ℤ) ≤ (L.m : ℤ) + L.H - i) : L.W i = L.W 0 := by
  by_cases h0 : L.x 0 i = 0
  · exact L.far_inactive i hi hI (Or.inl h0)
  rcases lt_trichotomy (L.R + L.v) L.t with h | h | h
  · exact L.far_inactive i hi hI (Or.inr h)
  · exfalso
    apply L.hbu
    have h1 := Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlt)
    rw [← h, Nat.cast_add] at h1
    exact dvd_sub h1 (Int.natCast_dvd_natCast.2 (dvd_trans L.hbl L.hlH))
  · exact L.active anchor i hi h0 h

/-- **The mirrored product.**  At a date within `p` of `n`, every contributing old cost `w` has
`I = n - i` as a period of the cycle of cost `Δ - w`. -/
theorem near_period (anchor : L.t < L.R + L.v → L.W (L.H + L.Q) = L.W 0) (i : ℤ)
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
  have settled := L.far anchor i' hi' hI'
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
            L.x (L.P * α) i' * (L.C (r - L.P * α) j - L.C (r - L.P * α) (j + i' - L.H + (L.P * α : ℕ)))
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
            L.x (L.P * α) i' * (L.C (r - L.P * α) j - L.C (r - L.P * α) (j + i' - L.H + (L.P * α : ℕ)))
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
        simp only [hF, hz, if_pos hzR]
        exact (L.eq_cyc _ hz0 hzR hzd _ fit1).symm
      have F2 : F (n - α) (y + sh α) = L.C (r - L.P * α) (j + i' - L.H + (L.P * α : ℕ)) := by
        simp only [hF, hz, if_pos hzR]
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
    simp only [hc, ← hα₀, if_pos hw₀, skew]
  have shα : sh α₀ = (s₀ : ZMod k) := by
    have : (L.P : ℤ) * α₀ = w₀ := by exact_mod_cast hα₀.symm
    simp only [hsh, this, sub_add_cancel]
    rw [← hs₀, Int.mul_ediv_cancel _ (by omega), Int.cast_natCast]
  intro y
  have h := SkewExistenceAyb.mul_diff_eq_zero c sh F T eqs (a := α₀) (b := T - α₀) (by omega) (y : ZMod k)
  rw [cα, shα] at h
  have h2 := (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hx)
  simp only [hF, hz₀, if_pos hz₀R] at h2
  rw [sub_eq_zero, ← Nat.cast_add, cyc_cast, cyc_cast] at h2
  exact h2

/-- `lem:late-extension`.  The new list, anchored at `H + Q` when the lag precedes its cost,
takes its value at zero at every unsafe proper date. -/
theorem late_extension (anchor : L.t < L.R + L.v → L.W (L.H + L.Q) = L.W 0) (i : ℤ)
    (hi : L.Unsafe i) : L.W i = L.W 0 := by
  by_cases hI : (L.p : ℤ) ≤ (L.m : ℤ) + L.H - i
  · exact L.far anchor i hi hI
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
  have x0 : L.x 0 i = 0 := by
    by_contra h
    have := (L.x_lead i h).2.2
    omega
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
    have p1 := L.near_period anchor i hi hI w hw hw0 hx s₀ hs₀
    have p2 := L.cyc_periodic (L.R + L.v - w)
    exact periodic_gcd k s₀ p2 p1
  rw [z, add_zero, nsmul_eq_mul] at total
  have := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 g0.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left L.hβ)

end Late

/-! ### The data of `lem:late-extension` are satisfiable with an active date -/

namespace LateWitness

private def c0 (y : ℤ) : ℚ :=
  if 0 < y ∧ y < 14 then (if y % 4 = 0 then 1 else if y % 4 = 2 then -1 else 0) else 0

private def x0 (j : ℤ) : ℚ := if j = 6 then 1 else if j = 10 then -1 else 0

private def cC (z : ℕ) (y : ℤ) : ℚ := if z = 0 then c0 y else 0

private def cx (w : ℕ) (j : ℤ) : ℚ := if w = 0 then x0 j else 0

/-- `m = 12`, `H = 2`, `b = l = t = 2`, `Π = p = Q = 4`, `R = 2`, `v = 1`, the first probe. -/
def late : Late ℚ where
  m := 12
  H := 2
  e := 1
  b := 2
  l := 2
  P := 4
  p := 4
  t := 2
  Q := 4
  R := 2
  v := 1
  j₀ := 0
  β := 1
  x := cx
  C := cC
  W _ := 0
  hbl := by norm_num
  hlH := by norm_num
  hlt := by norm_num
  hlP := by norm_num
  hPp := by norm_num
  hpm := by norm_num
  hpQ := by norm_num
  ht := by norm_num
  htl := by norm_num
  hbp := by norm_num
  hQ := by norm_num
  hQm := by norm_num
  hv := by norm_num
  hvb := by norm_num
  heb := by norm_num
  haR := by norm_num
  haR' := by norm_num
  hRe := by norm_num
  hbu := by norm_num
  x_supp w hw j h := by
    unfold cx x0 at h
    split_ifs at h with h1 h2 h3
    · subst h1 h2; norm_num
    · subst h1 h3; norm_num
    · exact absurd rfl h
    · exact absurd rfl h
  x_lead j h := by
    unfold cx x0 at h
    rw [if_pos rfl] at h
    split_ifs at h with h2 h3
    · subst h2; norm_num
    · subst h3; norm_num
    · exact absurd rfl h
  x_least := by norm_num [cx, x0]
  x_skew w hw I := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp only [cx, x0, if_true, Nat.cast_zero, sub_zero, Nat.cast_ofNat]
      split_ifs <;> first | omega | simp
    · simp only [cx, if_neg h.ne', neg_zero]
  C_early z hz y h := by
    unfold cC at h
    split_ifs at h with h1
    · subst h1; exact dvd_zero _
    · exact absurd rfl h
  C_step z hz _ _ y _ _ _ := by
    unfold cC
    rw [if_neg hz.ne', if_neg hz.ne']
  probe := by
    refine Or.inl ⟨rfl, by norm_num, by simp [cC, c0], fun j h1 h2 h3 => ?_, fun i h1 h2 h3 => ?_⟩
    all_goals
      push_cast at h2 h3
      unfold cC c0
      rw [if_pos rfl, if_pos ⟨h1, by omega⟩]
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
  hβ := one_ne_zero
  safe _ _ _ _ _ := rfl
  full i j _ _ _ _ _ _ _ _ := by
    have z : ∀ w ∈ range 2, ∀ s t : ℤ, ∀ d : ℤ,
        cx w d * (cC (2 + 1 - w) s - cC (2 + 1 - w) t) = 0 := by
      intro w hw s t d
      rw [mem_range] at hw
      have h : 2 + 1 - w ≠ 0 := by omega
      unfold cC
      rw [if_neg h, if_neg h, sub_self, mul_zero]
    simp only [sub_self, mul_zero, add_zero, zero_add]
    rw [sum_eq_zero fun w hw => z w hw _ _ _, sum_eq_zero fun w hw => z w hw _ _ _, add_zero]
  early r hr hd := by
    exfalso
    have : (4 : ℤ) ∣ 2 + 1 - r := by exact_mod_cast hd
    omega

/-- The witness has an unsafe date carrying a nonzero old term, above the lag. -/
example : late.Unsafe 6 ∧ late.x 0 6 ≠ 0 ∧ late.t < late.R + late.v ∧
    (late.t < late.R + late.v → late.W (late.H + late.Q) = late.W 0) := by
  refine ⟨⟨by norm_num, show (6 : ℤ) < 12 + 2 by norm_num, show (4 : ℤ) ∣ 6 - 2 by norm_num⟩,
    ?_, show 2 < 2 + 1 by norm_num, fun _ => rfl⟩
  change cx 0 6 ≠ 0
  norm_num [cx, x0]

end LateWitness

end SkewExistenceAyb.Layers
