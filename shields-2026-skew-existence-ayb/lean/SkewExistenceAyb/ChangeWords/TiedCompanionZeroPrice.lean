/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedCompanionDrift

/-! Physical pulse pairing in the divisible companion class. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- On the actual companion class the two pulse factors in the current
probe term are opposite.  This uses the true skew-mate pulse entries at
`(m,R)` and `(R,m)`, not a completed axis. -/
theorem Carrier.tied_companion_pulse_pair_zero
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (companion : h ∣ S.m+(R+s)-(p+r)) :
    f (-((S.m-t : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ)) = 0 := by
  have p0 : 0 < p := by have := D.guard.room; omega
  have hle : h ≤ p := Nat.le_of_dvd p0 D.h_p
  have m3 := D.guard.three
  have R0 := D.pulse.positive
  have m0 : 0 < S.m := by omega
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have fit : p+r ≤ S.m+(R+s) := by omega
  have residue := (tied_companion_grid_iff (D.h_p.trans D.guard.p_dvd) D.h_p hs fit).1 companion
  have A : f (-((S.m-t : ℕ) : ℤ)) = f (-((S.m : ℕ) : ℤ)) := by
    apply tied_periodic_eq_of_dvd per
    have e : -(((S.m-t : ℕ) : ℤ)) - (-((S.m : ℕ) : ℤ)) = (t : ℤ) := by omega
    rw [e]
    exact_mod_cast D.h_t
  have B : f (-((p+r : ℕ) : ℤ)) = f (-((R : ℕ) : ℤ)) := by
    apply tied_periodic_eq_of_dvd per
    have hpz : (h : ℤ) ∣ (p : ℤ) := by exact_mod_cast D.h_p
    have e : -(((p+r : ℕ) : ℤ)) - (-((R : ℕ) : ℤ)) = ((R : ℤ)-r)-p := by omega
    rw [e]
    exact dvd_sub residue hpz
  have x1 := slice S.m R m0 (by omega) (by omega)
  have x2 := slice R S.m R0 (by omega) (by omega)
  rw [← x1] at A
  rw [← x2] at B
  rw [A, B, S.X_skew S.m R, neg_add_cancel]

/-- The companion pulse/current mean vanishes on the real fitted class,
regardless of whether the current grid probes agree or have zero price. -/
theorem Carrier.tied_companion_current_mean_zero
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h),
      (TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t-p)
          (p+r+j*h+p) (S.m+R+s+t-(p+r+j*h)) R -
       TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t)
          (p+r+j*h) (S.m+R+s+t-(p+r+j*h)) R) = 0 := by
  have eq := Carrier.tied_companion_current_delta_sum S D F hs ct per slice r0 rh room companion
  rw [Carrier.tied_companion_pulse_pair_zero S D hs per slice r0 rh companion,
    mul_zero, zero_mul, neg_zero] at eq
  exact eq

/-- The chronologically correct companion scalar has no current-Y grid
probe term, even in the zero-price branch.  The remaining weighted X and
higher-Y second-difference comparison is kept at age `R+s`. -/
theorem Carrier.tied_companion_zero_price_higher_balance
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    TiedCompanionHigherBalance S p h t R s r := by
  have eq := Carrier.tied_companion_scalar_obstruction S D F hs sh ct per slice r0 rh room companion
  rw [Carrier.tied_companion_pulse_pair_zero S D hs per slice r0 rh companion,
    mul_zero, zero_mul, zero_add] at eq
  exact eq

/-- Every high-X read in the companion weight has one genuine h-grid leg
and one private leg.  Its skew reflection stays at the same total and
within the real box; no higher-X period is used. -/
theorem Carrier.tied_companion_high_X_grid_leg
    {d p q h t d' R s r j : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (jL : j < p/h) :
    let b := p+r+j*h
    let g := S.m+(R+s)-b
    0 < b ∧ b+p ≤ S.m+S.c ∧ 0 < g-p ∧ g ≤ S.m+S.c ∧
    (h ∣ g ∧ h ∣ g-p) ∧ (¬h ∣ b ∧ ¬h ∣ b+p) ∧
    S.X b g-S.X (b+p) (g-p) =
      S.X (g-p) (b+p)-S.X g b := by
  have h0 : 0 < h := by have := D.short; omega
  have Lh : (p/h)*h = p := by rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have mult := Nat.mul_le_mul_right h (show j+1 ≤ p/h by omega)
  have e : (j+1)*h = j*h+h := by ring
  have b_lt : p+r+j*h < 2*p := by nlinarith [mult, e, Lh]
  have p0 : 0 < p := by have := D.guard.room; omega
  have m3 := D.guard.three
  have R0 := D.pulse.positive
  have pfit : p+r+j*h ≤ S.m+(R+s) := by omega
  let b := p+r+j*h
  let g := S.m+(R+s)-b
  have ggrid : h ∣ g := by
    have d := Nat.dvd_sub companion (dvd_mul_left h j)
    have e : S.m+(R+s)-(p+r)-j*h = g := by dsimp [g, b]; omega
    exact e ▸ d
  have gmin : p < g := by dsimp [g, b]; omega
  have gpgrid : h ∣ g-p := Nat.dvd_sub ggrid D.h_p
  have off_r : ¬h ∣ r := by intro div; have := Nat.le_of_dvd r0 div; omega
  have offb : ¬h ∣ b := by
    intro div
    have d := Nat.dvd_sub div (dvd_add D.h_p (dvd_mul_left h j))
    have eq : b-(p+j*h) = r := by dsimp [b]; omega
    exact off_r (eq ▸ d)
  have offbp : ¬h ∣ b+p := by
    intro div
    have d := Nat.dvd_sub div D.h_p
    exact offb (by simpa using d)
  have gmax : g ≤ S.m := by dsimp [g, b]; omega
  have mate : S.m+(R+s)-(b+p) = g-p := by dsimp [g]; omega
  have actual :
      S.X b g-S.X (b+p) (g-p) = S.X (g-p) (b+p)-S.X g b := by
    rw [S.X_skew b g, S.X_skew (b+p) (g-p)]
    ring
  exact ⟨by omega, by omega, by omega, by omega,
    ⟨ggrid, gpgrid⟩, ⟨offb, offbp⟩, actual⟩

/-- The exact companion balance can be written entirely with the actual
grid-leg reflections of the high-X coefficients. -/
theorem Carrier.tied_companion_balance_grid_leg
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r))
    (balance : TiedCompanionHigherBalance S p h t R s r) :
    (∑ j ∈ range (p/h),
      (S.X (S.m+(R+s)-(p+r+j*h+p)) (p+r+j*h+p) -
       S.X (S.m+(R+s)-(p+r+j*h)) (p+r+j*h)) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
    S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p)) := by
  have terms : (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
      ∑ j ∈ range (p/h),
      (S.X (S.m+(R+s)-(p+r+j*h+p)) (p+r+j*h+p) -
       S.X (S.m+(R+s)-(p+r+j*h)) (p+r+j*h)) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t)) := by
    refine sum_congr rfl fun j hj => ?_
    have geo := Carrier.tied_companion_high_X_grid_leg S D r0 rh room companion (mem_range.mp hj)
    dsimp only at geo
    have mate : S.m+(R+s)-(p+r+j*h+p) = S.m+(R+s)-(p+r+j*h)-p := by omega
    rw [mate, geo.2.2.2.2.2.2]
  change _ = _ at balance
  rw [terms] at balance
  exact balance

/-- If the real old support starts beyond `p`, the entire weighted
companion high-X sum vanishes even at zero price and without normalizing
the current Y grid probes. -/
theorem Carrier.tied_companion_weighted_zero_of_later_support
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (pQ : p < S.Q) :
    TiedCompanionWeightedHighX S p h t R s r := by
  have balance := Carrier.tied_companion_zero_price_higher_balance S D F hs sh ct per slice
    r0 rh room companion
  have zero := Carrier.tied_old_p_zero_of_support_minimum S (by have := D.guard.three; omega) pQ
  unfold TiedCompanionHigherBalance at balance
  rw [zero, zero_mul] at balance
  exact balance

/-- A separately proved pair of actual high-Y p-steps would pay the same
weighted sum.  Both steps are at age `R+s`, never at the current age `s`. -/
theorem Carrier.tied_companion_weighted_zero_of_two_high_Y_steps
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r))
    (step1 : Guard.layer S.Y S.m (R+s) (R+s+t) =
      Guard.layer S.Y S.m (R+s) (R+s+t+p))
    (step2 : Guard.layer S.Y S.m (R+s) (R+s+t+p) =
      Guard.layer S.Y S.m (R+s) (R+s+t+2*p)) :
    TiedCompanionWeightedHighX S p h t R s r := by
  have balance := Carrier.tied_companion_zero_price_higher_balance S D F hs sh ct per slice
    r0 rh room companion
  unfold TiedCompanionHigherBalance at balance
  rw [step1, step2] at balance
  have z : Guard.layer S.Y S.m (R+s) (R+s+t+2*p) +
      Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
      2*Guard.layer S.Y S.m (R+s) (R+s+t+2*p) = 0 := by ring
  rw [z, mul_zero] at balance
  exact balance

/-- If a further fourth high-Y probe is needed, the true `m=3p` case is a
zero tail, while `m≥4p` makes the same coordinate a proper physical read. -/
theorem Guard.tied_fourth_higher_probe_geometry {X Y : ℕ → ℕ → HField}
    {m p U t : ℕ} (G : Guard X Y m m 1 p) (t0 : 0 < t) (room : U+t < p) :
    (m = 3*p ∧ m+U < U+t+3*p ∧ Guard.layer Y m U (U+t+3*p) = 0) ∨
    (4*p ≤ m ∧ 0 < U+t+3*p ∧ U+t+3*p < m+U ∧
      0 < m+U-(U+t+3*p)) := by
  have p0 : 0 < p := by have := G.room; omega
  have three := G.three
  rcases lt_or_eq_of_le three with more | equal
  · right
    have div : p ∣ m-3*p := Nat.dvd_sub G.p_dvd (dvd_mul_left p 3)
    have lower := Nat.le_of_dvd (show 0 < m-3*p by omega) div
    have four : 4*p ≤ m := by omega
    exact ⟨four, by omega, by omega, by omega⟩
  · left
    refine ⟨equal.symm, by omega, ?_⟩
    unfold Guard.layer
    rw [ite_eq_right (by omega)]

/-- The true three-point higher-Y p-second-difference in the companion
balance, at its own chronological age. -/
noncomputable def TiedCompanionHighYSecond {d : ℕ}
    (S : Carrier HField d) (p t R s : ℕ) : HField :=
  Guard.layer S.Y S.m (R+s) (R+s+t) +
    Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
    2*Guard.layer S.Y S.m (R+s) (R+s+t+p)

/-- Exact criterion for the weighted high-X sum to vanish.  The remaining
condition is the actual old p-coefficient or the actual three-point high-Y
second difference; the current-age grid-probe difference has cancelled. -/
theorem Carrier.tied_companion_weighted_zero_iff
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    TiedCompanionWeightedHighX S p h t R s r ↔
      S.X (S.m-p) p = 0 ∨ TiedCompanionHighYSecond S p t R s = 0 := by
  have balance := Carrier.tied_companion_zero_price_higher_balance S D F hs sh ct per slice
    r0 rh room companion
  unfold TiedCompanionHigherBalance at balance
  unfold TiedCompanionWeightedHighX TiedCompanionHighYSecond
  rw [balance, mul_eq_zero]

/-- When the actual old p-site is active, paying the weighted companion
mean is *equivalent* to one fitted three-point higher-Y comparison. -/
theorem Carrier.tied_companion_weighted_zero_iff_second
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    TiedCompanionWeightedHighX S p h t R s r ↔ TiedCompanionHighYSecond S p t R s = 0 := by
  rw [Carrier.tied_companion_weighted_zero_iff S D F hs sh ct per slice r0 rh room companion]
  exact or_iff_right active

/-- Every actual change at a divisible age after the first pulse preserves
the restart data, strict earlier coefficients and the same first failure,
without requiring the current probes to agree. -/
theorem Carrier.tied_grid_age_change_ready
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (θ : HField) :
    let S' := S.change θ s F.positive
    Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
  let S' := S.change θ s F.positive
  have ch : Changed S.X S.Y S'.X S'.Y := by
    change Changed S.X S.Y (substXY (shift θ s) S.X) (substXY (shift θ s) S.Y)
    exact Changed.step θ s F.positive Changed.refl
  have guard' : Guard S'.X S'.Y S'.m S'.m 1 p := by
    change Guard (substXY (shift θ s) S.X) (substXY (shift θ s) S.Y) S.m S.m 1 p
    exact D.guard.tied_shift θ F.positive
  have profile' : Profile S'.Y S'.m S'.m p q t d' W := by
    change Profile (substXY (shift θ s) S.Y) S.m S.m p q t d' W
    exact Changed.tied_profile ch D.guard D.profile
  have tm : t ≤ S.m := by
    have := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
    have := D.guard.three
    omega
  obtain ⟨support', anchor'⟩ := Changed.tied_support_anchor ch D.guard tm D.support D.anchor
  have ready' : TiedRestartReady S' p q h t d' R W := by
    refine ⟨guard', profile', ?_, ?_, ?_, D.tpos, D.h_t, D.h_p, ?_, ?_⟩
    · change TiedFirstXPulse (substXY (shift θ s) S.X) S.m (S.m+S.c) R
      exact TiedFirstXPulse.tied_shift_above D.guard D.pulse Rs θ
    · simpa only [S', Carrier.change] using D.pulse_fit
    · simpa only [S', Carrier.change] using D.short
    · simpa only [S', Carrier.change] using support'
    · simpa only [S', Carrier.change] using anchor'
  have below : TiedBelowSame S.X S.Y S'.X S'.Y S.m s := by
    change TiedBelowSame S.X S.Y (substXY (shift θ s) S.X) (substXY (shift θ s) S.Y) S.m s
    exact D.guard.tied_shift_below_same F.positive θ
  have first' : TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
    change TiedFirstYFailure (substXY (shift θ s) S.Y) S.m (S.m+S.c) h s
    exact TiedFirstYFailure.tied_shift_divisible D.guard F (D.h_p.trans D.guard.p_dvd) hs D.support θ
  exact ⟨ch, ready', below, first'⟩

/-- In the zero-price branch, every same-order scalar preserves the actual
failure and its current-probe difference; on that same changed carrier the
pulse/current contribution is still paired away and the exact high-age
companion balance holds. -/
theorem Carrier.tied_zero_price_every_scalar
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (sh : s ≤ h) (ct : S.c < t)
    (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (fit : t+s+p < S.m)
    (same_price : Guard.layer S.Y S.m 0 (S.m-(t+s)) = Guard.layer S.Y S.m 0 (S.m-t))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (θ : HField) :
    let S' := S.change θ s F.positive
    Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      (Guard.layer S'.Y S'.m s (S'.m-t)-Guard.layer S'.Y S'.m s (S'.m-t-p) =
        Guard.layer S.Y S.m s (S.m-t)-Guard.layer S.Y S.m s (S.m-t-p)) ∧
      TiedCompanionHigherBalance S' p h t R s r := by
  let S' := S.change θ s F.positive
  have ready := Carrier.tied_grid_age_change_ready S D F Rs hs θ
  change Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
    TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
    TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s at ready
  obtain ⟨ch, D', below, F'⟩ := ready
  have probe_invariant : Guard.layer S'.Y S'.m s (S'.m-t)-Guard.layer S'.Y S'.m s (S'.m-t-p) =
      Guard.layer S.Y S.m s (S.m-t)-Guard.layer S.Y S.m s (S.m-t-p) := by
    change Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) -
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p) = _
    exact D.guard.tied_zero_price_probe_invariant D.profile F.positive D.tpos fit same_price θ
  have slice' : ∀ u w : ℕ, 0 < u → u < S'.m+R → u+w = S'.m+R → S'.X u w = f (-u) := by
    change ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S'.X u w = f (-u)
    exact TiedBelowSame.tied_first_pulse_slice below Rs slice
  have ct' : S'.c < t := by simpa only [S', Carrier.change] using ct
  have companion' : h ∣ S'.m+(R+s)-(p+r) := by simpa only [S', Carrier.change] using companion
  have balance := Carrier.tied_companion_zero_price_higher_balance S' D' F' hs sh ct' per slice'
    r0 rh room companion'
  exact ⟨ch, D', below, F', probe_invariant, balance⟩

end SkewExistenceAyb.Induction
