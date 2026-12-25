/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedActivePSite

/-! Direct physical probes for the active-p mixed X step. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- The leading probe and two private leading legs are all genuine proper
sites for the two fitted mixed-step comparisons. -/
theorem Guard.tied_mixed_X_probe_geometry {X Y : ℕ → ℕ → HField}
    {m p h t R s : ℕ} (G : Guard X Y m m 1 p)
    (ht : h ∣ t) (hp : h ∣ p) (hs : h ∣ s) (hR : ¬h ∣ R)
    (t0 : 0 < t) (room : R+s+t < p) :
    let U := R+s
    let b1 := U+t+p
    let b2 := U+t+2*p
    let a1 := m-(t+p)
    let a2 := m-(t+2*p)
    0 < b1 ∧ 0 < b2 ∧ b2 < m ∧
    0 < a2 ∧ a1 < m ∧
    ¬h ∣ b1 ∧ ¬h ∣ b2 ∧ h ∣ a1 ∧ h ∣ a2 ∧
    a1+b1 = m+U ∧ a2+b2 = m+U := by
  have hm : h ∣ m := hp.trans G.p_dvd
  have m3 := G.three
  have off (k : ℕ) : ¬h ∣ R+s+t+k*p := by
    intro div
    have grid : h ∣ s+t+k*p := dvd_add (dvd_add hs ht) (dvd_mul_of_dvd_right hp k)
    have sub := Nat.dvd_sub div grid
    apply hR
    have e : R+s+t+k*p-(s+t+k*p) = R := by omega
    exact e ▸ sub
  have grid1 : h ∣ m-(t+p) := Nat.dvd_sub hm (dvd_add ht hp)
  have grid2 : h ∣ m-(t+2*p) := Nat.dvd_sub hm (dvd_add ht (dvd_mul_of_dvd_right hp 2))
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, grid1, grid2, by omega, by omega⟩
  · simpa only [one_mul] using off 1
  · exact off 2

/-- One fitted old-X-active triple.  At first divisible age its actual
higher-Y difference is priced by the pulse/current term and the genuine
higher-X/leading-Y endpoint term. -/
theorem Guard.tied_old_active_triple_price {X Y : ℕ → ℕ → HField}
    {m p h M R s x b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (hp : h ∣ p) (sh : s ≤ h) (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (xm : x ≤ m) (bM : b ≤ M) (cM : c ≤ M)
    (sum : (m-x)+b+c = m+m+(R+s)) (active : X (m-x) x ≠ 0)
    (zb : X b (m-b) = 0) (zc : X c (m-c) = 0) :
    X (m-x) x *
      (Guard.layer Y m (R+s) b+Guard.layer Y m (R+s) c) =
      TiedMixedTerm X Y m (R+s) (m-x) b c R +
        TiedMixedTerm X Y m (R+s) (m-x) b c (R+s) := by
  have za : Guard.layer Y m 0 (m-x) = 0 := by
    apply (G.active_guard 0 (by simp) (m-x) (by omega)).1
    simpa [Nat.sub_sub_self xm] using active
  have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
  have old : TiedMixedTerm X Y m (R+s) (m-x) b c 0 =
      -(X (m-x) x * (Guard.layer Y m (R+s) b+Guard.layer Y m (R+s) c)) := by
    unfold TiedMixedTerm
    simp only [Nat.sub_zero, zb, zc, zb', zc', sub_self, zero_mul, add_zero,
      Nat.sub_sub_self xm, G.skX x (m-x)]
    ring
  have eq := G.tied_three_chronological_terms pol pulse F hp sh Rbox sbox
    (a := m-x) (b := b) (c := c) (by omega) bM cM sum
  rw [old] at eq
  linear_combination -eq

/-- The two actual active-X triples, placed against the same nonzero Y
probe `m-t`, isolate the exact high-X mixed p-difference.  The only
remaining terms are their *physical* pulse/current and old-X/higher-Y
differences. -/
theorem Carrier.tied_mixed_X_direct_probe_equation
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    let U := R+s
    let a := S.m-p
    let b1 := U+t+p
    let b2 := U+t+2*p
    let c1 := S.m-t
    let c2 := S.m-(t+p)
    let v := Guard.layer S.Y S.m U
    let residual :=
      S.X a p * ((v b1+v c1)-(v b2+v c2)) -
        (TiedMixedTerm S.X S.Y S.m U a b1 c1 R -
         TiedMixedTerm S.X S.Y S.m U a b2 c2 R)
    Guard.layer S.Y S.m 0 c1 *
      (S.X c2 (U+t+p)-S.X (S.m-(t+2*p)) (U+t+2*p)) = residual := by
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have R0 := D.pulse.positive
  have hs0 := F.positive
  let U := R+s
  let a := S.m-p
  let b1 := U+t+p
  let b2 := U+t+2*p
  let c1 := S.m-t
  let c2 := S.m-(t+p)
  let v := Guard.layer S.Y S.m U
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have off_b (k : ℕ) : ¬h ∣ U+t+k*p := by
    intro div
    have grid : h ∣ s+t+k*p := dvd_add (dvd_add hs D.h_t) (dvd_mul_of_dvd_right D.h_p k)
    have sub := Nat.dvd_sub div grid
    apply hR
    have e : U+t+k*p-(s+t+k*p) = R := by dsimp [U]; omega
    exact e ▸ sub
  have yb1 : Guard.layer S.Y S.m 0 b1 = 0 := by
    apply tied_layer_off_grid D.support
    simpa [b1] using off_b 1
  have yb2 : Guard.layer S.Y S.m 0 b2 = 0 := tied_layer_off_grid D.support (off_b 2)
  have ya : Guard.layer S.Y S.m 0 a = 0 := by
    apply (D.guard.active_guard 0 (by simp) a (by dsimp [a]; omega)).1
    simpa [a, Nat.sub_sub_self (show p ≤ S.m by omega)] using active
  have yc2 : Guard.layer S.Y S.m 0 c2 = Guard.layer S.Y S.m 0 c1 := by
    have h := D.profile.tied_probe_leading D.tpos (i := 1) (by omega)
    have e : S.m-(t+p) = S.m-t-p := by omega
    simpa [c1, c2, e] using h
  have no_t : ¬p ∣ t := by
    intro d
    have le := Nat.le_of_dvd D.tpos d
    omega
  have no1 : ¬p ∣ t+p := by
    intro d
    have sub := Nat.dvd_sub d (dvd_refl p)
    apply no_t
    simpa using sub
  have offc1 : ¬p ∣ c1 := by
    intro d
    have diff := Nat.dvd_sub D.guard.p_dvd d
    have eq : S.m-c1 = t := by dsimp [c1]; omega
    exact no_t (eq ▸ diff)
  have offc2 : ¬p ∣ c2 := by
    intro d
    have diff := Nat.dvd_sub D.guard.p_dvd d
    have eq : S.m-c2 = t+p := by dsimp [c2]; omega
    exact no1 (eq ▸ diff)
  have offb1 : ¬p ∣ b1 := by
    intro d
    have hpdiv := dvd_mul_left p 1
    have sub := Nat.dvd_sub d hpdiv
    have base0 : 0 < U+t := by dsimp [U]; omega
    have e : b1-1*p = U+t := by dsimp [b1]; omega
    have le := Nat.le_of_dvd base0 (e ▸ sub)
    omega
  have offb2 : ¬p ∣ b2 := by
    intro d
    have hpdiv := dvd_mul_left p 2
    have sub := Nat.dvd_sub d hpdiv
    have base0 : 0 < U+t := by dsimp [U]; omega
    have e : b2-2*p = U+t := by dsimp [b2]; omega
    have le := Nat.le_of_dvd base0 (e ▸ sub)
    omega
  have zc1 := D.guard.tied_old_off_grid (dvd_refl p) offc1
  have zc2 := D.guard.tied_old_off_grid (dvd_refl p) offc2
  have zb1 := D.guard.tied_old_off_grid (dvd_refl p) offb1
  have zb2 := D.guard.tied_old_off_grid (dvd_refl p) offb2
  have eq1 := D.guard.tied_old_active_triple_price S.polarized D.pulse F D.h_p sh
    (by have := D.pulse_fit; omega) F.total_fit (x := p) (b := b1) (c := c1)
    (by omega) (by dsimp [b1, U]; omega) (by dsimp [c1]; omega) (by dsimp [c1, b1, U]; omega)
    active zb1 zc1
  have eq2 := D.guard.tied_old_active_triple_price S.polarized D.pulse F D.h_p sh
    (by have := D.pulse_fit; omega) F.total_fit (x := p) (b := b2) (c := c2)
    (by omega) (by dsimp [b2, U]; omega) (by dsimp [c2]; omega) (by dsimp [c2, b2, U]; omega)
    active zb2 zc2
  have high (b c : ℕ) (yb : Guard.layer S.Y S.m 0 b = 0)
      (yc : Guard.layer S.Y S.m 0 c = Guard.layer S.Y S.m 0 c1) :
      TiedMixedTerm S.X S.Y S.m U a b c U =
      (S.X (S.m+U-b) b-S.X a (S.m+U-a))*Guard.layer S.Y S.m 0 c1 := by
    unfold TiedMixedTerm
    simp only [Nat.sub_self, ya, yb, yc, mul_zero, add_zero]
  rw [show S.m-p = a by rfl] at eq1 eq2
  rw [high b1 c1 yb1 rfl] at eq1
  rw [high b2 c2 yb2 yc2] at eq2
  have e1 : S.m+U-b1 = c2 := by dsimp [c2, b1]; omega
  have e2 : S.m+U-b2 = S.m-(t+2*p) := by dsimp [b2]; omega
  rw [e1] at eq1
  rw [e2] at eq2
  -- The direct comparison leaves the explicitly displayed old-higher Y term.
  dsimp only
  change _ = S.X a p * ((v b1+v c1)-(v b2+v c2)) -
    (TiedMixedTerm S.X S.Y S.m U a b1 c1 R-TiedMixedTerm S.X S.Y S.m U a b2 c2 R)
  dsimp only [v, U] at *
  linear_combination -eq1+eq2

/-- The direct physical probe pair reduces the mixed high-X step to the
actual higher-Y second difference after the current pulse terms cancel.
No companion-mean equivalence is used to obtain this equation. -/
theorem Carrier.tied_mixed_X_step_direct_price
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    Guard.layer S.Y S.m 0 (S.m-t) *
      (S.X (S.m-(t+p)) (R+s+t+p) - S.X (S.m-(t+2*p)) (R+s+t+2*p)) =
      -(S.X (S.m-p) p * TiedCompanionHighYSecond S p t R s) := by
  have eq := Carrier.tied_mixed_X_direct_probe_equation S D F hs sh r0 rh room companion active
  have pulse := (Carrier.tied_active_p_pulse_and_leading_cancel S D F hs ct per slice
    r0 rh room companion).1
  dsimp only at eq
  rw [← pulse, sub_self] at eq
  simp only [sub_zero] at eq
  have s1 := D.guard.layer_skew (s := R+s) (c := S.m-t) (by have := D.guard.three; omega)
  have s2 := D.guard.layer_skew (s := R+s) (c := S.m-(t+p)) (by have := D.guard.three; omega)
  have e1 : S.m+(R+s)-(S.m-t) = R+s+t := by have := D.guard.three; omega
  have e2 : S.m+(R+s)-(S.m-(t+p)) = R+s+t+p := by have := D.guard.three; omega
  rw [e1] at s1
  rw [e2] at s2
  rw [s1, s2] at eq
  unfold TiedCompanionHighYSecond
  linear_combination eq

/-- The extra physical condition needed by this direct placement is the
explicit cancellation of the higher-Y weighted bracket. -/
theorem Carrier.tied_mixed_X_step_of_direct_higher_balance
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0)
    (balance : S.X (S.m-p) p * TiedCompanionHighYSecond S p t R s = 0) :
    S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p) := by
  have eq := Carrier.tied_mixed_X_step_direct_price S D F hs sh ct per slice r0 rh room companion active
  rw [balance, neg_zero] at eq
  have diff := (mul_eq_zero.mp eq).resolve_left D.anchor
  exact (sub_eq_zero.mp diff).symm

/-- The direct physical price is a necessary-and-sufficient condition:
for an active old p-site, the desired mixed X p-step holds exactly when
the three true higher-Y reads have zero second difference. -/
theorem Carrier.tied_mixed_X_step_iff_direct_second_difference
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    (S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p)) ↔ TiedCompanionHighYSecond S p t R s = 0 := by
  have eq := Carrier.tied_mixed_X_step_direct_price S D F hs sh ct per slice r0 rh room companion active
  constructor
  · intro step
    rw [step, sub_self, mul_zero] at eq
    exact (mul_eq_zero.mp (neg_eq_zero.mp eq.symm)).resolve_left active
  · intro second
    exact Carrier.tied_mixed_X_step_of_direct_higher_balance S D F hs sh ct per slice
      r0 rh room companion active (by rw [second, mul_zero])

/-- At the true three-block boundary the *previous* reflected X mate is a
literal positive grid-leg coefficient: it is not a missing or zero axis.
Consequently skewness alone supplies no equality of the two later reads. -/
theorem Carrier.tied_mixed_X_three_block_endpoint
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (boundary : S.m = 3*p) :
    0 < S.m-(t+2*p) ∧ 0 < S.m-(t+p) ∧
      S.m-(t+2*p) < p ∧ p < S.m-(t+p) ∧
      S.m-(t+2*p) ≤ S.m+S.c ∧ R+s+t+2*p ≤ S.m+S.c ∧
      S.m-(t+p) ≤ S.m+S.c ∧ R+s+t+p ≤ S.m+S.c ∧
      h ∣ S.m-(t+2*p) ∧ h ∣ S.m-(t+p) ∧
      ¬h ∣ R+s+t+2*p ∧ ¬h ∣ R+s+t+p := by
  have fits := Carrier.tied_active_p_reflected_X_pair_fits S D hs r0 rh room companion
  have p0 : 0 < p := by have := D.guard.room; omega
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have t0 := D.tpos
  rcases fits with ⟨⟨a0, b0, aM, bM, ah, bh⟩, ⟨c0, d0, cM, dM, ch, dh⟩⟩
  exact ⟨a0, c0, by omega, by omega, aM, bM, cM, dM, ah, ch, bh, dh⟩

/-- In the four-or-more-block case the next later mixed X pair is also
physically fitted; this is only a placement, not an inferred p-step. -/
theorem Carrier.tied_mixed_X_fourth_pair_fits
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (blocks : 4*p ≤ S.m) :
    0 < S.m-(t+3*p) ∧ 0 < R+s+t+3*p ∧
      S.m-(t+3*p) ≤ S.m+S.c ∧ R+s+t+3*p ≤ S.m+S.c ∧
      h ∣ S.m-(t+3*p) ∧ ¬h ∣ R+s+t+3*p := by
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have grid : h ∣ S.m-(t+3*p) :=
    Nat.dvd_sub hm (dvd_add D.h_t (dvd_mul_of_dvd_right D.h_p 3))
  have off : ¬h ∣ R+s+t+3*p := by
    intro d
    have sub := Nat.dvd_sub d (dvd_add (dvd_add hs D.h_t) (dvd_mul_of_dvd_right D.h_p 3))
    apply hR
    have e : R+s+t+3*p-(s+t+3*p) = R := by omega
    exact e ▸ sub
  have p0 : 0 < p := by have := D.guard.room; omega
  exact ⟨by omega, by omega, by omega, by omega, grid, off⟩

/-- At the three-block boundary the fourth higher-Y read is a true zero
and cannot be used as an additional in-box equation. -/
theorem Carrier.tied_mixed_X_three_block_true_tail
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (room : R+s+t < p) (active : S.X (S.m-p) p ≠ 0) (boundary : S.m = 3*p) :
    S.m+S.c < R+s+t+3*p ∧ Guard.layer S.Y S.m (R+s) (R+s+t+3*p) = 0 := by
  have cases := Carrier.tied_active_p_next_probe_cases S D F hs sh room active
  rcases cases with ⟨_, outside, zero⟩ | ⟨four, _, _, _⟩
  · exact ⟨outside, zero⟩
  · have p0 : 0 < p := by have := D.guard.room; omega
    omega

/-- The separate fourth-probe equation available in the four-block regime.
It is a first difference with its own physical pulse and high-X drive, not
an inferred higher-Y period. -/
theorem Carrier.tied_mixed_X_fourth_probe_equation
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (room : R+s+t < p) (active : S.X (S.m-p) p ≠ 0) (blocks : 4*p ≤ S.m) :
    0 < R+s+t+3*p ∧ R+s+t+3*p < S.m ∧
      S.X (S.m-p) p *
        (Guard.layer S.Y S.m (R+s) (R+s+t+3*p) -
          Guard.layer S.Y S.m (R+s) (R+s+t+2*p)) =
        TiedActivePDrive S.X S.Y S.m p t R s 2 := by
  have cases := Carrier.tied_active_p_next_probe_cases S D F hs sh room active
  rcases cases with ⟨eq, _, _⟩ | ⟨_, pos, fit, equation⟩
  · have p0 : 0 < p := by have := D.guard.room; omega
    omega
  · exact ⟨pos, fit, equation⟩

/-- Two genuinely fitted active-p probe equations produce the mixed X step
only after their complete physical pulse/leading-X drives are shown equal. -/
theorem Carrier.tied_mixed_X_step_of_equal_actual_drives
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0)
    (drives : TiedActivePDrive S.X S.Y S.m p t R s 1 =
      TiedActivePDrive S.X S.Y S.m p t R s 0) :
    S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p) := by
  have second := (Carrier.tied_active_p_second_difference_iff_drives S D F sh room active).2 drives
  exact (Carrier.tied_mixed_X_step_iff_direct_second_difference S D F hs sh ct per slice
    r0 rh room companion active).2 second

end SkewExistenceAyb.Induction
