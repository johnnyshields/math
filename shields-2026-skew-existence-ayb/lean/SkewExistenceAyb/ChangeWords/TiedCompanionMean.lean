/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedInactiveCyclicMean

/-! True paired leading-Y means at the companion residue. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- The actual leading-Y value on every proper diagonal site agrees with
the p-cycle induced by the original profile. -/
theorem Profile.tied_leading_cycle_read {Y : ℕ → ℕ → HField}
    {m p q t d z : ℕ} [NeZero p] {W : ℤ → HField}
    (P : Profile Y m m p q t d W) (z0 : 0 < z) (zm : z < m) :
    Guard.layer Y m 0 z = TiedPulseCycle W p (z : ZMod p) := by
  have val := tied_pulse_cycle_int P.per (z : ℤ)
  unfold Guard.layer
  rw [ite_eq_left (by omega), Nat.add_zero, P.diag z z0 zm]
  simpa using val.symm

/-- The actual leading cycle is odd on the old p-cycle, including the
real zero residue; no exceptional point is filled. -/
theorem Profile.tied_leading_cycle_odd {X Y : ℕ → ℕ → HField}
    {m p q t d : ℕ} [NeZero p] {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W) (z : ZMod p) :
    TiedPulseCycle W p (-z) = -TiedPulseCycle W p z := by
  have odd : W (-((z.val : ℕ) : ℤ)) = -W (z.val : ℤ) := by
    have period : W ((m : ℤ)-(z.val : ℤ)) = W (-((z.val : ℕ) : ℤ)) := by
      apply tied_periodic_eq_of_dvd P.per
      have e : ((m : ℤ)-(z.val : ℤ)) - (-((z.val : ℕ) : ℤ)) = (m : ℤ) := by ring
      rw [e]
      exact_mod_cast G.p_dvd
    have h := P.odd (z.val : ℤ)
    rw [period] at h
    exact h
  have val := tied_pulse_cycle_int P.per (-((z.val : ℕ) : ℤ))
  have cast : ((-((z.val : ℕ) : ℤ) : ℤ) : ZMod p) = -z := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [cast] at val
  rw [val, odd]
  rfl

/-- Oddness cancels the complete true leading h-grid class in a paired
sum, with characteristic-zero cancellation only after summation. -/
theorem Profile.tied_leading_grid_sum_zero {X Y : ℕ → ℕ → HField}
    {m p q h t d : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W) (hp : h ∣ p) :
    ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, TiedPulseCycle W p z = 0 := by
  have neg := SkewExistenceAyb.ChangeWords.sum_grid_neg hp (TiedPulseCycle W p)
  have eq : (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, -TiedPulseCycle W p z) =
      ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, TiedPulseCycle W p z := by
    calc
      _ = ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, TiedPulseCycle W p (-z) := by
        refine sum_congr rfl fun z hz => ?_
        exact (P.tied_leading_cycle_odd G z).symm
      _ = _ := neg
  rw [sum_neg_distrib] at eq
  have z : (2 : HField) * (∑ x ∈ SkewExistenceAyb.ChangeWords.grid hp, TiedPulseCycle W p x) = 0 := by
    linear_combination -eq
  exact (mul_eq_zero.mp z).resolve_left two_ne_zero

/-- Reflection and translation enumerate the same finite h-grid class;
the complete odd leading-profile sum stays zero. -/
theorem Profile.tied_leading_grid_reverse_sum_zero {X Y : ℕ → ℕ → HField}
    {m p q h t d : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W) (hp : h ∣ p)
    (base : ZMod p) (base_grid : ZMod.castHom hp (ZMod h) base = 0) :
    ∑ j ∈ range (p/h), TiedPulseCycle W p (base-((j*h : ℕ) : ZMod p)) = 0 := by
  let V := TiedPulseCycle W p
  have zero := P.tied_leading_grid_sum_zero G hp
  have neg := SkewExistenceAyb.ChangeWords.sum_grid_neg hp (fun z => V (base+z))
  have shift := SkewExistenceAyb.ChangeWords.sum_grid_shift hp V base_grid
  have reverse : (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (base-z)) =
      ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V z := by
    calc
      _ = ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (base+z) := by
        simpa only [sub_eq_add_neg] using neg
      _ = ∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (z+base) := by
        refine sum_congr rfl fun z hz => ?_
        rw [add_comm]
      _ = _ := shift
  rw [zero] at reverse
  have enum : (∑ z ∈ SkewExistenceAyb.ChangeWords.grid hp, V (base-z)) =
      ∑ j ∈ range (p/h), V (base-((j*h : ℕ) : ZMod p)) := by
    rw [← tied_grid_enum hp, sum_image]
    exact tied_grid_enum_injective hp
  rw [enum] at reverse
  exact reverse

/-- A reflected h-grid mean formed from actual proper leading-Y exponents
vanishes.  The abstract cyclic values are used only after matching each
real physical read. -/
theorem Profile.tied_actual_leading_reverse_mean_zero
    {X Y : ℕ → ℕ → HField} {m p q h t d : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W) (hp : h ∣ p)
    (site : ℕ → ℕ) (base : ZMod p)
    (base_grid : ZMod.castHom hp (ZMod h) base = 0)
    (fit : ∀ j < p/h, 0 < site j ∧ site j < m)
    (phase : ∀ j < p/h, (site j : ZMod p) = base-((j*h : ℕ) : ZMod p)) :
    ∑ j ∈ range (p/h), Guard.layer Y m 0 (site j) = 0 := by
  have zero := P.tied_leading_grid_reverse_sum_zero G hp base base_grid
  have eqsum : (∑ j ∈ range (p/h), Guard.layer Y m 0 (site j)) =
      ∑ j ∈ range (p/h), TiedPulseCycle W p (base-((j*h : ℕ) : ZMod p)) := by
    refine sum_congr rfl fun j hj => ?_
    have jL := mem_range.mp hj
    rw [P.tied_leading_cycle_read (fit j jL).1 (fit j jL).2, phase j jL]
  rw [eqsum, zero]

/-- The higher-data period bound fits the entire pair of leading probes at
the first-divisible age, with `h ∣ q` stated rather than inferred. -/
theorem Carrier.tied_companion_probe_room
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (ct : S.c < t) (sh : s ≤ h) (hq : h ∣ q) (q0 : 0 < q) :
    R+s+t < p := by
  have hle : h ≤ q := Nat.le_of_dvd q0 hq
  have p0 : 0 < p := by have := D.guard.room; omega
  have dle : d' ≤ p := Nat.le_of_dvd p0 D.profile.dp
  have bound := D.profile.bound
  have Rc := D.pulse_fit
  omega

/-- At the actual companion probe placements, the complementary leading-Y
legs form a real skew-paired h-grid mean. -/
theorem Carrier.tied_companion_probe_leading_mean_zero
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h), Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) = 0 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have m3 := D.guard.three
  let L := p/h
  let c : ℕ → ℕ := fun j => S.m+R+s+t-(p+r+j*h)
  have Leq : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have cfit (j : ℕ) (jL : j < L) : 0 < c j ∧ c j < S.m := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have high : p+r+j*h < 2*p := by nlinarith [mul, e, Leq]
    dsimp [c]
    omega
  let base : ZMod p := (c 0 : ZMod p)
  have base_grid : ZMod.castHom D.h_p (ZMod h) base = 0 := by
    have hp_bound : h ≤ p := Nat.le_of_dvd p0 D.h_p
    have e : c 0 = S.m+(R+s)-(p+r)+t := by dsimp [c]; omega
    have div : h ∣ c 0 := by rw [e]; exact dvd_add companion D.h_t
    change (ZMod.castHom D.h_p (ZMod h)) ((c 0 : ℕ) : ZMod p) = 0
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 div
  have phase (j : ℕ) (jL : j < L) :
      (c j : ZMod p) = base-((j*h : ℕ) : ZMod p) := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e' : (j+1)*h = j*h+h := by ring
    have high : p+r+j*h < 2*p := by nlinarith [mul, e', Leq]
    have eq : c j+j*h = c 0 := by dsimp [c]; omega
    have cast := congrArg (fun n : ℕ => (n : ZMod p)) eq
    push_cast at cast ⊢
    dsimp only [base]
    linear_combination cast
  have result := D.profile.tied_actual_leading_reverse_mean_zero D.guard D.h_p c base base_grid cfit phase
  simpa only [c, L] using result

/-- The two high-X probe endpoints are paired with their actual skew
reflections at total `m+R+s`; no lower-grade pulse is substituted. -/
theorem Guard.tied_companion_high_X_reflection {X Y : ℕ → ℕ → HField}
    {m p t R s M : ℕ} (G : Guard X Y m m 1 p)
    (_fit : t+p ≤ m) (_box : R+s+t+p ≤ M) :
    X (m-t) (R+s+t) - X (m-t-p) (R+s+t+p) =
      -(X (R+s+t) (m-t) - X (R+s+t+p) (m-t-p)) := by
  rw [G.skX (m-t) (R+s+t), G.skX (m-t-p) (R+s+t+p)]
  ring

/-- The reflected high-X endpoint pair is paid in the actual companion
h-class mean, by the real paired leading-Y sum. -/
theorem Carrier.tied_companion_reflected_probe_mean_zero
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h),
      (S.X (R+s+t) (S.m-t) - S.X (R+s+t+p) (S.m-t-p)) *
        Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) = 0 := by
  rw [← mul_sum, Carrier.tied_companion_probe_leading_mean_zero S D r0 rh room companion, mul_zero]

/-- At the companion residue the complete mean of the *actual* leading-Y
c-legs is zero by skew-pairing on the genuine p-cycle.  All c-exponents are
strictly inside the old diagonal. -/
theorem Carrier.tied_companion_leading_mean_zero
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (ct : S.c < t) (r0 : 0 < r) (rh : r < h)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h), Guard.layer S.Y S.m 0 (S.m+(R+s)-(p+r+j*h)) = 0 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpT : h ≤ t := Nat.le_of_dvd D.tpos D.h_t
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have m3 := D.guard.three
  have sC : s ≤ S.c := by have := F.total_fit; omega
  have Rc := D.pulse_fit
  have R0 := D.pulse.positive
  let L := p/h
  let c : ℕ → ℕ := fun j => S.m+(R+s)-(p+r+j*h)
  have Leq : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have cfit (j : ℕ) (jL : j < L) : 0 < c j ∧ c j < S.m := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have hi : p+r+j*h < 2*p := by nlinarith [mul, e, Leq]
    have low : R+s < p+r+j*h := by omega
    dsimp [c]
    omega
  let base : ZMod p := (c 0 : ZMod p)
  have base_grid : ZMod.castHom D.h_p (ZMod h) base = 0 := by
    change (ZMod.castHom D.h_p (ZMod h)) ((c 0 : ℕ) : ZMod p) = 0
    rw [map_natCast]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    simpa only [c, zero_mul, add_zero] using companion
  have phase (j : ℕ) (jL : j < L) :
      (c j : ZMod p) = base-((j*h : ℕ) : ZMod p) := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e' : (j+1)*h = j*h+h := by ring
    have hi : p+r+j*h < 2*p := by nlinarith [mul, e', Leq]
    have eq : c j+j*h = c 0 := by dsimp [c]; omega
    have cast := congrArg (fun n : ℕ => (n : ZMod p)) eq
    push_cast at cast ⊢
    dsimp only [base]
    linear_combination cast
  have read (j : ℕ) (jL : j < L) :
      Guard.layer S.Y S.m 0 (c j) = TiedPulseCycle W p (base-((j*h : ℕ) : ZMod p)) := by
    rw [D.profile.tied_leading_cycle_read (cfit j jL).1 (cfit j jL).2, phase j jL]
  have result := D.profile.tied_leading_grid_reverse_sum_zero D.guard D.h_p base base_grid
  change (∑ j ∈ range L, TiedPulseCycle W p (base-((j*h : ℕ) : ZMod p))) = 0 at result
  have eqsum : (∑ j ∈ range L, Guard.layer S.Y S.m 0 (c j)) =
      ∑ j ∈ range L, TiedPulseCycle W p (base-((j*h : ℕ) : ZMod p)) := by
    exact sum_congr rfl fun j hj => read j (mem_range.mp hj)
  rw [eqsum, result]

/-- Consequently the high-X endpoint difference multiplying the companion
leading-Y leg vanishes in the actual paired h-class sum. -/
theorem Carrier.tied_companion_high_endpoint_mean_zero
    {d p q h t d' R s r a a' : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (ct : S.c < t) (r0 : 0 < r) (rh : r < h)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h),
      (S.X a (S.m+(R+s)-a) - S.X a' (S.m+(R+s)-a')) *
        Guard.layer S.Y S.m 0 (S.m+(R+s)-(p+r+j*h)) = 0 := by
  rw [← mul_sum, Carrier.tied_companion_leading_mean_zero S D F ct r0 rh companion, mul_zero]

/-- At the first possible divisible Y age, all before-last mixed histories
except the genuine old-X/higher-Y endpoint vanish. -/
theorem Guard.tied_companion_before_last_first_divisible
    {X Y : ℕ → ℕ → HField} {m p h M R s a b c : ℕ}
    (G : Guard X Y m m 1 p) (pulse : TiedFirstXPulse X m M R)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (sh : s ≤ h)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) :
    TiedCompanionBeforeLast X Y m R s a b c = TiedMixedTerm X Y m (R+s) a b c 0 := by
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have low : (∑ u ∈ range R, TiedMixedTerm X Y m (R+s) a b c u) =
      TiedMixedTerm X Y m (R+s) a b c 0 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr pulse.positive)]
    intro u hu une
    have ur := mem_range.mp hu
    have u0 : 0 < u := by omega
    have mid (z : ℕ) (zM : z ≤ M) : X (m+u-z) z = 0 ∧ X z (m+u-z) = 0 := by
      rcases le_or_gt z (m+u) with fit | too
      · exact ⟨pulse.before u u0 ur _ (by omega) z zM (by omega),
          pulse.before u u0 ur z zM _ (by omega) (by omega)⟩
      · rw [Nat.sub_eq_zero_of_le too.le]
        exact ⟨G.rowX _, row0 _⟩
    obtain ⟨za', za⟩ := mid a aM
    obtain ⟨zb', zb⟩ := mid b bM
    obtain ⟨zc', zc⟩ := mid c cM
    simp only [TiedMixedTerm, za', za, zb', zb, zc', zc, sub_self, zero_mul, add_zero]
  have high : (∑ v ∈ range (s-1), TiedMixedTerm X Y m (R+s) a b c (R+1+v)) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    rw [mem_range] at hv
    have age0 : 0 < R+s-(R+1+v) := by omega
    have ages : R+s-(R+1+v) < s := by omega
    have off : ¬h ∣ R+s-(R+1+v) := by
      intro div
      have bound := Nat.le_of_dvd age0 div
      omega
    have za := F.off_grid_earlier_age (a := a) (hp.trans G.p_dvd) sbox ages off
    have zb := F.off_grid_earlier_age (a := b) (hp.trans G.p_dvd) sbox ages off
    have zc := F.off_grid_earlier_age (a := c) (hp.trans G.p_dvd) sbox ages off
    simp only [TiedMixedTerm, za, zb, zc, mul_zero, add_zero]
  unfold TiedCompanionBeforeLast
  rw [low, high, add_zero]

/-- The old-X/higher-Y endpoint difference of two companion probes is the
single actual old coefficient on their common third leg times a pair of
true higher-Y differences. -/
theorem Guard.tied_companion_old_endpoint_delta {X Y : ℕ → ℕ → HField}
    {m p U a a' b b' c : ℕ} (G : Guard X Y m m 1 p)
    (za : X a (m-a) = 0) (za' : X a' (m-a') = 0)
    (zb : X b (m-b) = 0) (zb' : X b' (m-b') = 0) :
    TiedMixedTerm X Y m U a' b' c 0 - TiedMixedTerm X Y m U a b c 0 =
      -(X c (m-c) *
        ((Guard.layer Y m U a'-Guard.layer Y m U a) +
         (Guard.layer Y m U b'-Guard.layer Y m U b))) := by
  have za1 : X (m-a) a = 0 := by rw [G.skX, za, neg_zero]
  have za2 : X (m-a') a' = 0 := by rw [G.skX, za', neg_zero]
  have zb1 : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zb2 : X (m-b') b' = 0 := by rw [G.skX, zb', neg_zero]
  simp only [TiedMixedTerm, Nat.add_zero, Nat.sub_zero, za, za', zb, zb',
    za1, za2, zb1, zb2, G.skX (m-c) c]
  ring

/-- Away from an actual old-active third leg, the before-last companion
history difference is zero, with no higher-Y period assumption. -/
theorem Guard.tied_companion_before_last_pair_of_inactive_c
    {X Y : ℕ → ℕ → HField} {m p h M R s a a' b b' c : ℕ}
    (G : Guard X Y m m 1 p) (pulse : TiedFirstXPulse X m M R)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (sh : s ≤ h)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (aM : a ≤ M) (a'M : a' ≤ M) (bM : b ≤ M) (b'M : b' ≤ M) (cM : c ≤ M)
    (za : X a (m-a) = 0) (za' : X a' (m-a') = 0)
    (zb : X b (m-b) = 0) (zb' : X b' (m-b') = 0) (zc : X c (m-c) = 0) :
    TiedCompanionBeforeLast X Y m R s a' b' c - TiedCompanionBeforeLast X Y m R s a b c = 0 := by
  rw [G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox a'M b'M cM,
    G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox aM bM cM,
    G.tied_companion_old_endpoint_delta za za' zb zb', zc, zero_mul, neg_zero]

/-- Among one actual h-spaced p-block there is at most one literal
p-grid third exponent.  This isolates, rather than deletes, the only
possible old-active companion history in that block. -/
theorem tied_unique_old_grid_in_short_block {p h L C : ℕ}
    (h0 : 0 < h) (period : L*h = p) (c : ℕ → ℕ)
    (read : ∀ j < L, c j+j*h = C) :
    ∀ i < L, ∀ j < L, p ∣ c i → p ∣ c j → i = j := by
  intro i iL j jL di dj
  wlog order : i ≤ j generalizing i j
  · exact (this j jL i iL dj di (by omega)).symm
  by_contra ne
  have ij : i < j := by omega
  have e1 := read i iL
  have e2 := read j jL
  have diff : c i-c j = (j-i)*h := by
    rw [Nat.sub_mul]
    have mul := Nat.mul_le_mul_right h order
    omega
  have pos : 0 < (j-i)*h := Nat.mul_pos (by omega) h0
  have lt : (j-i)*h < p := by
    have mul := Nat.mul_lt_mul_of_pos_right (show j-i < L by omega) h0
    omega
  have div := Nat.dvd_sub di dj
  rw [diff] at div
  have bound := Nat.le_of_dvd pos div
  omega

/-- A fitted h-spaced p-block with grid base contains exactly one literal
p-grid third exponent.  This is a physical index, not a completed cycle. -/
theorem tied_exists_unique_old_grid_in_short_block {p h L C : ℕ}
    (p0 : 0 < p) (h0 : 0 < h) (hp : h ∣ p) (hC : h ∣ C)
    (period : L*h = p) (c : ℕ → ℕ) (read : ∀ j < L, c j+j*h = C) :
    ∃ j0, j0 < L ∧ p ∣ c j0 ∧ ∀ j < L, p ∣ c j → j = j0 := by
  let rem := C%p
  have rem_lt : rem < p := Nat.mod_lt _ p0
  have decomp : rem+p*(C/p) = C := Nat.mod_add_div C p
  have hrem : h ∣ rem := by
    have d := Nat.dvd_sub hC (dvd_mul_of_dvd_left hp (C/p))
    have e : C-p*(C/p) = rem := by omega
    exact e ▸ d
  let j0 := rem/h
  have jval : j0*h = rem := by dsimp [j0]; rw [Nat.mul_comm, Nat.mul_div_cancel' hrem]
  have j0L : j0 < L := by nlinarith [jval, period, rem_lt]
  have value := read j0 j0L
  have grid0 : p ∣ c j0 := by
    refine ⟨C/p, ?_⟩
    omega
  exact ⟨j0, j0L, grid0, fun j jL grid =>
    tied_unique_old_grid_in_short_block h0 period c read j jL j0 j0L grid grid0⟩

/-- All old-X third-leg histories in a short p-block vanish except possibly
the single actual p-grid exponent identified above. -/
theorem Guard.tied_old_history_sparse_on_short_block
    {X Y : ℕ → ℕ → HField} {m p h L C : ℕ}
    (G : Guard X Y m m 1 p) (h0 : 0 < h) (period : L*h = p)
    (c : ℕ → ℕ) (read : ∀ j < L, c j+j*h = C)
    {j0 : ℕ} (j0L : j0 < L) (grid0 : p ∣ c j0) :
    ∀ j < L, j ≠ j0 → X (c j) (m-c j) = 0 := by
  intro j jL ne
  rcases le_or_gt (c j) m with fit | beyond
  · by_contra nz
    have div := G.supp (c j) fit nz
    exact ne (tied_unique_old_grid_in_short_block h0 period c read j jL j0 j0L div grid0)
  · rw [Nat.sub_eq_zero_of_le beyond.le, G.skX, G.rowX, neg_zero]

/-- The paired before-last companion histories over one short block are
exactly the actual old-X/higher-Y endpoint differences. -/
theorem Guard.tied_companion_before_last_sum_exact
    {X Y : ℕ → ℕ → HField} {m p h M R s a a' L : ℕ}
    (G : Guard X Y m m 1 p) (pulse : TiedFirstXPulse X m M R)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (sh : s ≤ h)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (aM : a ≤ M) (a'M : a' ≤ M)
    (b b' c : ℕ → ℕ)
    (fits : ∀ j < L, b j ≤ M ∧ b' j ≤ M ∧ c j ≤ M)
    (za : X a (m-a) = 0) (za' : X a' (m-a') = 0)
    (oldb : ∀ j < L, X (b j) (m-b j) = 0 ∧ X (b' j) (m-b' j) = 0) :
    (∑ j ∈ range L, (TiedCompanionBeforeLast X Y m R s a' (b' j) (c j) -
      TiedCompanionBeforeLast X Y m R s a (b j) (c j))) =
    ∑ j ∈ range L, -(X (c j) (m-c j) *
      ((Guard.layer Y m (R+s) a'-Guard.layer Y m (R+s) a) +
       (Guard.layer Y m (R+s) (b' j)-Guard.layer Y m (R+s) (b j)))) := by
  refine sum_congr rfl fun j hj => ?_
  have jL := mem_range.mp hj
  obtain ⟨bM, b'M, cM⟩ := fits j jL
  obtain ⟨zb, zb'⟩ := oldb j jL
  rw [G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox a'M b'M cM,
    G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox aM bM cM,
    G.tied_companion_old_endpoint_delta za za' zb zb']

/-- All before-last histories in a real h-spaced p-block either vanish,
or reduce to the single actual old-p-grid leg and its exact higher-Y
comparison.  No higher-Y p-step is presumed. -/
theorem Guard.tied_companion_before_last_sum_sparse
    {X Y : ℕ → ℕ → HField} {m p h M R s a a' L C : ℕ}
    (G : Guard X Y m m 1 p) (pulse : TiedFirstXPulse X m M R)
    (F : TiedFirstYFailure Y m M h s) (hp : h ∣ p) (h0 : 0 < h) (sh : s ≤ h)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (aM : a ≤ M) (a'M : a' ≤ M)
    (b b' c : ℕ → ℕ) (period : L*h = p) (read : ∀ j < L, c j+j*h = C)
    (fits : ∀ j < L, b j ≤ M ∧ b' j ≤ M ∧ c j ≤ M)
    (za : X a (m-a) = 0) (za' : X a' (m-a') = 0)
    (oldb : ∀ j < L, X (b j) (m-b j) = 0 ∧ X (b' j) (m-b' j) = 0) :
    let H := ∑ j ∈ range L, (TiedCompanionBeforeLast X Y m R s a' (b' j) (c j) -
      TiedCompanionBeforeLast X Y m R s a (b j) (c j))
    H = 0 ∨ ∃ j0 < L, p ∣ c j0 ∧
      H = -(X (c j0) (m-c j0) *
        ((Guard.layer Y m (R+s) a'-Guard.layer Y m (R+s) a) +
         (Guard.layer Y m (R+s) (b' j0)-Guard.layer Y m (R+s) (b j0)))) := by
  classical
  have eq := G.tied_companion_before_last_sum_exact pulse F hp sh Rbox sbox aM a'M
    b b' c fits za za' oldb
  by_cases exists_grid : ∃ j0 < L, p ∣ c j0
  · obtain ⟨j0, j0L, grid0⟩ := exists_grid
    right
    refine ⟨j0, j0L, grid0, ?_⟩
    rw [eq, sum_eq_single_of_mem j0 (mem_range.mpr j0L)]
    intro j hj ne
    have zero := G.tied_old_history_sparse_on_short_block h0 period c read j0L grid0
      j (mem_range.mp hj) ne
    rw [zero, zero_mul, neg_zero]
  · left
    rw [eq]
    refine sum_eq_zero fun j hj => ?_
    have jL := mem_range.mp hj
    have zero : X (c j) (m-c j) = 0 := by
      rcases le_or_gt (c j) m with fit | beyond
      · by_contra ne
        exact exists_grid ⟨j, jL, G.supp (c j) fit ne⟩
      · rw [Nat.sub_eq_zero_of_le beyond.le, G.skX, G.rowX, neg_zero]
    rw [zero, zero_mul, neg_zero]

/-- Under the real probe room, an old-active third exponent in the
companion p-block must be the single physical site `m-p`. -/
theorem tied_companion_old_grid_coordinates {m p U t b c : ℕ}
    (pm : p ∣ m) (m3 : 3*p ≤ m) (room : U+t < p)
    (blow : p ≤ b) (bhigh : b < 2*p) (sum : b+c = m+U+t) (oldc : p ∣ c) :
    c = m-p ∧ b = p+U+t := by
  have cm : c < m := by omega
  have x0 : 0 < m-c := by omega
  have x2 : m-c < 2*p := by omega
  have div : p ∣ m-c := Nat.dvd_sub pm oldc
  obtain ⟨k, hk⟩ := div
  have k0 : 0 < k := by
    by_contra no
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have k1 : k = 1 := by nlinarith [hk]
  have xeq : m-c = p := by simpa [k1] using hk
  constructor <;> omega

/-- At that one old-grid position the remaining higher-Y comparison is
exactly the genuine second p-difference at the reflected physical sites. -/
theorem Guard.tied_companion_old_grid_Y_second_difference
    {X Y : ℕ → ℕ → HField} {m p U t b : ℕ} (G : Guard X Y m m 1 p)
    (p0 : 0 < p) (t0 : 0 < t) (m3 : 3*p ≤ m) (room : U+t < p)
    (bval : b = p+U+t) :
    (Guard.layer Y m U (m-t-p)-Guard.layer Y m U (m-t)) +
      (Guard.layer Y m U (b+p)-Guard.layer Y m U b) =
      Guard.layer Y m U (U+t) + Guard.layer Y m U (U+t+2*p) -
        2 * Guard.layer Y m U (U+t+p) := by
  have s1 := G.layer_skew (s := U) (c := m-t) (by omega)
  have s2 := G.layer_skew (s := U) (c := m-t-p) (by omega)
  have e1 : m+U-(m-t) = U+t := by omega
  have e2 : m+U-(m-t-p) = U+t+p := by omega
  rw [e1] at s1
  rw [e2] at s2
  rw [s1, s2, bval]
  have e3 : p+U+t = U+t+p := by omega
  have e4 : p+U+t+p = U+t+2*p := by omega
  rw [e4, e3]
  ring

/-- On the natural companion class, all before-last histories reduce to
the one real old p-grid leg `m-p`.  The remaining comparison is the
explicit second p-difference of `Y^(R+s)` at its three fitted probes. -/
theorem Carrier.tied_companion_before_last_second_difference
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (sh : s ≤ h)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    (∑ j ∈ range (p/h),
      (TiedCompanionBeforeLast S.X S.Y S.m R s (S.m-t-p)
          (p+r+j*h+p) (S.m+R+s+t-(p+r+j*h)) -
       TiedCompanionBeforeLast S.X S.Y S.m R s (S.m-t)
          (p+r+j*h) (S.m+R+s+t-(p+r+j*h)))) =
    -(S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p))) := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hle : h ≤ p := Nat.le_of_dvd p0 D.h_p
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have tp : t < p := by omega
  have sbox := F.total_fit
  have Rbox : S.m+R ≤ S.m+S.c := by have := D.pulse_fit; omega
  let L := p/h
  let a := S.m-t
  let a' := S.m-t-p
  let b : ℕ → ℕ := fun j => p+r+j*h
  let b' : ℕ → ℕ := fun j => p+r+j*h+p
  let c : ℕ → ℕ := fun j => S.m+R+s+t-(p+r+j*h)
  have period : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have fit (j : ℕ) (jL : j < L) :
      b j < 2*p ∧ b' j < 3*p ∧ 0 < c j ∧ c j < S.m := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have high : p+r+j*h < 2*p := by nlinarith [mul, e, period]
    dsimp [b, b', c]
    omega
  have read : ∀ j < L, c j+j*h = c 0 := by
    intro j jL
    have bounds := fit j jL
    dsimp [c] at *
    omega
  have base_grid : h ∣ c 0 := by
    have e : c 0 = S.m+(R+s)-(p+r)+t := by
      dsimp [c]
      have := D.guard.three
      omega
    rw [e]
    exact dvd_add companion D.h_t
  obtain ⟨j0, j0L, grid0, unique⟩ :=
    tied_exists_unique_old_grid_in_short_block p0 h0 D.h_p base_grid period c read
  have off_r : ¬h ∣ r := by intro div; have := Nat.le_of_dvd r0 div; omega
  have offb (j : ℕ) : ¬h ∣ b j := by
    intro div
    have sub := Nat.dvd_sub div (dvd_add D.h_p (dvd_mul_left h j))
    apply off_r
    have e : b j-(p+j*h)=r := by dsimp [b]; omega
    exact e ▸ sub
  have offb' (j : ℕ) : ¬h ∣ b' j := by
    intro div
    have sub := Nat.dvd_sub div D.h_p
    apply offb j
    have e : b' j-p = b j := by dsimp [b, b']; omega
    exact e ▸ sub
  have oldb (j : ℕ) : S.X (b j) (S.m-b j) = 0 ∧ S.X (b' j) (S.m-b' j) = 0 :=
    ⟨D.guard.tied_old_off_grid D.h_p (offb j), D.guard.tied_old_off_grid D.h_p (offb' j)⟩
  have za : S.X a (S.m-a) = 0 := by
    dsimp only [a]
    simpa using D.guard.tied_probe_old_zero D.tpos tp (i := 0) (by omega)
  have za' : S.X a' (S.m-a') = 0 := by
    dsimp only [a']
    simpa using D.guard.tied_probe_old_zero D.tpos tp (i := 1) (by have := D.guard.three; omega)
  have fits : ∀ j < L, b j ≤ S.m+S.c ∧ b' j ≤ S.m+S.c ∧ c j ≤ S.m+S.c := by
    intro j jL
    have bounds := fit j jL
    omega
  have sum_exact := D.guard.tied_companion_before_last_sum_exact D.pulse F D.h_p sh
    Rbox sbox (show a ≤ S.m+S.c by dsimp [a]; omega)
    (show a' ≤ S.m+S.c by dsimp [a']; omega) b b' c fits za za'
    (fun j jL => oldb j)
  have sparse := D.guard.tied_old_history_sparse_on_short_block h0 period c read j0L grid0
  have one : (∑ j ∈ range L, -(S.X (c j) (S.m-c j) *
      ((Guard.layer S.Y S.m (R+s) a'-Guard.layer S.Y S.m (R+s) a) +
       (Guard.layer S.Y S.m (R+s) (b' j)-Guard.layer S.Y S.m (R+s) (b j))))) =
      -(S.X (c j0) (S.m-c j0) *
      ((Guard.layer S.Y S.m (R+s) a'-Guard.layer S.Y S.m (R+s) a) +
       (Guard.layer S.Y S.m (R+s) (b' j0)-Guard.layer S.Y S.m (R+s) (b j0)))) := by
    rw [sum_eq_single_of_mem j0 (mem_range.mpr j0L)]
    intro j hj ne
    rw [sparse j (mem_range.mp hj) ne, zero_mul, neg_zero]
  have bounds := fit j0 j0L
  have bsum : b j0+c j0 = S.m+(R+s)+t := by dsimp [b, c] at *; omega
  have coords := tied_companion_old_grid_coordinates D.guard.p_dvd D.guard.three
    (U := R+s) room (b := b j0) (c := c j0) (by dsimp [b]; omega) bounds.1 bsum grid0
  have bval : b j0 = p+(R+s)+t := by omega
  have second := D.guard.tied_companion_old_grid_Y_second_difference p0 D.tpos D.guard.three room bval
  have oldx : S.X (c j0) (S.m-c j0) = S.X (S.m-p) p := by
    rw [coords.1, Nat.sub_sub_self (by have := D.guard.three; omega)]
  change (∑ j ∈ range L, (TiedCompanionBeforeLast S.X S.Y S.m R s a' (b' j) (c j) -
    TiedCompanionBeforeLast S.X S.Y S.m R s a (b j) (c j))) = _
  rw [sum_exact, one, oldx]
  change -(S.X (S.m-p) p *
    ((Guard.layer S.Y S.m (R+s) (S.m-t-p)-Guard.layer S.Y S.m (R+s) (S.m-t)) +
     (Guard.layer S.Y S.m (R+s) (b j0+p)-Guard.layer S.Y S.m (R+s) (b j0)))) = _
  rw [second]

/-- The three higher-Y values in the remaining second difference are
genuine proper box coefficients, not completed or out-of-box reads. -/
theorem Carrier.tied_companion_second_difference_fits
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (room : R+s+t < p) :
    0 < R+s+t ∧ R+s+t+2*p < S.m+(R+s) ∧
      R+s+t+2*p ≤ S.m+S.c ∧
      S.m+(R+s)-(R+s+t) ≤ S.m+S.c ∧
      S.m+(R+s)-(R+s+t+p) ≤ S.m+S.c ∧
      S.m+(R+s)-(R+s+t+2*p) ≤ S.m+S.c := by
  have m3 := D.guard.three
  have t0 := D.tpos
  omega

/-- The summed companion two-probe equation after all proven paired
cancellations.  The only histories retained are the actual old-X
coefficient times the explicit higher-Y second difference and the
weighted high-X p-differences on the physical private class. -/
theorem Carrier.tied_companion_aggregated_probe
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (sh : s ≤ h)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    (∑ j ∈ range (p/h),
      (TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t-p) (p+r+j*h+p)
          (S.m+R+s+t-(p+r+j*h)) R -
       TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t) (p+r+j*h)
          (S.m+R+s+t-(p+r+j*h)) R)) +
    (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) -
    S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p)) = 0 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  let L := p/h
  let b : ℕ → ℕ := fun j => p+r+j*h
  let c : ℕ → ℕ := fun j => S.m+R+s+t-(p+r+j*h)
  let a := S.m-t
  let a' := S.m-t-p
  have period : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have fit (j : ℕ) (jL : j < L) :
      b j+p ≤ S.m+S.c ∧ c j ≤ S.m+S.c ∧ a+b j+c j = S.m+S.m+(R+s) := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have high : p+r+j*h < 2*p := by nlinarith [mul, e, period]
    dsimp [a, b, c]
    omega
  have off (j : ℕ) : ¬h ∣ b j := by
    intro div
    have sub := Nat.dvd_sub div (dvd_add D.h_p (dvd_mul_left h j))
    have e : b j-(p+j*h) = r := by dsimp [b]; omega
    have hr : h ∣ r := e ▸ sub
    have bound := Nat.le_of_dvd r0 hr
    omega
  have each : ∀ j ∈ range L,
      (TiedMixedTerm S.X S.Y S.m (R+s) a' (b j+p) (c j) R -
        TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R) +
      (TiedCompanionBeforeLast S.X S.Y S.m R s a' (b j+p) (c j) -
        TiedCompanionBeforeLast S.X S.Y S.m R s a (b j) (c j)) +
      ((S.X (b j) (S.m+(R+s)-(b j)) - S.X (b j+p) (S.m+(R+s)-(b j+p))) *
        (Guard.layer S.Y S.m 0 (c j) + Guard.layer S.Y S.m 0 a) +
       (S.X a (S.m+(R+s)-a) - S.X a' (S.m+(R+s)-a')) *
        Guard.layer S.Y S.m 0 (c j)) = 0 := by
    intro j hj
    obtain ⟨bM, cM, total⟩ := fit j (mem_range.mp hj)
    exact D.guard.tied_companion_explicit_probe D.profile S.polarized F.positive D.tpos D.h_p
      D.support D.anchor (by omega) bM cM total (off j)
  have total := sum_eq_zero each
  simp only [sum_add_distrib] at total
  have before := Carrier.tied_companion_before_last_second_difference S D F sh r0 rh room companion
  have before' :
      (∑ j ∈ range L,
        (TiedCompanionBeforeLast S.X S.Y S.m R s a' (b j+p) (c j) -
         TiedCompanionBeforeLast S.X S.Y S.m R s a (b j) (c j))) =
      -(S.X (S.m-p) p *
        (Guard.layer S.Y S.m (R+s) (R+s+t) +
         Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
         2*Guard.layer S.Y S.m (R+s) (R+s+t+p))) := by
    simpa only [L, a, a', b, c] using before
  have endpoint :
      (∑ j ∈ range L,
        (S.X a (S.m+(R+s)-a) - S.X a' (S.m+(R+s)-a')) *
          Guard.layer S.Y S.m 0 (c j)) = 0 := by
    rw [← mul_sum]
    have zero := Carrier.tied_companion_probe_leading_mean_zero S D r0 rh room companion
    change (∑ j ∈ range L, Guard.layer S.Y S.m 0 (c j)) = 0 at zero
    rw [zero, mul_zero]
  rw [before', endpoint, add_zero] at total
  change (∑ j ∈ range L,
      (TiedMixedTerm S.X S.Y S.m (R+s) a' (b j+p) (c j) R -
       TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R)) +
    (∑ j ∈ range L,
      (S.X (b j) (S.m+(R+s)-(b j)) - S.X (b j+p) (S.m+(R+s)-(b j+p))) *
       (Guard.layer S.Y S.m 0 (c j) + Guard.layer S.Y S.m 0 a)) -
    S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p)) = 0
  linear_combination total

/-- The pulse/current contribution to the companion probe pair has an
actual closed h-class sum.  The current grid-probe difference is retained;
the private Y p-step and the genuine first-X-pulse profile are the only
periods used. -/
theorem Carrier.tied_companion_current_delta_sum
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    (∑ j ∈ range (p/h),
      (TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t-p)
          (p+r+j*h+p) (S.m+R+s+t-(p+r+j*h)) R -
       TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t)
          (p+r+j*h) (S.m+R+s+t-(p+r+j*h)) R)) =
    -(((p/h : ℕ) : HField) *
      (f (-((S.m-t : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
      (Guard.layer S.Y S.m s (S.m-t-p)-Guard.layer S.Y S.m s (S.m-t))) := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have R0 := D.pulse.positive
  let L := p/h
  let a := S.m-t
  let a' := S.m-t-p
  let b : ℕ → ℕ := fun j => p+r+j*h
  let c : ℕ → ℕ := fun j => S.m+R+s+t-(p+r+j*h)
  let A : ℕ → HField := fun z => S.X z (S.m+R-z)
  have period : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have a0 : 0 < a := by dsimp [a]; omega
  have a'0 : 0 < a' := by dsimp [a']; omega
  have aT : a < S.m+R := by dsimp [a]; omega
  have a'T : a' < S.m+R := by dsimp [a']; omega
  have ha : h ∣ a := Nat.dvd_sub (D.h_p.trans D.guard.p_dvd) D.h_t
  have vals (z : ℕ) (z0 : 0 < z) (zT : z < S.m+R) :
      A z = f (-((z : ℕ) : ℤ)) := by
    dsimp only [A]
    exact slice z (S.m+R-z) z0 zT (by omega)
  have aeq : A a' = A a := by
    rw [vals a' a'0 a'T, vals a a0 aT]
    apply tied_periodic_eq_of_dvd per
    have e : -((a' : ℕ) : ℤ) - (-((a : ℕ) : ℤ)) = (p : ℤ) := by dsimp [a, a']; omega
    rw [e]
    exact_mod_cast D.h_p
  have cbase : h ∣ c 0 := by
    have e : c 0 = S.m+(R+s)-(p+r)+t := by
      have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hle := Nat.le_of_dvd p0 D.h_p
      dsimp [c]
      omega
    rw [e]
    exact dvd_add companion D.h_t
  have bounds (j : ℕ) (jL : j < L) :
      p ≤ b j ∧ b j < 2*p ∧ 0 < c j ∧ c j < S.m := by
    have mul := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have high : p+r+j*h < 2*p := by nlinarith [mul, e, period]
    dsimp [b, c]
    omega
  have cgrid (j : ℕ) (jL : j < L) : h ∣ c j := by
    have bounds' := bounds j jL
    have e : c j+j*h = c 0 := by dsimp [b, c] at *; omega
    have diff := Nat.dvd_sub cbase (dvd_mul_left h j)
    have e' : c 0-j*h = c j := by omega
    exact e' ▸ diff
  have off_r : ¬h ∣ r := by intro div; have := Nat.le_of_dvd r0 div; omega
  have offb (j : ℕ) : ¬h ∣ b j := by
    intro div
    have d := dvd_add D.h_p (dvd_mul_left h j)
    have diff := Nat.dvd_sub div d
    apply off_r
    have e : b j-(p+j*h) = r := by dsimp [b]; omega
    exact e ▸ diff
  have each (j : ℕ) (jL : j < L) :
      TiedMixedTerm S.X S.Y S.m (R+s) a' (b j+p) (c j) R -
        TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R =
      -((f (-((a : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
        (Guard.layer S.Y S.m s a'-Guard.layer S.Y S.m s a)) := by
    have bd := bounds j jL
    have b0 : 0 < b j := by omega
    have bpulse : b j+p < S.m+R := by omega
    have bfit : b j < S.m+R := by omega
    have c0 : 0 < c j := bd.2.2.1
    have cpulse : c j < S.m+R := by omega
    have yfit : b j+p ≤ S.m+s := by omega
    have B : A (b j) = f (-((p+r : ℕ) : ℤ)) := by
      rw [vals (b j) b0 bfit]
      apply tied_periodic_eq_of_dvd per
      have e : -((b j : ℕ) : ℤ) - (-((p+r : ℕ) : ℤ)) = -((j*h : ℕ) : ℤ) := by
        dsimp [b]
        ring
      rw [e]
      exact dvd_neg.mpr (by exact_mod_cast dvd_mul_left h j)
    have B' : A (b j+p) = A (b j) := by
      rw [vals (b j+p) (by omega) bpulse, vals (b j) b0 bfit]
      apply tied_periodic_eq_of_dvd per
      have e : -(((b j+p : ℕ) : ℤ)) - (-((b j : ℕ) : ℤ)) = -((p : ℕ) : ℤ) := by omega
      rw [e]
      exact dvd_neg.mpr (by exact_mod_cast D.h_p)
    have C : A (c j) = A a := by
      rw [vals (c j) c0 cpulse, vals a a0 aT]
      apply tied_periodic_eq_of_dvd per
      have d : (h : ℤ) ∣ ((a : ℕ) : ℤ) - ((c j : ℕ) : ℤ) :=
        dvd_sub (by exact_mod_cast ha) (by exact_mod_cast cgrid j jL)
      simpa only [neg_sub_neg] using d
    have ystep0 := Carrier.tied_divisible_failure_proper_from_higher_size S D F hs ct yfit (offb j)
    have ystep : Guard.layer S.Y S.m s (b j+p) = Guard.layer S.Y S.m s (b j) := by
      unfold Guard.layer
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ystep0.2.2.2.2.symm
    rw [tied_mixed_term_current, tied_mixed_term_current]
    have sk (z : ℕ) : S.X (S.m+R-z) z = -A z := by
      dsimp only [A]
      exact S.X_skew _ _
    rw [sk (b j+p), sk a', sk (c j), sk (b j), sk a]
    change
      (-A (b j+p)-A a') * Guard.layer S.Y S.m s (c j) +
        (-A (c j)-A (b j+p)) * Guard.layer S.Y S.m s a' +
        (-A a'-A (c j)) * Guard.layer S.Y S.m s (b j+p) -
      ((-A (b j)-A a) * Guard.layer S.Y S.m s (c j) +
        (-A (c j)-A (b j)) * Guard.layer S.Y S.m s a +
        (-A a-A (c j)) * Guard.layer S.Y S.m s (b j)) = _
    rw [aeq, B', C, B, vals a a0 aT, ystep]
    ring
  change (∑ j ∈ range L,
    (TiedMixedTerm S.X S.Y S.m (R+s) a' (b j+p) (c j) R -
      TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R)) = _
  have const : (∑ j ∈ range L,
      -((f (-((a : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
        (Guard.layer S.Y S.m s a'-Guard.layer S.Y S.m s a))) =
      -((L : HField) * (f (-((a : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
        (Guard.layer S.Y S.m s a'-Guard.layer S.Y S.m s a)) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [← const]
  exact sum_congr rfl fun j hj => each j (mem_range.mp hj)

/-- Exact companion-class scalar relation after the real pulse/current
mean, the skew-paired leading mean and all short-history reductions.  The
two remaining terms are true fitted high-X differences and the true
higher-Y second difference; no p-step at age `R+s` is assumed. -/
theorem Carrier.tied_companion_scalar_obstruction
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
    ((p/h : ℕ) : HField) *
      (f (-((S.m-t : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
      (Guard.layer S.Y S.m s (S.m-t-p)-Guard.layer S.Y S.m s (S.m-t)) +
    S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p)) := by
  have eq := Carrier.tied_companion_aggregated_probe S D F sh r0 rh room companion
  have current := Carrier.tied_companion_current_delta_sum S D F hs ct per slice r0 rh room companion
  rw [current] at eq
  linear_combination eq

/-- If the original current-Y probes agree, the companion comparison
reduces exactly to a weighted high-X difference versus the physical
higher-Y second difference. -/
theorem Carrier.tied_companion_scalar_of_equal_probes
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r))
    (probe : Guard.layer S.Y S.m s (S.m-t-p) = Guard.layer S.Y S.m s (S.m-t)) :
    (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
    S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t) +
       Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
       2*Guard.layer S.Y S.m (R+s) (R+s+t+p)) := by
  have eq := Carrier.tied_companion_scalar_obstruction S D F hs sh ct per slice
    r0 rh room companion
  rw [probe, sub_self, mul_zero, zero_add] at eq
  exact eq

/-- The actual first old support minimum excludes the literal `p`-site
when that minimum is strictly larger than `p`. -/
theorem Carrier.tied_old_p_zero_of_support_minimum {d p : ℕ}
    (S : Carrier HField d) (pm : p ≤ S.m) (pQ : p < S.Q) :
    S.X (S.m-p) p = 0 := by
  by_contra ne
  have range := S.a_supp (S.m-p) p (by omega) ne
  omega

/-- If the actual old support begins strictly beyond `p`, the sole
higher-Y second-difference history is absent.  The current grid-probe
difference and weighted high-X term are still retained. -/
theorem Carrier.tied_companion_scalar_of_later_old_support
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (pQ : p < S.Q) :
    (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
    ((p/h : ℕ) : HField) *
      (f (-((S.m-t : ℕ) : ℤ)) + f (-((p+r : ℕ) : ℤ))) *
      (Guard.layer S.Y S.m s (S.m-t-p)-Guard.layer S.Y S.m s (S.m-t)) := by
  have old0 := Carrier.tied_old_p_zero_of_support_minimum S (by have := D.guard.three; omega) pQ
  have eq := Carrier.tied_companion_scalar_obstruction S D F hs sh ct per slice
    r0 rh room companion
  rw [old0, zero_mul, add_zero] at eq
  exact eq

/-- In that same-support-minimum branch, equality of the actual current
probes pays the companion's weighted high-X sum as well. -/
theorem Carrier.tied_companion_weighted_high_X_zero
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (pQ : p < S.Q)
    (probe : Guard.layer S.Y S.m s (S.m-t-p) = Guard.layer S.Y S.m s (S.m-t)) :
    ∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t)) = 0 := by
  have eq := Carrier.tied_companion_scalar_of_later_old_support S D F hs sh ct per slice
    r0 rh room companion pQ
  rw [probe, sub_self, mul_zero] at eq
  exact eq

end SkewExistenceAyb.Induction
