/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedEarlierPulseMean

/-! Regular private conversion of the physical inactive mean. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- A normalized finite mean of actual physical entries, not a completed
cycle. -/
noncomputable def TiedPhysicalClassMean (Y : ℕ → ℕ → HField)
    (m s L : ℕ) (site : ℕ → ℕ) : HField :=
  (L : HField)⁻¹ * ∑ j ∈ range L, Guard.layer Y m s (site j)

/-- Descend an integer-periodic pulse to the genuine finite residue type. -/
noncomputable def TiedPulseCycle (f : ℤ → HField) (h : ℕ) [NeZero h] : ZMod h → HField :=
  fun z => f z.val

/-- The cyclic pulse read agrees with the original integer pulse at every
integer; this does not complete any physical X or Y axis. -/
theorem tied_pulse_cycle_int {f : ℤ → HField} {h : ℕ} [NeZero h]
    (per : Function.Periodic f h) (z : ℤ) :
    TiedPulseCycle f h (z : ZMod h) = f z := by
  unfold TiedPulseCycle
  apply (tied_periodic_eq_of_dvd per ?_).symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact sub_self _

/-- The actual h-grid in one p-cycle is enumerated once by
`0,h,...,(p/h-1)h`. -/
theorem tied_grid_enum {p h : ℕ} [NeZero p] [NeZero h] (hp : h ∣ p) :
    (range (p/h)).image (fun j : ℕ => ((j*h : ℕ) : ZMod p)) =
      SkewExistenceAyb.ChangeWords.grid hp := by
  classical
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have ph : h*(p/h) = p := Nat.mul_div_cancel' hp
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    rw [SkewExistenceAyb.ChangeWords.mem_grid]
    rw [map_natCast]
    simp
  · intro hz
    have hz0 := (SkewExistenceAyb.ChangeWords.mem_grid (h := hp)).mp hz
    have valzero : ((z.val : ℕ) : ZMod h) = 0 := by
      have q : (ZMod.castHom hp (ZMod h)) ((z.val : ℕ) : ZMod p) = 0 := by
        rwa [ZMod.natCast_zmod_val]
      simpa only [map_natCast] using q
    have dvd : h ∣ z.val := (ZMod.natCast_eq_zero_iff _ _).1 valzero
    obtain ⟨j, hj⟩ := dvd
    have jL : j < p/h := by
      have val_lt := z.val_lt
      nlinarith [hj, ph]
    refine mem_image.mpr ⟨j, mem_range.mpr jL, ?_⟩
    rw [← ZMod.natCast_zmod_val z, hj, Nat.mul_comm]

/-- The natural enumeration of a physical h-grid has no duplicate p-residue. -/
theorem tied_grid_enum_injective {p h : ℕ} [NeZero p] [NeZero h] (hp : h ∣ p) :
    Set.InjOn (fun j : ℕ => ((j*h : ℕ) : ZMod p)) (↑(range (p/h)) : Set ℕ) := by
  intro i hi j hj eq
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have ph : h*(p/h) = p := Nat.mul_div_cancel' hp
  have iL : i < p/h := mem_range.mp hi
  have jL : j < p/h := mem_range.mp hj
  have ilt : i*h < p := by nlinarith
  have jlt : j*h < p := by nlinarith
  have vals := congrArg ZMod.val eq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ilt, Nat.mod_eq_of_lt jlt] at vals
  nlinarith

/-- Abstract cyclic `classMean` is the normalized finite sum over the
explicit natural h-grid enumeration. -/
theorem tied_classMean_enumerated {p h : ℕ} [NeZero p] [NeZero h] (hp : h ∣ p)
    (V : ZMod p → HField) (j : ZMod p) :
    SkewExistenceAyb.ChangeWords.classMean hp V j =
      ((p/h : ℕ) : HField)⁻¹ * ∑ i ∈ range (p/h), V (j+((i*h : ℕ) : ZMod p)) := by
  classical
  have inj := tied_grid_enum_injective hp
  have card : #(SkewExistenceAyb.ChangeWords.grid hp) = p/h := by
    rw [← tied_grid_enum hp, card_image_iff.mpr inj, card_range]
  unfold SkewExistenceAyb.ChangeWords.classMean
  rw [card, ← tied_grid_enum hp, sum_image]
  exact inj

/-- The current cyclic read is taken from the actual proper second p-block;
no simultaneous class is used by the comparison theorem below. -/
noncomputable def TiedCurrentCycle (Y : ℕ → ℕ → HField) (m s p : ℕ) [NeZero p] : ZMod p → HField :=
  fun z => Guard.layer Y m s (p+z.val)

/-- Every fitted private Y site below `m` agrees with the genuine read in
the second p-block, using the checked physical private p-block theorem. -/
theorem Carrier.tied_current_cycle_read
    {d p q h t d' R s u : ℕ} [NeZero p] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (um : u < S.m) (offu : ¬h ∣ u) :
    Guard.layer S.Y S.m s u = TiedCurrentCycle S.Y S.m s p (u : ZMod p) := by
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let r := u%p
  let k := u/p
  have rp : r < p := Nat.mod_lt _ p0
  have decomp : r+p*k = u := Nat.mod_add_div u p
  have offr : ¬h ∣ r := by
    intro hr
    apply offu
    rw [← decomp]
    exact dvd_add hr (dvd_mul_of_dvd_left D.h_p k)
  have pN : p*(S.m/p) = S.m := Nat.mul_div_cancel' D.guard.p_dvd
  have n3 : 3 ≤ S.m/p := (Nat.le_div_iff_mul_le p0).2 D.guard.three
  have kn : k < S.m/p := by nlinarith
  have a := Carrier.tied_divisible_failure_private_p_block S D F hs rp offr k kn
  have b := Carrier.tied_divisible_failure_private_p_block S D F hs rp offr 1 (by omega)
  have idx : r+k*p = u := by nlinarith [decomp]
  rw [idx] at a
  unfold TiedCurrentCycle
  rw [ZMod.val_natCast]
  change Guard.layer S.Y S.m s u = Guard.layer S.Y S.m s (p+r)
  simpa only [one_mul, Nat.add_comm] using a.trans b.symm

/-- The cyclic class mean equals the actual finite readout when each
physical site is fitted, private, and has the displayed residue. -/
theorem Carrier.tied_physical_mean_is_classMean
    {d p q h t d' R s : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (site : ℕ → ℕ) (base : ZMod p)
    (physical : ∀ j < p/h, site j < S.m ∧ ¬h ∣ site j)
    (phase : ∀ j < p/h, ((site j : ℕ) : ZMod p) = base+((j*h : ℕ) : ZMod p)) :
    TiedPhysicalClassMean S.Y S.m s (p/h) site =
      SkewExistenceAyb.ChangeWords.classMean D.h_p (TiedCurrentCycle S.Y S.m s p) base := by
  rw [tied_classMean_enumerated D.h_p]
  unfold TiedPhysicalClassMean
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have jL := mem_range.mp hj
  have eq := Carrier.tied_current_cycle_read S D F hs (physical j jL).1 (physical j jL).2
  rw [phase j jL] at eq
  exact eq

/-- The same readout with reflected enumeration, as required for the
complementary physical leg. -/
theorem Carrier.tied_physical_mean_is_classMean_reverse
    {d p q h t d' R s : ℕ} [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (site : ℕ → ℕ) (base : ZMod p)
    (physical : ∀ j < p/h, site j < S.m ∧ ¬h ∣ site j)
    (phase : ∀ j < p/h, ((site j : ℕ) : ZMod p) = base-((j*h : ℕ) : ZMod p)) :
    TiedPhysicalClassMean S.Y S.m s (p/h) site =
      SkewExistenceAyb.ChangeWords.classMean D.h_p (TiedCurrentCycle S.Y S.m s p) base := by
  have neg := SkewExistenceAyb.ChangeWords.sum_grid_neg D.h_p (fun z => TiedCurrentCycle S.Y S.m s p (base+z))
  have inj := tied_grid_enum_injective D.h_p
  have card : #(SkewExistenceAyb.ChangeWords.grid D.h_p) = p/h := by
    rw [← tied_grid_enum D.h_p, card_image_iff.mpr inj, card_range]
  unfold SkewExistenceAyb.ChangeWords.classMean
  rw [card, ← neg, ← tied_grid_enum D.h_p, sum_image]
  swap
  · exact inj
  unfold TiedPhysicalClassMean
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have jL := mem_range.mp hj
  have eq := Carrier.tied_current_cycle_read S D F hs (physical j jL).1 (physical j jL).2
  rw [phase j jL] at eq
  simpa only [sub_eq_add_neg] using eq

/-- A literal physical pair of skew-mate multipliers admits replacement of
a terminal value only after the two terms are added.  Neither term is
claimed to possess the replacement value individually. -/
theorem Carrier.tied_actual_axis_sum_correction {d : ℕ}
    (S : Carrier HField d) (i j : ℕ) (u v actual replacement : HField) :
    S.X i j * (u-actual) + S.X j i * (v-actual) =
      S.X i j * (u-replacement) + S.X j i * (v-replacement) := by
  rw [S.X_skew j i]
  ring

/-- In the excluded companion class the actual moving `b` leg remains
private while every fitted complementary `c` leg lies on the grid. -/
theorem tied_companion_class_geometry {m p h R s r K j : ℕ}
    (hp : h ∣ p) (r0 : 0 < r) (rh : r < h)
    (_fit : p+r+j*h ≤ m+(R+s))
    (companion : h ∣ m+(R+s)-(p+r)) :
    ¬h ∣ p+r+(K+j)*h ∧ h ∣ m+(R+s)-(p+r+j*h) := by
  constructor
  · intro div
    have d : h ∣ p+(K+j)*h := dvd_add hp (dvd_mul_left h (K+j))
    have sub := Nat.dvd_sub div d
    have e : p+r+(K+j)*h-(p+(K+j)*h) = r := by omega
    have hr : h ∣ r := e ▸ sub
    have bound := Nat.le_of_dvd r0 hr
    omega
  · have sub := Nat.dvd_sub companion (dvd_mul_left h j)
    have e : m+(R+s)-(p+r)-j*h = m+(R+s)-(p+r+j*h) := by omega
    exact e ▸ sub

/-- Full physical mixed history accompanying one cyclic current term. -/
noncomputable def TiedMixedResidual (X Y : ℕ → ℕ → HField)
    (m R s a b c : ℕ) : HField :=
  (∑ u ∈ range R, TiedMixedTerm X Y m (R+s) a b c u) +
    (∑ v ∈ range s, TiedMixedTerm X Y m (R+s) a b c (R+1+v))

/-- The exact two-probe equation at the companion class.  The history
difference is retained in full; this identity does not claim the desired
exceptional p-step or a pointwise completion. -/
theorem Guard.tied_companion_probe_pair_exact {X Y : ℕ → ℕ → HField}
    {m p M R s t b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (tp : t+p ≤ m) (mM : m ≤ M) (bM : b+p ≤ M) (cM : c ≤ M)
    (sum : (m-t)+b+c = m+m+(R+s)) :
    TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R -
      TiedMixedTerm X Y m (R+s) (m-t) b c R +
      (TiedMixedResidual X Y m R s (m-t-p) (b+p) c -
       TiedMixedResidual X Y m R s (m-t) b c) = 0 := by
  have first := G.tied_mixed_grade_exact pol (R := R) (s := s) (a := m-t) (b := b) (c := c)
    (by omega) (by omega) cM sum
  have second := G.tied_mixed_grade_exact pol (R := R) (s := s) (a := m-t-p) (b := b+p) (c := c)
    (by omega) bM cM (by omega)
  unfold TiedMixedResidual
  linear_combination second-first

/-- At the companion class, the last (leading-Y) endpoint of the two
physical mixed histories has two distinct high-X differences.  This is the
additional real probe that must be paid; neither is set to zero here. -/
theorem Guard.tied_companion_upper_endpoint_delta {X Y : ℕ → ℕ → HField}
    {m p U a a' b b' c : ℕ} (G : Guard X Y m m 1 p)
    (y_a : Guard.layer Y m 0 a' = Guard.layer Y m 0 a)
    (y_b : Guard.layer Y m 0 b = 0) (y_b' : Guard.layer Y m 0 b' = 0) :
    TiedMixedTerm X Y m U a' b' c U - TiedMixedTerm X Y m U a b c U =
      (X b (m+U-b) - X b' (m+U-b')) *
        (Guard.layer Y m 0 c + Guard.layer Y m 0 a) +
      (X a (m+U-a) - X a' (m+U-a')) * Guard.layer Y m 0 c := by
  simp only [TiedMixedTerm, Nat.sub_self, y_a, y_b, y_b', mul_zero, add_zero]
  rw [G.skX (m+U-b') b', G.skX (m+U-b) b]
  ring

/-- Histories strictly before the last, leading-Y endpoint. -/
noncomputable def TiedCompanionBeforeLast (X Y : ℕ → ℕ → HField)
    (m R s a b c : ℕ) : HField :=
  (∑ u ∈ range R, TiedMixedTerm X Y m (R+s) a b c u) +
    (∑ v ∈ range (s-1), TiedMixedTerm X Y m (R+s) a b c (R+1+v))

/-- The last term is separated at its true index; no term at an absent
physical axis is introduced. -/
theorem tied_companion_history_split {X Y : ℕ → ℕ → HField}
    {m R s a b c : ℕ} (s0 : 0 < s) :
    TiedMixedResidual X Y m R s a b c =
      TiedCompanionBeforeLast X Y m R s a b c + TiedMixedTerm X Y m (R+s) a b c (R+s) := by
  unfold TiedMixedResidual TiedCompanionBeforeLast
  have split : (∑ v ∈ range s, TiedMixedTerm X Y m (R+s) a b c (R+1+v)) =
      (∑ v ∈ range (s-1), TiedMixedTerm X Y m (R+s) a b c (R+1+v)) +
        TiedMixedTerm X Y m (R+s) a b c (R+s) := by
    have eq := sum_range_succ (fun v => TiedMixedTerm X Y m (R+s) a b c (R+1+v)) (s-1)
    rw [show s-1+1 = s by omega] at eq
    simpa only [show R+1+(s-1) = R+s by omega] using eq
  rw [split]
  ring

/-- The exact exceptional two-probe test, with its last leading-Y endpoint
expanded into the two genuine high-X differences.  This identifies the
additional physical relation still needed to close the companion class. -/
theorem Guard.tied_companion_explicit_probe {X Y : ℕ → ℕ → HField}
    {m p q h t d M R s b c : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (s0 : 0 < s) (t0 : 0 < t) (hp : h ∣ p)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (mM : m ≤ M) (bM : b+p ≤ M) (cM : c ≤ M)
    (sum : (m-t)+b+c = m+m+(R+s)) (offb : ¬h ∣ b) :
    (TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R -
      TiedMixedTerm X Y m (R+s) (m-t) b c R) +
    (TiedCompanionBeforeLast X Y m R s (m-t-p) (b+p) c -
      TiedCompanionBeforeLast X Y m R s (m-t) b c) +
    ((X b (m+(R+s)-b) - X (b+p) (m+(R+s)-(b+p))) *
       (Guard.layer Y m 0 c + Guard.layer Y m 0 (m-t)) +
     (X (m-t) (m+(R+s)-(m-t)) -
       X (m-t-p) (m+(R+s)-(m-t-p))) * Guard.layer Y m 0 c) = 0 := by
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have fit : t+p ≤ m := by have := G.three; omega
  have y_a : Guard.layer Y m 0 (m-t-p) = Guard.layer Y m 0 (m-t) := by
    simpa using P.tied_probe_leading t0 (i := 1) (by have := G.three; omega)
  have offbp : ¬h ∣ b+p := by
    intro div
    have d := Nat.dvd_sub div hp
    apply offb
    simpa using d
  have y_b : Guard.layer Y m 0 b = 0 := tied_layer_off_grid support offb
  have y_b' : Guard.layer Y m 0 (b+p) = 0 := tied_layer_off_grid support offbp
  have paired := G.tied_companion_probe_pair_exact pol fit mM bM cM sum
  have split1 := tied_companion_history_split (X := X) (Y := Y) (m := m) (R := R)
    (s := s) (a := m-t) (b := b) (c := c) s0
  have split2 := tied_companion_history_split (X := X) (Y := Y) (m := m) (R := R)
    (s := s) (a := m-t-p) (b := b+p) (c := c) s0
  rw [split1, split2] at paired
  have upper := G.tied_companion_upper_endpoint_delta (U := R+s) (c := c) y_a y_b y_b'
  linear_combination paired-upper

/-- The actual finite h-class readout is the regular private instance of
the unknown-mean equation.  The three pulse values are genuine cyclic
reads of the first-X-pulse profile; the two Y means use only fitted
physical coefficients. -/
theorem Carrier.tied_regular_physical_profile_mean
    {d p q h t d' R s a r : ℕ} [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    let L := p/h
    let K := (S.m-a)/h
    let b : ℕ → ℕ := fun j => p+r+(K+j)*h
    let c : ℕ → ℕ := fun j => S.m+(R+s)-(p+r+j*h)
    let P := TiedPulseCycle f h
    Guard.layer S.Y S.m s a * (P (-((b 0 : ℕ) : ℤ) : ZMod h) + P (-((c 0 : ℕ) : ℤ) : ZMod h)) +
      TiedPhysicalClassMean S.Y S.m s L b *
        (P (-((c 0 : ℕ) : ℤ) : ZMod h) + P (-((a : ℕ) : ℤ) : ZMod h)) +
      TiedPhysicalClassMean S.Y S.m s L c *
        (P (-((a : ℕ) : ℤ) : ZMod h) + P (-((b 0 : ℕ) : ℤ) : ZMod h)) = 0 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have p0 : 0 < p := by have := D.guard.room; omega
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have hx : h ∣ S.m-a := Nat.dvd_sub hm ha
  let L := p/h
  let K := (S.m-a)/h
  let b : ℕ → ℕ := fun j => p+r+(K+j)*h
  let c : ℕ → ℕ := fun j => S.m+(R+s)-(p+r+j*h)
  have Keq : K*h = S.m-a := by dsimp [K]; rw [Nat.mul_comm, Nat.mul_div_cancel' hx]
  have Leq : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have xlt : S.m-a < p := by have := D.guard.three; omega
  have Klt : K < L := by nlinarith [xlt, Keq, Leq]
  have aq : a+K*h = S.m := by omega
  have L0 : 0 < L := by
    have ph := Nat.le_of_dvd p0 D.h_p
    exact Nat.div_pos ph h0
  have Lne : (L : HField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have sC : s ≤ S.c := by have := F.total_fit; omega
  have Rc := D.pulse_fit
  have R0 := D.pulse.positive
  have apos : 0 < a := by omega
  have apulse : a < S.m+R := by omega
  have fit (j : ℕ) (jL : j < L) :
      0 < b j ∧ b j < S.m+R ∧ 0 < c j ∧ c j < S.m+R := by
    have jbound := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have kbound := Nat.mul_lt_mul_of_pos_right Klt h0
    have e : (K+j)*h = K*h+j*h := by ring
    have e' : (j+1)*h = j*h+h := by ring
    have base_lt : p+r+j*h < 2*p := by nlinarith [jbound, e', Leq]
    have b_lt : p+r+(K+j)*h < 3*p := by nlinarith [jbound, kbound, e, e', Leq]
    have base_fit : p+r+j*h < S.m+(R+s) := by omega
    have ceq : c j+(p+r+j*h) = S.m+(R+s) := by dsimp [c]; omega
    dsimp only [b]
    have blt : p+r+(K+j)*h < S.m := by omega
    have s_lt : s < p+r+j*h := by omega
    exact ⟨by omega, by omega, by omega, by omega⟩
  have bphase (j : ℕ) : f (-((b j : ℕ) : ℤ)) = f (-((b 0 : ℕ) : ℤ)) := by
    apply tied_periodic_eq_of_dvd per
    have e : -((b j : ℕ) : ℤ) - (-((b 0 : ℕ) : ℤ)) = -((j*h : ℕ) : ℤ) := by
      dsimp [b]
      ring
    rw [e]
    exact dvd_neg.mpr (by exact_mod_cast dvd_mul_left h j)
  have cphase (j : ℕ) (jL : j < L) :
      f (-((c j : ℕ) : ℤ)) = f (-((c 0 : ℕ) : ℤ)) := by
    have jc := fit j jL
    have ec : c j+j*h = c 0 := by
      have jbound := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
      have e : (j+1)*h = j*h+h := by ring
      have base_lt : p+r+j*h < 2*p := by nlinarith [jbound, e, Leq]
      dsimp [c]
      omega
    apply tied_periodic_eq_of_dvd per
    have e : -((c j : ℕ) : ℤ) - (-((c 0 : ℕ) : ℤ)) = ((j*h : ℕ) : ℤ) := by omega
    rw [e]
    exact_mod_cast dvd_mul_left h j
  have term (j : ℕ) (jL : j < L) :
      TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R =
        -((f (-((b 0 : ℕ) : ℤ)) + f (-((a : ℕ) : ℤ))) * Guard.layer S.Y S.m s (c j) +
          (f (-((c 0 : ℕ) : ℤ)) + f (-((b 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s a +
          (f (-((a : ℕ) : ℤ)) + f (-((c 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s (b j)) := by
    obtain ⟨bpos, bpulse, cpos, cpulse⟩ := fit j jL
    rw [tied_mixed_term_current]
    rw [S.X_skew (S.m+R-b j) (b j), S.X_skew (S.m+R-c j) (c j),
      S.X_skew (S.m+R-a) a]
    rw [slice (b j) (S.m+R-b j) bpos bpulse (by omega),
      slice (c j) (S.m+R-c j) cpos cpulse (by omega),
      slice a (S.m+R-a) apos apulse (by omega),
      bphase j, cphase j jL]
    ring
  have raw := Carrier.tied_inactive_regular_class_mean S D F hs sh ct per slice
    (a := a) (K := K) (L := L) aq Leq Klt r0 rh offcomp
  change (∑ j ∈ range L, TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R) = 0 at raw
  have sums : (∑ j ∈ range L,
      ((f (-((b 0 : ℕ) : ℤ)) + f (-((a : ℕ) : ℤ))) * Guard.layer S.Y S.m s (c j) +
       (f (-((c 0 : ℕ) : ℤ)) + f (-((b 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s a +
       (f (-((a : ℕ) : ℤ)) + f (-((c 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s (b j))) = 0 := by
    have e : (∑ j ∈ range L, TiedMixedTerm S.X S.Y S.m (R+s) a (b j) (c j) R) =
        -(∑ j ∈ range L,
          ((f (-((b 0 : ℕ) : ℤ)) + f (-((a : ℕ) : ℤ))) * Guard.layer S.Y S.m s (c j) +
           (f (-((c 0 : ℕ) : ℤ)) + f (-((b 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s a +
           (f (-((a : ℕ) : ℤ)) + f (-((c 0 : ℕ) : ℤ))) * Guard.layer S.Y S.m s (b j))) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj => term j (mem_range.mp hj)
    rw [e, neg_eq_zero] at raw
    exact raw
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at sums
  change Guard.layer S.Y S.m s a *
      (TiedPulseCycle f h (-((b 0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((c 0 : ℕ) : ℤ) : ZMod h)) +
    TiedPhysicalClassMean S.Y S.m s L b *
      (TiedPulseCycle f h (-((c 0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h)) +
    TiedPhysicalClassMean S.Y S.m s L c *
      (TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((b 0 : ℕ) : ℤ) : ZMod h)) = 0
  have pb : TiedPulseCycle f h (-((b 0 : ℕ) : ZMod h)) = f (-((b 0 : ℕ) : ℤ)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using tied_pulse_cycle_int per (-((b 0 : ℕ) : ℤ))
  have pc : TiedPulseCycle f h (-((c 0 : ℕ) : ZMod h)) = f (-((c 0 : ℕ) : ℤ)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using tied_pulse_cycle_int per (-((c 0 : ℕ) : ℤ))
  have pa : TiedPulseCycle f h (-((a : ℕ) : ZMod h)) = f (-((a : ℕ) : ℤ)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using tied_pulse_cycle_int per (-((a : ℕ) : ℤ))
  simp only [Int.cast_natCast, pb, pc, pa, TiedPhysicalClassMean]
  field_simp
  linear_combination sums

/-- The regular physical mean becomes the manuscript's cyclic class-mean
formula.  The Y cycle is read from actual proper second-block coefficients;
the possibly simultaneous `a`-value stays an actual physical coefficient. -/
theorem Carrier.tied_regular_cyclic_unknown_mean
    {d p q h t d' R s a r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    let K := (S.m-a)/h
    let b0 := p+r+K*h
    let c0 := S.m+(R+s)-(p+r)
    let P := TiedPulseCycle f h
    let V := TiedCurrentCycle S.Y S.m s p
    Guard.layer S.Y S.m s a * (P (-((b0 : ℕ) : ℤ) : ZMod h) + P (-((c0 : ℕ) : ℤ) : ZMod h)) +
      SkewExistenceAyb.ChangeWords.classMean D.h_p V (b0 : ZMod p) *
        (P (-((c0 : ℕ) : ℤ) : ZMod h) + P (-((a : ℕ) : ℤ) : ZMod h)) +
      SkewExistenceAyb.ChangeWords.classMean D.h_p V (c0 : ZMod p) *
        (P (-((a : ℕ) : ℤ) : ZMod h) + P (-((b0 : ℕ) : ℤ) : ZMod h)) = 0 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have hx : h ∣ S.m-a := Nat.dvd_sub hm ha
  let L := p/h
  let K := (S.m-a)/h
  let b : ℕ → ℕ := fun j => p+r+(K+j)*h
  let c : ℕ → ℕ := fun j => S.m+(R+s)-(p+r+j*h)
  have Keq : K*h = S.m-a := by dsimp [K]; rw [Nat.mul_comm, Nat.mul_div_cancel' hx]
  have Leq : L*h = p := by dsimp [L]; rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have xlt : S.m-a < p := by have := D.guard.three; omega
  have Klt : K < L := by nlinarith [xlt, Keq, Leq]
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have sC : s ≤ S.c := by have := F.total_fit; omega
  have Rc := D.pulse_fit
  have off_r : ¬h ∣ r := by intro div; have := Nat.le_of_dvd r0 div; omega
  have physical (j : ℕ) (jL : j < L) :
      b j < S.m ∧ ¬h ∣ b j ∧ c j < S.m ∧ ¬h ∣ c j := by
    have jbound := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have kbound := Nat.mul_lt_mul_of_pos_right Klt h0
    have e : (K+j)*h = K*h+j*h := by ring
    have e' : (j+1)*h = j*h+h := by ring
    have base_lt : p+r+j*h < 2*p := by nlinarith [jbound, e', Leq]
    have b_lt : p+r+(K+j)*h < 3*p := by nlinarith [jbound, kbound, e, e', Leq]
    have base_fit : p+r+j*h ≤ S.m+(R+s) := by omega
    have cadd : c j+j*h = c 0 := by dsimp [c]; omega
    have offb : ¬h ∣ b j := by
      intro div
      have d : h ∣ p+(K+j)*h := dvd_add D.h_p (dvd_mul_left h (K+j))
      have sub := Nat.dvd_sub div d
      apply off_r
      have equal : b j-(p+(K+j)*h) = r := by dsimp [b]; omega
      exact equal ▸ sub
    have offc : ¬h ∣ c j := by
      intro div
      apply offcomp
      have plus := dvd_add div (dvd_mul_left h j)
      simpa only [cadd, c, zero_mul, add_zero] using plus
    have cbound : c j+(p+r+j*h) = S.m+(R+s) := by dsimp [c]; omega
    have boundC : c j < S.m := by omega
    exact ⟨by dsimp [b]; omega, offb, boundC, offc⟩
  have bphase (j : ℕ) (jL : j < L) :
      ((b j : ℕ) : ZMod p) = (b 0 : ZMod p)+((j*h : ℕ) : ZMod p) := by
    have e : b j = b 0+j*h := by dsimp [b]; ring
    rw [e, Nat.cast_add]
  have cphase (j : ℕ) (jL : j < L) :
      ((c j : ℕ) : ZMod p) = (c 0 : ZMod p)-((j*h : ℕ) : ZMod p) := by
    have jbound := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e' : (j+1)*h = j*h+h := by ring
    have base_lt : p+r+j*h < 2*p := by nlinarith [jbound, e', Leq]
    have e : c j+j*h = c 0 := by dsimp [c]; omega
    have cast := congrArg (fun z : ℕ => (z : ZMod p)) e
    push_cast at cast ⊢
    linear_combination cast
  have mb := Carrier.tied_physical_mean_is_classMean S D F hs b (b 0 : ZMod p)
    (fun j jL => ⟨(physical j jL).1, (physical j jL).2.1⟩) bphase
  have mc := Carrier.tied_physical_mean_is_classMean_reverse S D F hs c (c 0 : ZMod p)
    (fun j jL => ⟨(physical j jL).2.2.1, (physical j jL).2.2.2⟩) cphase
  have eq := Carrier.tied_regular_physical_profile_mean S D F hs sh ct per slice am window ha r0 rh offcomp
  change Guard.layer S.Y S.m s a *
      (TiedPulseCycle f h (-((b 0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((c 0 : ℕ) : ℤ) : ZMod h)) +
    TiedPhysicalClassMean S.Y S.m s L b *
      (TiedPulseCycle f h (-((c 0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h)) +
    TiedPhysicalClassMean S.Y S.m s L c *
      (TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((b 0 : ℕ) : ℤ) : ZMod h)) = 0 at eq
  rw [mb, mc] at eq
  simpa only [b, c, Nat.add_zero, zero_mul] using eq

/-- The regular cyclic mean is supplied directly by the whole-layer
pulse, rather than by a separately assumed pulse function. -/
theorem Carrier.tied_regular_cyclic_mean_of_whole_layer
    {d p q h t d' R s a r : ℕ} [NeZero d] [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (H0 : S.H = 0) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x)
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    ∃ f : ℤ → HField, Function.Periodic f h ∧
      (∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u)) ∧
      (let K := (S.m-a)/h
       let b0 := p+r+K*h
       let c0 := S.m+(R+s)-(p+r)
       let P := TiedPulseCycle f h
       let V := TiedCurrentCycle S.Y S.m s p
       Guard.layer S.Y S.m s a * (P (-((b0 : ℕ) : ℤ) : ZMod h) + P (-((c0 : ℕ) : ℤ) : ZMod h)) +
         SkewExistenceAyb.ChangeWords.classMean D.h_p V (b0 : ZMod p) *
           (P (-((c0 : ℕ) : ℤ) : ZMod h) + P (-((a : ℕ) : ℤ) : ZMod h)) +
         SkewExistenceAyb.ChangeWords.classMean D.h_p V (c0 : ZMod p) *
           (P (-((a : ℕ) : ℤ) : ZMod h) + P (-((b0 : ℕ) : ℤ) : ZMod h)) = 0) := by
  obtain ⟨f, per, slice⟩ := Carrier.tied_slice_of_whole_layer S H0 R0 Rc lower value period
  exact ⟨f, per, slice,
    Carrier.tied_regular_cyclic_unknown_mean S D F hs sh ct per slice am window ha r0 rh offcomp⟩

/-- Changing a cyclic list at one simultaneous-grid value does not affect a
private class mean.  This is a sum statement, not an assertion that the
changed value is a physical completion. -/
theorem tied_private_classMean_update {p h : ℕ} [NeZero p] [NeZero h] (hp : h ∣ p)
    (V : ZMod p → HField) (a j : ZMod p) (v : HField)
    (agrid : ZMod.castHom hp (ZMod h) a = 0)
    (jprivate : ZMod.castHom hp (ZMod h) j ≠ 0) :
    SkewExistenceAyb.ChangeWords.classMean hp (Function.update V a v) j =
      SkewExistenceAyb.ChangeWords.classMean hp V j := by
  classical
  unfold SkewExistenceAyb.ChangeWords.classMean
  congr 1
  refine sum_congr rfl fun z hz => ?_
  have hz0 := (SkewExistenceAyb.ChangeWords.mem_grid (h := hp)).mp hz
  have ne : j+z ≠ a := by
    intro eq
    have cast := congrArg (ZMod.castHom hp (ZMod h)) eq
    rw [map_add, hz0, add_zero, agrid] at cast
    exact jprivate cast
  simp [Function.update, ne]

/-- The regular physical formula in the literal abstract unknown-mean shape.
Only the selected simultaneous `a` entry is set, and it is set to its
actual physical value; private class means are unchanged by that update.
No equation is claimed on the excluded companion class. -/
theorem Carrier.tied_regular_anchored_unknown_mean
    {d p q h t d' R s a r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    let K := (S.m-a)/h
    let b0 := p+r+K*h
    let c0 := S.m+(R+s)-(p+r)
    let π := ZMod.castHom D.h_p (ZMod h)
    let V := Function.update (TiedCurrentCycle S.Y S.m s p) (a : ZMod p)
      (Guard.layer S.Y S.m s a)
    let Q : ZMod h → HField := fun z => TiedPulseCycle f h (-z)
    V (a : ZMod p) * (Q (π (b0 : ZMod p)) + Q (π (c0 : ZMod p))) +
      SkewExistenceAyb.ChangeWords.classMean D.h_p V (b0 : ZMod p) *
        (Q (π (c0 : ZMod p)) + Q (π (a : ZMod p))) +
      SkewExistenceAyb.ChangeWords.classMean D.h_p V (c0 : ZMod p) *
        (Q (π (a : ZMod p)) + Q (π (b0 : ZMod p))) = 0 := by
  classical
  let K := (S.m-a)/h
  let b0 := p+r+K*h
  let c0 := S.m+(R+s)-(p+r)
  let π := ZMod.castHom D.h_p (ZMod h)
  let V := TiedCurrentCycle S.Y S.m s p
  have agrid : π (a : ZMod p) = 0 := by
    dsimp only [π]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 ha
  have off_r : ¬h ∣ r := by intro div; have := Nat.le_of_dvd r0 div; omega
  have off_b : ¬h ∣ b0 := by
    intro div
    have d : h ∣ p+K*h := dvd_add D.h_p (dvd_mul_left h K)
    have sub := Nat.dvd_sub div d
    apply off_r
    have e : b0-(p+K*h) = r := by dsimp [b0]; omega
    exact e ▸ sub
  have bpriv : π (b0 : ZMod p) ≠ 0 := by
    intro zero
    apply off_b
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [π, map_natCast] using zero
  have cpriv : π (c0 : ZMod p) ≠ 0 := by
    intro zero
    apply offcomp
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [π, c0, map_natCast] using zero
  have mb := tied_private_classMean_update D.h_p V (a : ZMod p) (b0 : ZMod p)
    (Guard.layer S.Y S.m s a) agrid bpriv
  have mc := tied_private_classMean_update D.h_p V (a : ZMod p) (c0 : ZMod p)
    (Guard.layer S.Y S.m s a) agrid cpriv
  have eq := Carrier.tied_regular_cyclic_unknown_mean S D F hs sh ct per slice am window ha r0 rh offcomp
  change Guard.layer S.Y S.m s a *
      (TiedPulseCycle f h (-((b0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((c0 : ℕ) : ℤ) : ZMod h)) +
    SkewExistenceAyb.ChangeWords.classMean D.h_p V (b0 : ZMod p) *
      (TiedPulseCycle f h (-((c0 : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h)) +
    SkewExistenceAyb.ChangeWords.classMean D.h_p V (c0 : ZMod p) *
      (TiedPulseCycle f h (-((a : ℕ) : ℤ) : ZMod h) + TiedPulseCycle f h (-((b0 : ℕ) : ℤ) : ZMod h)) = 0 at eq
  rw [← mb, ← mc] at eq
  dsimp only
  simp only [map_natCast]
  simpa [Function.update, V, b0, c0, K, Int.cast_neg, Int.cast_natCast] using eq

/-- The anchored regular cyclic mean is obtained directly from the actual
whole-layer pulse, without assuming a later-X cycle or a completed Y axis. -/
theorem Carrier.tied_regular_anchored_mean_of_whole_layer
    {d p q h t d' R s a r : ℕ} [NeZero d] [NeZero p] [NeZero h] {W : ℤ → HField}
    (S : Carrier HField d) (H0 : S.H = 0) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x)
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    ∃ f : ℤ → HField, Function.Periodic f h ∧
      (∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u)) ∧
      (let K := (S.m-a)/h
       let b0 := p+r+K*h
       let c0 := S.m+(R+s)-(p+r)
       let π := ZMod.castHom D.h_p (ZMod h)
       let V := Function.update (TiedCurrentCycle S.Y S.m s p) (a : ZMod p)
         (Guard.layer S.Y S.m s a)
       let Q : ZMod h → HField := fun z => TiedPulseCycle f h (-z)
       V (a : ZMod p) * (Q (π (b0 : ZMod p)) + Q (π (c0 : ZMod p))) +
         SkewExistenceAyb.ChangeWords.classMean D.h_p V (b0 : ZMod p) *
           (Q (π (c0 : ZMod p)) + Q (π (a : ZMod p))) +
         SkewExistenceAyb.ChangeWords.classMean D.h_p V (c0 : ZMod p) *
           (Q (π (a : ZMod p)) + Q (π (b0 : ZMod p))) = 0) := by
  obtain ⟨f, per, slice⟩ := Carrier.tied_slice_of_whole_layer S H0 R0 Rc lower value period
  exact ⟨f, per, slice,
    Carrier.tied_regular_anchored_unknown_mean S D F hs sh ct per slice am window ha r0 rh offcomp⟩

end SkewExistenceAyb.Induction
