/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedOneGridFailure

/-! The actual two-private comparison at a divisible first Y failure. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- On a grid-divisible total, either both exponents lie on the grid or
both are private.  This is the correct simultaneous-class omission. -/
theorem tied_divisible_pair_grid_iff {h m s i j : ℕ}
    (hm : h ∣ m) (hs : h ∣ s) (total : i+j = m+s) : h ∣ i ↔ h ∣ j := by
  have both : h ∣ i+j := by rw [total]; exact dvd_add hm hs
  constructor
  · intro hi
    have d := Nat.dvd_sub both hi
    simpa using d
  · intro hj
    have d := Nat.dvd_sub both hj
    simpa using d

/-- A true off-grid first Y failure at a grid-divisible age has an actual
coefficient with both exponents private. -/
theorem TiedFirstYFailure.two_private_of_divisible {Y : ℕ → ℕ → HField}
    {m M h s : ℕ} (F : TiedFirstYFailure Y m M h s) (hm : h ∣ m) (hs : h ∣ s) :
    ∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧ Y i j ≠ 0 ∧ ¬h ∣ i ∧ ¬h ∣ j := by
  obtain ⟨i, iM, j, jM, total, ne, off⟩ := F.failure
  have pair := tied_divisible_pair_grid_iff hm hs total
  rcases off with offi | offj
  · exact ⟨i, iM, j, jM, total, ne, offi, fun hj => offi (pair.mpr hj)⟩
  · exact ⟨i, iM, j, jM, total, ne, fun hi => offj (pair.mp hi), offj⟩

/-- At a positive divisible age the entire short earlier-Y-zero window lies
strictly before the target. -/
theorem TiedFirstYFailure.short_before_divisible {Y : ℕ → ℕ → HField}
    {m M h s eta : ℕ} (F : TiedFirstYFailure Y m M h s) (hs : h ∣ s) (short : eta < h) :
    eta < s := by
  have bound := Nat.le_of_dvd F.positive hs
  omega

/-- The fitted physical two-private comparison at a divisible age.  The
intermediate products are cancelled by the actual first X pulse and earlier
Y-zero band, not by the off-age last-square theorem. -/
theorem Guard.tied_divisible_private_step {X Y : ℕ → ℕ → HField}
    {m p h s M R eta x I : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (hp : h ∣ p) (hs : h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (x0 : 0 < x) (xI : x < I) (Im : I ≤ m)
    (third_fit : m+s+x-I ≤ M)
    (active : X (m-x) x ≠ 0) (privateI : ¬h ∣ I) :
    Guard.layer Y m s I = Guard.layer Y m s (I-x) := by
  have xm : x ≤ m := by omega
  have xact : X x (m-x) ≠ 0 := by
    rw [G.skX x (m-x)]
    exact neg_ne_zero.mpr active
  have hx : h ∣ x := hp.trans (G.supp x xm xact)
  have hm : h ∣ m := hp.trans G.p_dvd
  let c := m+s+x-I
  have cfit : c ≤ m+s := by dsimp [c]; omega
  have offc : ¬h ∣ c := by
    intro hc
    have whole : h ∣ m+s+x := dvd_add (dvd_add hm hs) hx
    have div := Nat.dvd_sub whole hc
    have eq : m+s+x-c = I := by dsimp [c]; omega
    exact privateI (eq ▸ div)
  have za : Guard.layer Y m 0 (m-x) = 0 := by
    apply (G.active_guard 0 (by simp) (m-x) (by omega)).1
    simpa [Nat.sub_sub_self xm] using active
  have zb : Guard.layer Y m 0 I = 0 := tied_layer_off_grid support privateI
  have privateC : Guard.layer Y m 0 c = 0 := tied_layer_off_grid support offc
  have oldb : X I (m-I) = 0 := G.tied_old_off_grid hp privateI
  have oldc : X c (m-c) = 0 := G.tied_old_off_grid hp offc
  have square := G.tied_square_of_first_pulse pol pulse silent s0 target box
    (a := m-x) (b := I) (c := c) (by omega) (by omega) third_fit
    (by dsimp [c]; omega) oldb oldc privateC
  rw [za, zb, zero_mul, zero_mul, add_zero] at square
  have skew := G.layer_skew (s := s) (c := c) cfit
  have ec : m+s-c = I-x := by dsimp [c]; omega
  rw [skew, ec, show m-(m-x) = x by omega] at square
  have z : Guard.layer Y m s I + -Guard.layer Y m s (I-x) = 0 := by
    have eq : X (m-x) x * (Guard.layer Y m s I + -Guard.layer Y m s (I-x)) = 0 := by
      exact neg_eq_zero.mp square.symm
    exact (mul_eq_zero.mp eq).resolve_left active
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using z)

/-- Both actual legs and their translates stay private on a divisible-age
total when the old shift lies on the grid. -/
theorem tied_divisible_private_legs {h m s x I : ℕ}
    (hm : h ∣ m) (hs : h ∣ s) (hx : h ∣ x)
    (xI : x < I) (fit : I ≤ m+s) (offI : ¬h ∣ I) :
    ¬h ∣ I-x ∧ ¬h ∣ m+s-I ∧ ¬h ∣ m+s+x-I := by
  have whole : h ∣ m+s := dvd_add hm hs
  constructor
  · intro hsub
    apply offI
    have d := dvd_add hsub hx
    simpa [Nat.sub_add_cancel (show x ≤ I by omega)] using d
  constructor
  · intro hcomp
    apply offI
    have d := Nat.dvd_sub whole hcomp
    have e : m+s-(m+s-I) = I := by omega
    exact e ▸ d
  · intro hcomp
    apply offI
    have d := Nat.dvd_sub (dvd_add whole hx) hcomp
    have e : m+s+x-(m+s+x-I) = I := by omega
    exact e ▸ d

/-- Physical form of the divisible-age comparison: both actual coefficient
pairs and their shifted partners are private and fitted. -/
theorem Guard.tied_divisible_private_physical {X Y : ℕ → ℕ → HField}
    {m p h s M R eta x I : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (hp : h ∣ p) (hs : h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (x0 : 0 < x) (xI : x < I) (Im : I ≤ m) (third_fit : m+s+x-I ≤ M)
    (active : X (m-x) x ≠ 0) (privateI : ¬h ∣ I) :
    (¬h ∣ I ∧ ¬h ∣ m+s-I) ∧
    (¬h ∣ I-x ∧ ¬h ∣ m+s+x-I) ∧
    Y I (m+s-I) = Y (I-x) (m+s+x-I) := by
  have xm : x ≤ m := by omega
  have xact : X x (m-x) ≠ 0 := by
    rw [G.skX x (m-x)]
    exact neg_ne_zero.mpr active
  have hx : h ∣ x := hp.trans (G.supp x xm xact)
  obtain ⟨off_shift, off_mate, off_third⟩ :=
    tied_divisible_private_legs (hp.trans G.p_dvd) hs hx xI (by omega) privateI
  refine ⟨⟨privateI, off_mate⟩, ⟨off_shift, off_third⟩, ?_⟩
  have eq := G.tied_divisible_private_step pol pulse silent s0 target box hp hs support
    x0 xI Im third_fit active privateI
  unfold Guard.layer at eq
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show m+s-(I-x) = m+s+x-I by omega] at eq
  exact eq

/-- Two actual old-active shifts at distance `p` supply the proper `p`-step
on two private legs, provided both physical squares fit.  Their third
exponent is the same; no simultaneous grid pair is filled. -/
theorem Guard.tied_divisible_two_lift_p_step {X Y : ℕ → ℕ → HField}
    {m p h s M R eta x I : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (hp : h ∣ p) (hs : h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (x0 : 0 < x) (xI : x < I) (fit : I+p ≤ m) (third_fit : m+s+x-I ≤ M)
    (active : X (m-x) x ≠ 0) (active_next : X (m-(x+p)) (x+p) ≠ 0)
    (privateI : ¬h ∣ I) :
    Guard.layer Y m s I = Guard.layer Y m s (I+p) := by
  have off_next : ¬h ∣ I+p := by
    intro d
    have hd := Nat.dvd_sub d hp
    apply privateI
    simpa using hd
  have first := G.tied_divisible_private_step pol pulse silent s0 target box hp hs support
    x0 xI (by omega) third_fit active privateI
  have second := G.tied_divisible_private_step pol pulse silent s0 target box hp hs support
    (x := x+p) (I := I+p) (by omega) (by omega) fit
    (by have := third_fit; omega) active_next off_next
  have e : I+p-(x+p) = I-x := by omega
  rw [e] at second
  exact first.trans second.symm

/-- On every private residue the actual complementary active shifts generate
a constant fitted `p`-block.  Wrapped comparisons use the reflected old
active coefficient and a second fitted physical square. -/
theorem Guard.tied_divisible_private_p_block {X Y : ℕ → ℕ → HField}
    {m p h s M R eta r : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (hp : h ∣ p) (hs : h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (rp : r < p) (offr : ¬h ∣ r) :
    ∀ k < m/p, Guard.layer Y m s (r+k*p) = Guard.layer Y m s r := by
  have p0 : 0 < p := by have := G.room; omega
  have r0 : 0 < r := by
    by_contra nz
    have : r = 0 := by omega
    exact offr (by rw [this]; exact dvd_zero _)
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  let f : ℕ → HField := fun k => Guard.layer Y m s (r+k*p)
  have step : ∀ j k, j < m/p → k < m/p → X (p*j) (m-p*j) ≠ 0 →
      f k = f (if j ≤ k then k-j else k+m/p-j) := by
    intro j k jN kN active
    have j0 : 0 < j := by
      by_contra no
      have : j = 0 := by omega
      subst j
      simp only [mul_zero, G.rowX] at active
      exact active rfl
    have jbound : p*j < m := by nlinarith
    have kbound : r+k*p < m := by nlinarith
    have off : ¬h ∣ r+k*p := by
      intro hd
      have d := Nat.dvd_sub hd (dvd_mul_of_dvd_right hp k)
      apply offr
      simpa using d
    by_cases order : j ≤ k
    · have xI : p*j < r+k*p := by nlinarith
      have old : X (m-p*j) (p*j) ≠ 0 := by
        rw [G.skX (m-p*j) (p*j)]
        exact neg_ne_zero.mpr active
      have eq := G.tied_divisible_private_step pol pulse silent s0 target box hp hs support
        (x := p*j) (I := r+k*p) (by nlinarith) xI (by omega) (by omega) old off
      rw [ite_eq_left order]
      have idx : r+k*p-p*j = r+(k-j)*p := by
        rw [Nat.sub_mul]
        have e : p*j = j*p := Nat.mul_comm p j
        have le : j*p ≤ k*p := Nat.mul_le_mul_right p order
        omega
      simpa only [f, idx] using eq
    · have jk : k < j := by omega
      have x0 : 0 < m-p*j := by omega
      have sub := Nat.sub_add_cancel (show j ≤ k+m/p by omega)
      let l := k+m/p-j
      have lN : l < m/p := by dsimp [l]; omega
      have bbound : r+l*p < m := by nlinarith
      have bform : r+l*p = r+k*p+(m-p*j) := by
        have e := congrArg (fun z : ℕ => z*p) sub
        simp only [Nat.add_mul] at e
        have e' : (k+m/p-j)*p+j*p = k*p+m := by nlinarith [e, pN]
        have pj : p*j = j*p := Nat.mul_comm p j
        dsimp [l]
        omega
      have xI : m-p*j < r+l*p := by rw [bform]; omega
      have old : X (m-(m-p*j)) (m-p*j) ≠ 0 := by
        rw [Nat.sub_sub_self (by omega)]
        exact active
      have off' : ¬h ∣ r+l*p := by
        intro hd
        have d := Nat.dvd_sub hd (dvd_mul_of_dvd_right hp l)
        apply offr
        simpa using d
      have eq := G.tied_divisible_private_step pol pulse silent s0 target box hp hs support
        (x := m-p*j) (I := r+l*p) x0 xI (by omega) (by omega) old off'
      have landing : r+l*p-(m-p*j) = r+k*p := by rw [bform]; omega
      rw [landing] at eq
      rw [ite_eq_right order]
      simpa only [f, l] using eq.symm
  have all := G.constant_of_shifts f step
  intro k kN
  simpa only [f, zero_mul, add_zero] using all k kN

/-- At a first divisible failure, the fitted proper `p`-step on the private
block is unconditional on adjacent active lifts; the actual support
generation supplies the needed combinations. -/
theorem Carrier.tied_divisible_failure_private_p_block
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (rp : r < p) (offr : ¬h ∣ r) :
    ∀ k < S.m/p, Guard.layer S.Y S.m s (r+k*p) = Guard.layer S.Y S.m s r := by
  have silent := F.earlier_zero (D.h_p.trans D.guard.p_dvd) D.short
  exact D.guard.tied_divisible_private_p_block S.polarized D.pulse silent F.positive
    (by have := F.total_fit; have := D.pulse_fit; omega) F.total_fit
    D.h_p hs D.support rp offr

/-- Any two fitted private sites a distance `p` apart in the actual first
block have the proper p-step, obtained from old-support generation rather
than an adjacent-active-lift assumption. -/
theorem Carrier.tied_divisible_failure_proper_p_step
    {d p q h t d' R s I : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (fit : I+p ≤ S.m) (privateI : ¬h ∣ I) :
    (¬h ∣ I ∧ ¬h ∣ S.m+s-I) ∧
    (¬h ∣ I+p ∧ ¬h ∣ S.m+s-(I+p)) ∧
    S.Y I (S.m+s-I) = S.Y (I+p) (S.m+s-(I+p)) := by
  have p0 : 0 < p := by have := D.guard.room; omega
  have off_next : ¬h ∣ I+p := by
    intro hd
    have sub := Nat.dvd_sub hd D.h_p
    apply privateI
    simpa using sub
  have I0 : 0 < I := by
    by_contra nz
    have : I = 0 := by omega
    exact privateI (by rw [this]; exact dvd_zero _)
  have grid_sum : h ∣ S.m+s := dvd_add (D.h_p.trans D.guard.p_dvd) hs
  have off_mate : ¬h ∣ S.m+s-I := by
    intro hd
    have div := Nat.dvd_sub grid_sum hd
    apply privateI
    have e : S.m+s-(S.m+s-I) = I := by omega
    exact e ▸ div
  have off_next_mate : ¬h ∣ S.m+s-(I+p) := by
    intro hd
    have div := Nat.dvd_sub grid_sum hd
    apply off_next
    have e : S.m+s-(S.m+s-(I+p)) = I+p := by omega
    exact e ▸ div
  refine ⟨⟨privateI, off_mate⟩, ⟨off_next, off_next_mate⟩, ?_⟩
  let r := I%p
  let k := I/p
  have rp : r < p := Nat.mod_lt _ p0
  have decomp : r+p*k = I := Nat.mod_add_div I p
  have offr : ¬h ∣ r := by
    intro hr
    apply privateI
    rw [← decomp]
    exact dvd_add hr (dvd_mul_of_dvd_left D.h_p k)
  have pN : p*(S.m/p) = S.m := Nat.mul_div_cancel' D.guard.p_dvd
  have upper : I+p < S.m := by
    apply lt_of_le_of_ne fit
    intro e
    apply off_next
    rw [e]
    exact D.h_p.trans D.guard.p_dvd
  have kn : k < S.m/p := by nlinarith
  have knext : k+1 < S.m/p := by nlinarith
  have a := Carrier.tied_divisible_failure_private_p_block S D F hs rp offr k kn
  have b := Carrier.tied_divisible_failure_private_p_block S D F hs rp offr (k+1) knext
  have idx : r+k*p = I := by nlinarith [decomp]
  have idx' : r+(k+1)*p = I+p := by nlinarith [decomp]
  rw [idx] at a
  rw [idx'] at b
  have eq := a.trans b.symm
  unfold Guard.layer at eq
  rw [ite_eq_left (by omega), ite_eq_left (by omega)] at eq
  exact eq

/-- The high proper portion of the divisible-age p-step is the skew
reflection of the fitted private block; both reflected physical positions
and the omitted simultaneous class remain explicit. -/
theorem Carrier.tied_divisible_failure_reflected_p_step
    {d p q h t d' R s I : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (Ipos : s ≤ I) (fit : I+p ≤ S.m+s) (privateI : ¬h ∣ I) :
    S.Y I (S.m+s-I) = S.Y (I+p) (S.m+s-(I+p)) := by
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have all : h ∣ S.m+s := dvd_add hm hs
  have off_next : ¬h ∣ I+p := by
    intro hd
    have div := Nat.dvd_sub hd D.h_p
    apply privateI
    simpa using div
  let J := S.m+s-(I+p)
  have offJ : ¬h ∣ J := by
    intro hJ
    have div := Nat.dvd_sub all hJ
    have e : S.m+s-J = I+p := by dsimp [J]; omega
    exact off_next (e ▸ div)
  have Jfit : J+p ≤ S.m := by dsimp [J]; omega
  have step := Carrier.tied_divisible_failure_proper_p_step S D F hs Jfit offJ
  have eq := step.2.2
  have e1 : S.m+s-J = I+p := by dsimp [J]; omega
  have e2 : J+p = S.m+s-I := by dsimp [J]; omega
  have e3 : S.m+s-(J+p) = I := by dsimp [J]; omega
  rw [e1, e3, e2, S.Y_skew J (I+p), S.Y_skew (S.m+s-I) I] at eq
  linear_combination eq

/-- Full proper divisible-age p-step on two-private pairs, under the real
room condition `s+p≤m`.  Both axes remain genuinely positive and the
simultaneous grid class is not assigned a completion. -/
theorem Carrier.tied_divisible_failure_proper_full
    {d p q h t d' R s I : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (room : s+p ≤ S.m) (fit : I+p ≤ S.m+s) (privateI : ¬h ∣ I) :
    0 < I ∧ 0 < S.m+s-(I+p) ∧
    (¬h ∣ I ∧ ¬h ∣ S.m+s-I) ∧
    (¬h ∣ I+p ∧ ¬h ∣ S.m+s-(I+p)) ∧
    S.Y I (S.m+s-I) = S.Y (I+p) (S.m+s-(I+p)) := by
  have p0 : 0 < p := by have := D.guard.room; omega
  have I0 : 0 < I := by
    by_contra nz
    have : I = 0 := by omega
    exact privateI (by rw [this]; exact dvd_zero _)
  have all : h ∣ S.m+s := dvd_add (D.h_p.trans D.guard.p_dvd) hs
  have off_next : ¬h ∣ I+p := by
    intro hd
    have sub := Nat.dvd_sub hd D.h_p
    apply privateI
    simpa using sub
  have strict : I+p < S.m+s := by
    apply lt_of_le_of_ne fit
    intro eq
    apply off_next
    rwa [eq]
  have off_mate : ¬h ∣ S.m+s-I := by
    intro hd
    have div := Nat.dvd_sub all hd
    apply privateI
    have e : S.m+s-(S.m+s-I) = I := by omega
    exact e ▸ div
  have off_next_mate : ¬h ∣ S.m+s-(I+p) := by
    intro hd
    have div := Nat.dvd_sub all hd
    apply off_next
    have e : S.m+s-(S.m+s-(I+p)) = I+p := by omega
    exact e ▸ div
  refine ⟨I0, by omega, ⟨privateI, off_mate⟩, ⟨off_next, off_next_mate⟩, ?_⟩
  by_cases low : I+p ≤ S.m
  · exact (Carrier.tied_divisible_failure_proper_p_step S D F hs low privateI).2.2
  · exact Carrier.tied_divisible_failure_reflected_p_step S D F hs (by omega) fit privateI

/-- The manuscript's `c<t` size supplies the physical room for the full
proper private p-step, without adding a horizon to the restart record. -/
theorem Carrier.tied_divisible_failure_proper_from_higher_size
    {d p q h t d' R s I : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (fit : I+p ≤ S.m+s) (privateI : ¬h ∣ I) :
    0 < I ∧ 0 < S.m+s-(I+p) ∧
    (¬h ∣ I ∧ ¬h ∣ S.m+s-I) ∧
    (¬h ∣ I+p ∧ ¬h ∣ S.m+s-(I+p)) ∧
    S.Y I (S.m+s-I) = S.Y (I+p) (S.m+s-(I+p)) := by
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have three := D.guard.three
  have room : s+p ≤ S.m := by have := F.total_fit; omega
  exact Carrier.tied_divisible_failure_proper_full S D F hs room fit privateI

/-- One cyclic physical contribution at the mixed total.  At index `R` this
is precisely the pulse `X^(R)` paired with the current `Y^(s)`. -/
noncomputable def TiedMixedTerm (X Y : ℕ → ℕ → HField) (m total a b c u : ℕ) : HField :=
  (X (m+u-b) b - X a (m+u-a)) * Guard.layer Y m (total-u) c +
  (X (m+u-c) c - X b (m+u-b)) * Guard.layer Y m (total-u) a +
  (X (m+u-a) a - X c (m+u-c)) * Guard.layer Y m (total-u) b

/-- Exact current-grade physical equation before component selection.  The
two remaining sums are kept intact; neither their vanishing nor a completed
periodic profile is assumed. -/
theorem Guard.tied_mixed_grade_exact {X Y : ℕ → ℕ → HField}
    {m p M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s)) :
    TiedMixedTerm X Y m (R+s) a b c R +
      (∑ u ∈ range R, TiedMixedTerm X Y m (R+s) a b c u) +
      (∑ v ∈ range s, TiedMixedTerm X Y m (R+s) a b c (R+1+v)) = 0 := by
  have pol' := pol a aM b bM c cM
  rw [G.half_all sum, G.half_all (show b+c+a = m+m+(R+s) by omega),
    G.half_all (show c+a+b = m+m+(R+s) by omega)] at pol'
  have all : (∑ u ∈ range (R+s+1), TiedMixedTerm X Y m (R+s) a b c u) = 0 := by
    simp only [TiedMixedTerm, sum_add_distrib]
    exact pol'
  rw [show R+s+1 = (R+1)+s by omega, sum_range_add, sum_range_succ] at all
  linear_combination all

/-- The singled-out term is the actual first-X-pulse/current-Y-age cyclic
product, with both physical orientations retained. -/
theorem tied_mixed_term_current {X Y : ℕ → ℕ → HField} {m R s a b c : ℕ} :
    TiedMixedTerm X Y m (R+s) a b c R =
      (X (m+R-b) b - X a (m+R-a)) * Guard.layer Y m s c +
      (X (m+R-c) c - X b (m+R-b)) * Guard.layer Y m s a +
      (X (m+R-a) a - X c (m+R-c)) * Guard.layer Y m s b := by
  simp only [TiedMixedTerm, Nat.add_sub_cancel_left]

/-- At any strict earlier age, a private physical exponent forces the
actual Y layer to vanish; no completion is used. -/
theorem TiedFirstYFailure.private_earlier_layer {Y : ℕ → ℕ → HField}
    {m M h s v z : ℕ} (F : TiedFirstYFailure Y m M h s)
    (box : m+s ≤ M) (vs : v < s) (off : ¬h ∣ z) :
    Guard.layer Y m v z = 0 := by
  unfold Guard.layer
  split_ifs with fit
  · by_contra ne
    have grid := F.earlier z (by omega) (m+v-z) (by omega) (by omega) ne
    exact off grid.1
  · rfl

/-- On a fitted triple of private legs the exact mixed current-grade
equation is pure: all earlier-X costs vanish by the first pulse, while all
later-X costs pair with strictly earlier private Y layers. -/
theorem Guard.tied_mixed_current_three_private {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offa : ¬h ∣ a) (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    TiedMixedTerm X Y m (R+s) a b c R = 0 := by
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
  have high : (∑ v ∈ range s, TiedMixedTerm X Y m (R+s) a b c (R+1+v)) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    rw [mem_range] at hv
    have earlier : R+s-(R+1+v) < s := by omega
    have za := F.private_earlier_layer sbox earlier offa
    have zb := F.private_earlier_layer sbox earlier offb
    have zc := F.private_earlier_layer sbox earlier offc
    simp only [TiedMixedTerm, za, zb, zc, mul_zero, add_zero]
  have za := G.tied_old_off_grid hp offa
  have zb := G.tied_old_off_grid hp offb
  have zc := G.tied_old_off_grid hp offc
  have za' : X (m-a) a = 0 := by rw [G.skX, za, neg_zero]
  have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
  have lead : TiedMixedTerm X Y m (R+s) a b c 0 = 0 := by
    simp only [TiedMixedTerm, za, zb, zc, za', zb', zc',
      sub_self, zero_mul, add_zero]
  have eq := G.tied_mixed_grade_exact pol aM bM cM sum
  rw [low, lead, high, add_zero, add_zero] at eq
  exact eq

/-- The pure current equation on three private fitted legs, in its literal
first-pulse/current-Y form. -/
theorem Guard.tied_mixed_pulse_current_private {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offa : ¬h ∣ a) (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    (X (m+R-b) b - X a (m+R-a)) * Guard.layer Y m s c +
    (X (m+R-c) c - X b (m+R-b)) * Guard.layer Y m s a +
    (X (m+R-a) a - X c (m+R-c)) * Guard.layer Y m s b = 0 := by
  have eq := G.tied_mixed_current_three_private pol pulse F Rbox sbox hp aM bM cM sum offa offb offc
  rwa [tied_mixed_term_current] at eq

/-- With two private legs the leading-X term is exactly the old active
coefficient times the two genuine higher-Y values. -/
theorem Guard.tied_mixed_leading_two_private {X Y : ℕ → ℕ → HField}
    {m p h R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (hp : h ∣ p) (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    TiedMixedTerm X Y m (R+s) a b c 0 =
      -(X a (m-a) * (Guard.layer Y m (R+s) b + Guard.layer Y m (R+s) c)) := by
  have zb := G.tied_old_off_grid hp offb
  have zc := G.tied_old_off_grid hp offc
  have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
  simp only [TiedMixedTerm, Nat.add_zero, Nat.sub_zero, zb, zc, zb', zc', G.skX (m-a) a]
  ring

/-- On two private legs, the exact current-grade obstruction consists of
the true old-X/higher-Y term and the explicitly displayed earlier-grid-Y
history.  No component-selection conclusion is drawn from this alone. -/
theorem Guard.tied_mixed_one_grid_two_private {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    TiedMixedTerm X Y m (R+s) a b c R +
      TiedMixedTerm X Y m (R+s) a b c 0 +
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
          Guard.layer Y m (R+s-(R+1+v)) a) = 0 := by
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
  have high : (∑ v ∈ range s, TiedMixedTerm X Y m (R+s) a b c (R+1+v)) =
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
          Guard.layer Y m (R+s-(R+1+v)) a) := by
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    have earlier : R+s-(R+1+v) < s := by omega
    have zb := F.private_earlier_layer sbox earlier offb
    have zc := F.private_earlier_layer sbox earlier offc
    simp only [TiedMixedTerm, zb, zc, mul_zero, zero_add, add_zero]
  have eq := G.tied_mixed_grade_exact pol aM bM cM sum
  rw [low, high] at eq
  exact eq

/-- The exact one-grid/two-private current equation after the first-pulse
and strict-earlier-grid reductions.  The old-X/higher-Y term and the
earlier-grid-Y sum are retained as the remaining obligations. -/
theorem Guard.tied_mixed_obstruction {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    TiedMixedTerm X Y m (R+s) a b c R -
      X a (m-a) * (Guard.layer Y m (R+s) b + Guard.layer Y m (R+s) c) +
      (∑ v ∈ range s,
        (X (m+(R+1+v)-c) c - X b (m+(R+1+v)-b)) *
          Guard.layer Y m (R+s-(R+1+v)) a) = 0 := by
  have eq := G.tied_mixed_one_grid_two_private pol pulse F Rbox sbox aM bM cM sum offb offc
  rw [G.tied_mixed_leading_two_private hp offb offc] at eq
  linear_combination eq

/-- The grid-age restart exit supplies an actual two-private failure and
the genuine proper private p-step on the same carrier. -/
theorem Carrier.tied_divisible_restart_private_exit
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) :
    (∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c,
      i+j = S.m+s ∧ S.Y i j ≠ 0 ∧ ¬h ∣ i ∧ ¬h ∣ j) ∧
    ∀ I, I+p ≤ S.m+s → ¬h ∣ I →
      0 < I ∧ 0 < S.m+s-(I+p) ∧
      (¬h ∣ I ∧ ¬h ∣ S.m+s-I) ∧
      (¬h ∣ I+p ∧ ¬h ∣ S.m+s-(I+p)) ∧
      S.Y I (S.m+s-I) = S.Y (I+p) (S.m+s-(I+p)) := by
  refine ⟨F.two_private_of_divisible (D.h_p.trans D.guard.p_dvd) hs, ?_⟩
  intro I fit off
  exact Carrier.tied_divisible_failure_proper_from_higher_size S D F hs ct fit off

/-- At the actual first divisible Y failure, the earlier-Y-zero band used by
the physical comparison comes from its strict earlier grid and `eta<h`. -/
theorem Carrier.tied_divisible_failure_private_step
    {d p q h t d' R s x I : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (x0 : 0 < x) (xI : x < I) (Im : I ≤ S.m)
    (third_fit : S.m+s+x-I ≤ S.m+S.c)
    (active : S.X (S.m-x) x ≠ 0) (privateI : ¬h ∣ I) :
    (¬h ∣ I ∧ ¬h ∣ S.m+s-I) ∧
    (¬h ∣ I-x ∧ ¬h ∣ S.m+s+x-I) ∧
    S.Y I (S.m+s-I) = S.Y (I-x) (S.m+s+x-I) := by
  have silent := F.earlier_zero (D.h_p.trans D.guard.p_dvd) D.short
  exact D.guard.tied_divisible_private_physical S.polarized D.pulse silent F.positive
    (by have := F.total_fit; have := D.pulse_fit; omega) F.total_fit
    D.h_p hs D.support x0 xI Im third_fit active privateI

end SkewExistenceAyb.Induction
