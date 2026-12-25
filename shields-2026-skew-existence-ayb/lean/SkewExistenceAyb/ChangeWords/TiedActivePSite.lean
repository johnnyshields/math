/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedCompanionZeroPrice

/-! Actual adjacent higher-age tests at the old-active p-site. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- At the first divisible age the physical coefficient at the mixed total
has exactly three chronological parts: old X/higher Y, pulse/current Y,
and higher X/leading Y. -/
theorem Guard.tied_three_chronological_terms {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (hp : h ∣ p) (sh : s ≤ h) (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s)) :
    TiedMixedTerm X Y m (R+s) a b c R + TiedMixedTerm X Y m (R+s) a b c 0 +
      TiedMixedTerm X Y m (R+s) a b c (R+s) = 0 := by
  have exacteq := G.tied_mixed_grade_exact pol aM bM cM sum
  have split := tied_companion_history_split (X := X) (Y := Y) (m := m) (R := R)
    (s := s) (a := a) (b := b) (c := c) F.positive
  have before := G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox aM bM cM
  rw [before] at split
  unfold TiedMixedResidual at split
  linear_combination exacteq-split

/-- Periodic leading values are compared only at actual proper physical
sites, not at an extrapolated axis. -/
theorem Profile.tied_leading_forward_lift {Y : ℕ → ℕ → HField}
    {m p q t d u k : ℕ} {W : ℤ → HField}
    (P : Profile Y m m p q t d W) (u0 : 0 < u) (fit : u+k*p < m) :
    Guard.layer Y m 0 (u+k*p) = Guard.layer Y m 0 u := by
  have diag (z : ℕ) (z0 : 0 < z) (zm : z < m) : Guard.layer Y m 0 z = W z := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag z z0 zm]
  rw [diag _ (by omega) fit, diag _ u0 (by omega)]
  have eq := P.per.int_mul (k : ℤ) (u : ℤ)
  push_cast at eq ⊢
  exact eq

/-- All six exponents in an adjacent active-p comparison are actual proper
box entries.  The last mate is the preceding higher-Y probe. -/
theorem tied_active_p_adjacent_fit {m p U t k : ℕ}
    (p0 : 0 < p) (t0 : 0 < t) (room : U+t < p) (block : (k+2)*p ≤ m) :
    let a := m-p
    let b := U+t+(k+1)*p
    let c := m-(t+k*p)
    0 < a ∧ a < m+U ∧ 0 < m+U-a ∧ m+U-a ≤ m ∧
    0 < b ∧ b < m+U ∧ 0 < m+U-b ∧ m+U-b ≤ m ∧
    0 < c ∧ c < m+U ∧ 0 < m+U-c ∧ m+U-c ≤ m ∧
    a+b+c = m+m+U := by
  have e : (k+2)*p = (k+1)*p+p := by ring
  have e' : (k+2)*p = k*p+2*p := by ring
  have km : t+k*p < m := by nlinarith
  have bm : U+t+(k+1)*p < m := by nlinarith
  have prev : U+t+k*p < m := by nlinarith
  dsimp only
  omega

/-- Exact adjacent higher-age equation at the active old p-site.  The
pulse/current term and the two high-X/leading-Y endpoint terms are the
actual fitted coefficients; no higher-age p-period is assumed. -/
theorem Guard.tied_active_p_adjacent_equation
    {X Y : ℕ → ℕ → HField} {m p q h t d M R s k : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (hp : h ∣ p) (sh : s ≤ h) (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (t0 : 0 < t) (room : R+s+t < p) (block : (k+2)*p ≤ m)
    (active : X (m-p) p ≠ 0) :
    let U := R+s
    let b := U+t+(k+1)*p
    let c := m-(t+k*p)
    X (m-p) p *
      (Guard.layer Y m U b-Guard.layer Y m U (U+t+k*p)) =
    TiedMixedTerm X Y m U (m-p) b c R +
      (X (m+U-b) b-X (m-p) (m+U-(m-p))) * Guard.layer Y m 0 (m-t) +
      (X (m+U-(m-p)) (m-p)-X c (m+U-c)) * Guard.layer Y m 0 (U+t) := by
  have p0 : 0 < p := by have := G.room; omega
  let U := R+s
  let b := U+t+(k+1)*p
  let c := m-(t+k*p)
  let a := m-p
  have e : (k+2)*p = (k+1)*p+p := by ring
  have em : (k+2)*p = k*p+2*p := by ring
  have room' : U+t < p := by dsimp [U]; exact room
  have bpos : 0 < b := by dsimp [b]; omega
  have bm : b < m := by dsimp [b]; nlinarith [e, room']
  have tfit : t+k*p < m := by nlinarith [em, room']
  have cpos : 0 < c := by dsimp [c]; omega
  have cm : c < m := by dsimp [c]; omega
  have ufit : U+t < m := by omega
  have am : a ≤ m := by dsimp [a]; have := G.three; omega
  have aM : a ≤ M := by omega
  have bM : b ≤ M := by omega
  have cM : c ≤ M := by omega
  have total : a+b+c = m+m+U := by dsimp [a, b, c, U]; omega
  have no_t : ¬p ∣ t := by
    intro div
    have bound := Nat.le_of_dvd t0 div
    omega
  have no_u : ¬p ∣ U+t := by
    intro div
    have bound := Nat.le_of_dvd (show 0 < U+t by omega) div
    omega
  have no_b : ¬p ∣ b := by
    intro div
    have d := Nat.dvd_sub div (dvd_mul_left p (k+1))
    apply no_u
    have eq : b-(k+1)*p = U+t := by dsimp [b]; omega
    exact eq ▸ d
  have no_c : ¬p ∣ c := by
    intro div
    have d := Nat.dvd_sub G.p_dvd div
    have dc : m-c = t+k*p := by dsimp [c]; omega
    rw [dc] at d
    have d' := Nat.dvd_sub d (dvd_mul_left p k)
    apply no_t
    simpa using d'
  have zb : X b (m-b) = 0 := G.tied_old_off_grid (dvd_refl p) no_b
  have zc : X c (m-c) = 0 := G.tied_old_off_grid (dvd_refl p) no_c
  have ya : Guard.layer Y m 0 a = 0 := by
    apply (G.active_guard 0 (by simp) a am).1
    simpa [a, Nat.sub_sub_self (show p ≤ m by have := G.three; omega)] using active
  have yc : Guard.layer Y m 0 c = Guard.layer Y m 0 (m-t) := by
    have v := P.tied_arbitrary_probe_leading (u := t) (k := k) t0 tfit
    have ec : c = m-t-k*p := by dsimp [c]; omega
    simpa [ec] using v
  have yb : Guard.layer Y m 0 b = Guard.layer Y m 0 (U+t) := by
    have v := P.tied_leading_forward_lift (u := U+t) (k := k+1) (by omega) (by simpa [b] using bm)
    simpa [b] using v
  have h0 : TiedMixedTerm X Y m U a b c 0 =
      -(X (m-p) p * (Guard.layer Y m U b-Guard.layer Y m U (U+t+k*p))) := by
    have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
    have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
    have ac : m-a = p := by dsimp [a]; have := G.three; omega
    have cfit : c ≤ m+U := by omega
    have cidx : m+U-c = U+t+k*p := by dsimp [c]; omega
    unfold TiedMixedTerm
    simp only [Nat.sub_zero, zb, zc, zb', zc', sub_self, zero_mul, add_zero, ac]
    rw [G.layer_skew (s := U) (c := c) cfit, cidx]
    dsimp [a]
    rw [G.skX p (m-p)]
    ring
  have high : TiedMixedTerm X Y m U a b c U =
      (X (m+U-b) b-X a (m+U-a))*Guard.layer Y m 0 (m-t) +
      (X (m+U-a) a-X c (m+U-c))*Guard.layer Y m 0 (U+t) := by
    unfold TiedMixedTerm
    simp only [Nat.sub_self, ya, yc, yb, mul_zero, add_zero]
  have tri := G.tied_three_chronological_terms pol pulse F hp sh Rbox sbox aM bM cM (by simpa [U] using total)
  change TiedMixedTerm X Y m U a b c R + TiedMixedTerm X Y m U a b c 0 +
    TiedMixedTerm X Y m U a b c U = 0 at tri
  rw [h0, high] at tri
  dsimp only
  change X (m-p) p * (Guard.layer Y m U b-Guard.layer Y m U (U+t+k*p)) = _
  linear_combination -tri

/-- The exact fitted high-age drive at an adjacent old-p-site test. -/
noncomputable def TiedActivePDrive (X Y : ℕ → ℕ → HField)
    (m p t R s k : ℕ) : HField :=
  let U := R+s
  let b := U+t+(k+1)*p
  let c := m-(t+k*p)
  TiedMixedTerm X Y m U (m-p) b c R +
    (X (m+U-b) b-X (m-p) (m+U-(m-p))) * Guard.layer Y m 0 (m-t) +
    (X (m+U-(m-p)) (m-p)-X c (m+U-c)) * Guard.layer Y m 0 (U+t)

/-- The two available adjacent physical tests identify the exact additional
history needed to make the high-Y second difference vanish. -/
theorem Carrier.tied_active_p_second_difference_exact
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (sh : s ≤ h)
    (room : R+s+t < p) (active : S.X (S.m-p) p ≠ 0) :
    S.X (S.m-p) p * TiedCompanionHighYSecond S p t R s =
      TiedActivePDrive S.X S.Y S.m p t R s 1 -
        TiedActivePDrive S.X S.Y S.m p t R s 0 := by
  have eq0 := D.guard.tied_active_p_adjacent_equation D.profile S.polarized D.pulse F
    D.h_p sh (by have := D.pulse_fit; omega) F.total_fit D.tpos room
    (k := 0) (by have := D.guard.three; omega) active
  have eq1 := D.guard.tied_active_p_adjacent_equation D.profile S.polarized D.pulse F
    D.h_p sh (by have := D.pulse_fit; omega) F.total_fit D.tpos room
    (k := 1) (by have := D.guard.three; omega) active
  change S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t+(0+1)*p) -
        Guard.layer S.Y S.m (R+s) (R+s+t+0*p)) =
    TiedActivePDrive S.X S.Y S.m p t R s 0 at eq0
  change S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t+(1+1)*p) -
        Guard.layer S.Y S.m (R+s) (R+s+t+1*p)) =
    TiedActivePDrive S.X S.Y S.m p t R s 1 at eq1
  simp only [Nat.reduceAdd, zero_mul, add_zero, one_mul] at eq0 eq1
  unfold TiedCompanionHighYSecond
  linear_combination eq1-eq0

/-- The first active-p comparison alone pays the second difference exactly
when the adjacent fitted drive has the same value; no period is assumed. -/
theorem Carrier.tied_active_p_second_difference_iff_drives
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (sh : s ≤ h)
    (room : R+s+t < p) (active : S.X (S.m-p) p ≠ 0) :
    TiedCompanionHighYSecond S p t R s = 0 ↔
      TiedActivePDrive S.X S.Y S.m p t R s 1 =
        TiedActivePDrive S.X S.Y S.m p t R s 0 := by
  have eq := Carrier.tied_active_p_second_difference_exact S D F sh room active
  constructor
  · intro zero
    rw [zero, mul_zero] at eq
    exact sub_eq_zero.mp eq.symm
  · intro same
    rw [same, sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_left active

/-- The private companion residue forces the first pulse age off the
h-grid. -/
theorem Carrier.tied_companion_first_pulse_off_grid
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h)
    (companion : h ∣ S.m+(R+s)-(p+r)) : ¬h ∣ R := by
  have p0 : 0 < p := by have := D.guard.room; omega
  have hle : h ≤ p := Nat.le_of_dvd p0 D.h_p
  have m3 := D.guard.three
  have fit : p+r ≤ S.m+(R+s) := by omega
  have residue := (tied_companion_grid_iff (D.h_p.trans D.guard.p_dvd) D.h_p hs fit).1 companion
  intro hR
  have d : (h : ℤ) ∣ (r : ℤ) := by
    have Rdiv : (h : ℤ) ∣ (R : ℤ) := by exact_mod_cast hR
    have diff := dvd_sub Rdiv residue
    simpa using diff
  have hd : h ∣ r := by exact_mod_cast d
  have bound := Nat.le_of_dvd r0 hd
  omega

/-- At the two fitted adjacent active-p tests, the actual pulse/current-Y
terms agree and the two competing leading-Y coefficients vanish.  This
uses the current private Y p-step, not a higher-age Y period. -/
theorem Carrier.tied_active_p_pulse_and_leading_cancel
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    TiedMixedTerm S.X S.Y S.m (R+s) (S.m-p) (R+s+t+2*p) (S.m-(t+p)) R =
      TiedMixedTerm S.X S.Y S.m (R+s) (S.m-p) (R+s+t+p) (S.m-t) R ∧
    Guard.layer S.Y S.m 0 (R+s+t+p) = 0 ∧
      Guard.layer S.Y S.m 0 (R+s+t+2*p) = 0 := by
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have p0 : 0 < p := by have := D.guard.room; omega
  have m3 := D.guard.three
  have R0 := D.pulse.positive
  let U := R+s
  let a := S.m-p
  let b : ℕ → ℕ := fun k => U+t+(k+1)*p
  let c : ℕ → ℕ := fun k => S.m-(t+k*p)
  let A : ℕ → HField := fun z => S.X z (S.m+R-z)
  have fgrid (z : ℕ) (z0 : 0 < z) (zfit : z < S.m+R) (hz : h ∣ z) :
      A z = f (-((S.m : ℕ) : ℤ)) := by
    dsimp only [A]
    rw [slice z (S.m+R-z) z0 zfit (by omega)]
    apply tied_periodic_eq_of_dvd per
    have d : (h : ℤ) ∣ (S.m : ℤ)-(z : ℤ) :=
      dvd_sub (by exact_mod_cast hm) (by exact_mod_cast hz)
    have e : -((z : ℕ) : ℤ)-(-((S.m : ℕ) : ℤ)) = (S.m : ℤ)-z := by ring
    rwa [e]
  have fpulse : f (-((R : ℕ) : ℤ)) = -f (-((S.m : ℕ) : ℤ)) := by
    have x1 := slice S.m R (by omega) (by omega) (by omega)
    have x2 := slice R S.m R0 (by omega) (by omega)
    rw [← x1, ← x2, S.X_skew R S.m]
  have ac : h ∣ a := Nat.dvd_sub hm D.h_p
  have av : A a = f (-((S.m : ℕ) : ℤ)) := fgrid a (by dsimp [a]; omega) (by dsimp [a]; omega) ac
  have bkfit (k : ℕ) (small : k ≤ 1) : 0 < b k ∧ b k < S.m+R ∧ 0 < c k ∧ c k < S.m+R := by
    have kp : k*p ≤ p := by simpa using Nat.mul_le_mul_right p small
    have e : (k+1)*p = k*p+p := by ring
    have room' : U+t < p := room
    dsimp [b, c]
    omega
  have gridc (k : ℕ) : h ∣ c k := by
    have tkp : h ∣ t+k*p := dvd_add D.h_t (dvd_mul_of_dvd_right D.h_p k)
    exact Nat.dvd_sub hm tkp
  have bv (k : ℕ) (small : k ≤ 1) : A (b k) = f (-((R : ℕ) : ℤ)) := by
    have fit := bkfit k small
    dsimp only [A]
    rw [slice (b k) (S.m+R-b k) fit.1 fit.2.1 (by omega)]
    apply tied_periodic_eq_of_dvd per
    have hd : (h : ℤ) ∣ ((s+t+(k+1)*p : ℕ) : ℤ) := by
      exact_mod_cast dvd_add (dvd_add hs D.h_t) (dvd_mul_of_dvd_right D.h_p (k+1))
    have e : -((b k : ℕ) : ℤ)-(-((R : ℕ) : ℤ)) =
        -(((s+t+(k+1)*p : ℕ) : ℤ)) := by dsimp [b, U]; ring
    rw [e]
    exact dvd_neg.mpr hd
  have offb (k : ℕ) : ¬h ∣ b k := by
    intro div
    have d : h ∣ s+t+(k+1)*p := dvd_add (dvd_add hs D.h_t) (dvd_mul_of_dvd_right D.h_p (k+1))
    have sub := Nat.dvd_sub div d
    apply hR
    have e : b k-(s+t+(k+1)*p) = R := by dsimp [b, U]; omega
    exact e ▸ sub
  have y0 (k : ℕ) : Guard.layer S.Y S.m 0 (b k) = 0 := tied_layer_off_grid D.support (offb k)
  have current (k : ℕ) (small : k ≤ 1) :
      TiedMixedTerm S.X S.Y S.m U a (b k) (c k) R =
        -(2*f (-((S.m : ℕ) : ℤ)) * Guard.layer S.Y S.m s (b k)) := by
    have fit := bkfit k small
    have av' := av
    have cv : A (c k) = f (-((S.m : ℕ) : ℤ)) :=
      fgrid (c k) fit.2.2.1 fit.2.2.2 (gridc k)
    have bval := bv k small
    rw [tied_mixed_term_current]
    have sk (z : ℕ) : S.X (S.m+R-z) z = -A z := by dsimp [A]; exact S.X_skew _ _
    rw [sk (b k), sk a, sk (c k)]
    change (-A (b k)-A a) * Guard.layer S.Y S.m s (c k) +
      (-A (c k)-A (b k)) * Guard.layer S.Y S.m s a +
      (-A a-A (c k)) * Guard.layer S.Y S.m s (b k) = _
    rw [av', cv, bval, fpulse]
    ring
  have off0 := offb 0
  have yfit : b 0+p ≤ S.m+s := by dsimp [b]; omega
  have step := Carrier.tied_divisible_failure_proper_from_higher_size S D F hs ct yfit off0
  have ystep : Guard.layer S.Y S.m s (b 1) = Guard.layer S.Y S.m s (b 0) := by
    have e : b 0+p = b 1 := by dsimp [b]; omega
    have physical : S.Y (b 0) (S.m+s-b 0) = S.Y (b 1) (S.m+s-b 1) := by simpa [e] using step.2.2.2.2
    unfold Guard.layer
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact physical.symm
  have c0 := current 0 (by omega)
  have c1 := current 1 (by omega)
  rw [ystep] at c1
  have eq : TiedMixedTerm S.X S.Y S.m U a (b 1) (c 1) R =
      TiedMixedTerm S.X S.Y S.m U a (b 0) (c 0) R := by rw [c1, c0]
  exact ⟨by simpa [U, a, b, c] using eq, by simpa [U, b] using y0 0,
    by simpa [U, b] using y0 1⟩

/-- After the true pulse/current and competing leading-Y terms cancel, the
two adjacent active-p drives differ only by a real high-X second difference
on the reflected side of the same total. -/
theorem Carrier.tied_active_p_drive_difference_X
    {d p q h t d' R s r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    TiedActivePDrive S.X S.Y S.m p t R s 1 -
        TiedActivePDrive S.X S.Y S.m p t R s 0 =
      Guard.layer S.Y S.m 0 (S.m-t) *
        (S.X (S.m-(t+2*p)) (R+s+t+2*p) -
          S.X (S.m-(t+p)) (R+s+t+p)) := by
  obtain ⟨current, yzero0, yzero1⟩ :=
    Carrier.tied_active_p_pulse_and_leading_cancel S D F hs ct per slice r0 rh room companion
  have Uzero : Guard.layer S.Y S.m 0 (R+s+t) = 0 := by
    have lift := D.profile.tied_leading_forward_lift (u := R+s+t) (k := 1)
      (by have := D.tpos; omega) (by have := D.guard.three; omega)
    simp only [one_mul] at lift
    rw [← lift]
    exact yzero0
  let a := S.m-p
  let c0 := S.m-t
  let c1 := S.m-(t+p)
  let c2 := S.m-(t+2*p)
  let U := R+s
  let b0 := U+t+p
  let b1 := U+t+2*p
  have e0 : S.m+U-b0 = c1 := by dsimp [b0, U, c1]; omega
  have e1 : S.m+U-b1 = c2 := by dsimp [b1, U, c2]; omega
  unfold TiedActivePDrive
  simp only [Nat.reduceAdd, zero_mul, one_mul, add_zero, Uzero, mul_zero, add_zero]
  change
    (TiedMixedTerm S.X S.Y S.m U a b1 c1 R +
       (S.X (S.m+U-b1) b1 - S.X a (S.m+U-a)) * Guard.layer S.Y S.m 0 c0) -
    (TiedMixedTerm S.X S.Y S.m U a b0 c0 R +
       (S.X (S.m+U-b0) b0 - S.X a (S.m+U-a)) * Guard.layer S.Y S.m 0 c0) = _
  change TiedMixedTerm S.X S.Y S.m U a b1 c1 R =
    TiedMixedTerm S.X S.Y S.m U a b0 c0 R at current
  rw [current, e0, e1]
  change _ = Guard.layer S.Y S.m 0 c0 * (S.X c2 b1 - S.X c1 b0)
  ring

/-- At an active old p-site, the entire companion weighted high-X sum is
exactly the difference between the two actual adjacent physical drives. -/
theorem Carrier.tied_active_p_weighted_equals_drive_difference
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    (∑ j ∈ range (p/h),
      (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
       S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
        (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
         Guard.layer S.Y S.m 0 (S.m-t))) =
    TiedActivePDrive S.X S.Y S.m p t R s 1 -
      TiedActivePDrive S.X S.Y S.m p t R s 0 := by
  have balance := Carrier.tied_companion_zero_price_higher_balance S D F hs sh ct per slice
    r0 rh room companion
  have adjacent := Carrier.tied_active_p_second_difference_exact S D F sh room active
  exact balance.trans adjacent

/-- The single further physical comparison needed to pay the active-p
companion weighted sum is equality of the two fitted adjacent drives. -/
theorem Carrier.tied_active_p_weighted_zero_iff_drives
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    TiedCompanionWeightedHighX S p h t R s r ↔
      TiedActivePDrive S.X S.Y S.m p t R s 1 =
        TiedActivePDrive S.X S.Y S.m p t R s 0 := by
  have eq := Carrier.tied_active_p_weighted_equals_drive_difference S D F hs sh ct per slice
    r0 rh room companion active
  unfold TiedCompanionWeightedHighX
  rw [eq, sub_eq_zero]

/-- The exact unresolved companion mean is one actual high-X p-step on
the reflected probe pair.  The coefficient is the nonzero true leading
anchor, so this is an equivalence, not a sufficient-only condition. -/
theorem Carrier.tied_active_p_weighted_iff_reflected_X_step
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (active : S.X (S.m-p) p ≠ 0) :
    TiedCompanionWeightedHighX S p h t R s r ↔
      S.X (S.m-(t+2*p)) (R+s+t+2*p) =
        S.X (S.m-(t+p)) (R+s+t+p) := by
  have balance := Carrier.tied_active_p_weighted_equals_drive_difference S D F hs sh ct per slice
    r0 rh room companion active
  have drive := Carrier.tied_active_p_drive_difference_X S D F hs ct per slice r0 rh room companion
  unfold TiedCompanionWeightedHighX
  rw [balance, drive, mul_eq_zero]
  have dne : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0 := D.anchor
  simp only [dne, false_or, sub_eq_zero]

/-- The remaining reflected X step uses true private/grid mixed pairs, with
both exponents positive and inside the actual box. -/
theorem Carrier.tied_active_p_reflected_X_pair_fits
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    (0 < S.m-(t+2*p) ∧ 0 < R+s+t+2*p ∧
      S.m-(t+2*p) ≤ S.m+S.c ∧ R+s+t+2*p ≤ S.m+S.c ∧
      h ∣ S.m-(t+2*p) ∧ ¬h ∣ R+s+t+2*p) ∧
    (0 < S.m-(t+p) ∧ 0 < R+s+t+p ∧
      S.m-(t+p) ≤ S.m+S.c ∧ R+s+t+p ≤ S.m+S.c ∧
      h ∣ S.m-(t+p) ∧ ¬h ∣ R+s+t+p) := by
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have m3 := D.guard.three
  have hp0 : 0 < p := by have := D.guard.room; omega
  have hkp (k : ℕ) : h ∣ k*p := dvd_mul_of_dvd_right D.h_p k
  have offtotal (k : ℕ) : ¬h ∣ R+s+t+k*p := by
    intro hd
    have d := Nat.dvd_sub hd (dvd_add (dvd_add hs D.h_t) (hkp k))
    apply hR
    have e : R+s+t+k*p-(s+t+k*p) = R := by omega
    exact e ▸ d
  have grid1 : h ∣ S.m-(t+p) := Nat.dvd_sub hm (dvd_add D.h_t D.h_p)
  have grid2 : h ∣ S.m-(t+2*p) := Nat.dvd_sub hm (dvd_add D.h_t (hkp 2))
  exact ⟨⟨by omega, by omega, by omega, by omega, grid2, offtotal 2⟩,
    ⟨by omega, by omega, by omega, by omega, grid1, by simpa only [one_mul] using offtotal 1⟩⟩

/-- The manuscript's higher-data sizes supply the real probe room for the
two adjacent tests; the remaining drive equality is still not assumed. -/
theorem Carrier.tied_active_p_second_difference_of_higher_size
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (sh : s ≤ h)
    (ct : S.c < t) (hq : h ∣ q) (q0 : 0 < q) (active : S.X (S.m-p) p ≠ 0) :
    S.X (S.m-p) p * TiedCompanionHighYSecond S p t R s =
      TiedActivePDrive S.X S.Y S.m p t R s 1 -
        TiedActivePDrive S.X S.Y S.m p t R s 0 := by
  have room := Carrier.tied_companion_probe_room S D ct sh hq q0
  exact Carrier.tied_active_p_second_difference_exact S D F sh room active

/-- The next adjacent test is genuinely unavailable at `m=3p`, where its
Y read is a true zero tail and its probe exponent lies beyond the span.
For `m≥4p` the actual fourth probe fits and its own physical equation holds. -/
theorem Carrier.tied_active_p_next_probe_cases
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (room : R+s+t < p) (active : S.X (S.m-p) p ≠ 0) :
    (S.m = 3*p ∧ S.m+S.c < R+s+t+3*p ∧
      Guard.layer S.Y S.m (R+s) (R+s+t+3*p) = 0) ∨
    (4*p ≤ S.m ∧ 0 < R+s+t+3*p ∧ R+s+t+3*p < S.m ∧
      S.X (S.m-p) p *
        (Guard.layer S.Y S.m (R+s) (R+s+t+3*p) -
          Guard.layer S.Y S.m (R+s) (R+s+t+2*p)) =
        TiedActivePDrive S.X S.Y S.m p t R s 2) := by
  have hs_bound := Nat.le_of_dvd F.positive hs
  have se : s = h := by omega
  have Ularge : S.c < R+s := by have := D.short; have := D.pulse_fit; omega
  have geometry := D.guard.tied_fourth_higher_probe_geometry D.tpos room
  rcases geometry with ⟨meq, beyond, zero⟩ | ⟨four, positive, proper, mate⟩
  · left
    exact ⟨meq, by omega, zero⟩
  · right
    have lt : R+s+t+3*p < S.m := by omega
    have eq := D.guard.tied_active_p_adjacent_equation D.profile S.polarized D.pulse F
      D.h_p sh (by have := D.pulse_fit; omega) F.total_fit D.tpos room
      (k := 2) (by omega) active
    refine ⟨four, positive, lt, ?_⟩
    change S.X (S.m-p) p *
      (Guard.layer S.Y S.m (R+s) (R+s+t+(2+1)*p) -
        Guard.layer S.Y S.m (R+s) (R+s+t+2*p)) =
      TiedActivePDrive S.X S.Y S.m p t R s 2 at eq
    simpa only [show 2+1 = 3 by norm_num] using eq

end SkewExistenceAyb.Induction
