/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedDivisibleMixed

/-! The real high-X-grade short drift at the first divisible Y failure. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- Any truly inactive old leg gives the short first-divisible mixed
equation; it need not lie in the first inactive window. -/
theorem Guard.tied_short_mixed_of_old_zero {X Y : ℕ → ℕ → HField}
    {m p h M R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (sh : s ≤ h)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : a+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) (old : X a (m-a) = 0) :
    TiedMixedTerm X Y m (R+s) a b c R +
      (X (m+(R+s)-c) c - X b (m+(R+s)-b)) * Guard.layer Y m 0 a = 0 := by
  have eq := G.tied_mixed_obstruction pol pulse F Rbox sbox hp aM bM cM sum offb offc
  rw [old, zero_mul, sub_zero, G.tied_first_divisible_earlier_history F hp sbox sh] at eq
  exact eq

/-- Exact short drift at X age `R+s` from the two real leading Y probes.
The pulse/current-Y terms are retained as their actual difference. -/
theorem Guard.tied_high_X_probe_drift {X Y : ℕ → ℕ → HField}
    {m p q h t d M R s b c : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (sh : s ≤ h)
    (t0 : 0 < t) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (bM : b+p ≤ M) (cM : c ≤ M) (sum : (m-t)+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c)
    (_b0 : 0 < b) (_proper : b+p < m+(R+s))
    (_mate1 : m+(R+s)-b ≤ M) (_mate2 : m+(R+s)-(b+p) ≤ M) :
    Guard.layer Y m 0 (m-t) *
      (X (b+p) (m+(R+s)-(b+p)) - X b (m+(R+s)-b)) =
    TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R -
      TiedMixedTerm X Y m (R+s) (m-t) b c R := by
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  have fit : t+p < m := by have := G.three; omega
  have offbp : ¬h ∣ b+p := by
    intro div
    have diff := Nat.dvd_sub div hp
    apply offb
    simpa using diff
  have old1 : X (m-t) (m-(m-t)) = 0 := by
    simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega)
  have old2 : X (m-t-p) (m-(m-t-p)) = 0 := by
    simpa using G.tied_probe_old_zero t0 tp (i := 1) (by simpa using fit.le)
  have C2 : Guard.layer Y m 0 (m-t-p) = Guard.layer Y m 0 (m-t) := by
    simpa using P.tied_probe_leading t0 (i := 1) (by simpa using fit)
  have eq1 := G.tied_short_mixed_of_old_zero pol pulse F Rbox sbox hp sh
    (a := m-t) (b := b) (c := c) (by omega) (by omega) cM sum offb offc old1
  have eq2 := G.tied_short_mixed_of_old_zero pol pulse F Rbox sbox hp sh
    (a := m-t-p) (b := b+p) (c := c) (by omega) bM cM
    (by omega) offbp offc old2
  rw [C2] at eq2
  linear_combination -eq2 + eq1

/-- If the two actual current pulse/Y terms coincide, the short drift gives
the real proper X-age `R+s` p-step at those fitted sites. -/
theorem Guard.tied_high_X_p_step_of_current_comparison {X Y : ℕ → ℕ → HField}
    {m p q h t d M R s b c : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (sh : s ≤ h)
    (t0 : 0 < t) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (bM : b+p ≤ M) (cM : c ≤ M) (sum : (m-t)+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c)
    (b0 : 0 < b) (proper : b+p < m+(R+s))
    (mate1 : m+(R+s)-b ≤ M) (mate2 : m+(R+s)-(b+p) ≤ M)
    (current : TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R =
      TiedMixedTerm X Y m (R+s) (m-t) b c R) :
    X (b+p) (m+(R+s)-(b+p)) = X b (m+(R+s)-b) := by
  have drift := G.tied_high_X_probe_drift P pol pulse F Rbox sbox hp sh t0 anchor
    bM cM sum offb offc b0 proper mate1 mate2
  rw [current, sub_self] at drift
  exact sub_eq_zero.mp ((mul_eq_zero.mp drift).resolve_left anchor)

/-- An integer-periodic function agrees at arguments differing by an actual
multiple of its period. -/
theorem tied_periodic_eq_of_dvd {f : ℤ → HField} {h : ℕ} (per : Function.Periodic f h)
    {z z' : ℤ} (div : (h : ℤ) ∣ z-z') : f z = f z' := by
  obtain ⟨k, hk⟩ := div
  have p := per.int_mul k z'
  have eq : z'+k*(h : ℤ) = z := by nlinarith [hk]
  push_cast at p
  rwa [eq] at p

/-- On a fully fitted pair of inactive leading probes, the actual first
pulse profile and the already-proved private current-Y p-step make the
two pulse/current contributions equal.  This is a comparison of X at
age `R`, not an assumed profile for X at `R+s`. -/
theorem Carrier.tied_high_X_current_comparison
    {d p q h t d' R s b c : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (sum : (S.m-t)+b+c = S.m+S.m+(R+s))
    (b0 : 0 < b) (bpulse : b+p < S.m+R)
    (c0 : 0 < c) (cpulse : c < S.m+R)
    (ystep_fit : b+p ≤ S.m+s) (offb : ¬h ∣ b) :
    TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t-p) (b+p) c R =
      TiedMixedTerm S.X S.Y S.m (R+s) (S.m-t) b c R := by
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have m3 := D.guard.three
  have fit : t+p < S.m := by omega
  have R0 := D.pulse.positive
  let A : ℕ → HField := fun z => S.X z (S.m+R-z)
  have a1 : 0 < S.m-t := by omega
  have a2 : 0 < S.m-t-p := by omega
  have ap1 : S.m-t < S.m+R := by omega
  have ap2 : S.m-t-p < S.m+R := by omega
  have bfit : b < S.m+R := by omega
  have bref0 : 0 < S.m+R-b := by omega
  have bref : S.m+R-b < S.m+R := by omega
  have vals (z : ℕ) (z0 : 0 < z) (zT : z < S.m+R) :
      A z = f (-((z : ℕ) : ℤ)) := by
    dsimp only [A]
    exact slice z (S.m+R-z) z0 zT (by omega)
  have aeq : A (S.m-t-p) = A (S.m-t) := by
    rw [vals _ a2 ap2, vals _ a1 ap1]
    apply tied_periodic_eq_of_dvd per
    have e : -(((S.m-t-p : ℕ) : ℤ)) - (-(((S.m-t : ℕ) : ℤ))) = (p : ℤ) := by omega
    rw [e]
    exact_mod_cast D.h_p
  have beq : A (b+p) = A b := by
    rw [vals _ (by omega) bpulse, vals _ b0 bfit]
    apply tied_periodic_eq_of_dvd per
    have e : -(((b+p : ℕ) : ℤ)) - (-((b : ℕ) : ℤ)) = -((p : ℕ) : ℤ) := by omega
    rw [e]
    exact dvd_neg.mpr (by exact_mod_cast D.h_p)
  have ceq : A c = -A b := by
    have fceq : f (-((c : ℕ) : ℤ)) = f (-(((S.m+R-b : ℕ) : ℤ))) := by
      apply tied_periodic_eq_of_dvd per
      have e : -((c : ℕ) : ℤ) - (-(((S.m+R-b : ℕ) : ℤ))) = -(((s+t : ℕ) : ℤ)) := by omega
      rw [e]
      exact dvd_neg.mpr (by exact_mod_cast dvd_add hs D.h_t)
    have ref := vals (S.m+R-b) bref0 bref
    have sk : A (S.m+R-b) = -A b := by
      dsimp only [A]
      rw [show S.m+R-(S.m+R-b) = b by omega, S.X_skew]
    rw [vals c c0 cpulse, fceq, ← ref, sk]
  have Ystep := Carrier.tied_divisible_failure_proper_from_higher_size S D F hs ct ystep_fit offb
  have ystep : Guard.layer S.Y S.m s (b+p) = Guard.layer S.Y S.m s b := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact Ystep.2.2.2.2.symm
  rw [tied_mixed_term_current, tied_mixed_term_current]
  have sk (z : ℕ) : S.X (S.m+R-z) z = -A z := by
    dsimp only [A]
    exact S.X_skew _ _
  rw [sk (b+p), sk (S.m-t-p), sk c, sk b, sk (S.m-t)]
  change
    (-A (b+p)-A (S.m-t-p)) * Guard.layer S.Y S.m s c +
      (-A c-A (b+p)) * Guard.layer S.Y S.m s (S.m-t-p) +
      (-A (S.m-t-p)-A c) * Guard.layer S.Y S.m s (b+p) =
    (-A b-A (S.m-t)) * Guard.layer S.Y S.m s c +
      (-A c-A b) * Guard.layer S.Y S.m s (S.m-t) +
      (-A (S.m-t)-A c) * Guard.layer S.Y S.m s b
  rw [beq, aeq, ceq, ystep]
  ring

/-- The resulting physical `p`-step of the higher X grade on the fully
fitted two-private probe placement. -/
theorem Carrier.tied_high_X_p_step_from_pulse
    {d p q h t d' R s b c : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (bM : b+p ≤ S.m+S.c) (cM : c ≤ S.m+S.c)
    (sum : (S.m-t)+b+c = S.m+S.m+(R+s))
    (b0 : 0 < b) (bpulse : b+p < S.m+R) (c0 : 0 < c) (cpulse : c < S.m+R)
    (ystep_fit : b+p ≤ S.m+s) (offb : ¬h ∣ b) (offc : ¬h ∣ c)
    (proper : b+p < S.m+(R+s))
    (mate1 : S.m+(R+s)-b ≤ S.m+S.c) (mate2 : S.m+(R+s)-(b+p) ≤ S.m+S.c) :
    S.X (b+p) (S.m+(R+s)-(b+p)) = S.X b (S.m+(R+s)-b) := by
  have current := Carrier.tied_high_X_current_comparison S D F hs ct per slice sum
    b0 bpulse c0 cpulse ystep_fit offb
  exact D.guard.tied_high_X_p_step_of_current_comparison D.profile S.polarized D.pulse F
    (by have := D.pulse_fit; omega) F.total_fit D.h_p sh D.tpos D.anchor
    bM cM sum offb offc b0 proper mate1 mate2 current

/-- The manuscript-sized full interior block has the genuine high-X p-step.
The second omitted residue is checked at the actual third exponent, not
filled in by a cyclic convention. -/
theorem Carrier.tied_high_X_p_step_interior_block
    {d p q h t d' R s b : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (low : p ≤ b) (high : b < 2*p) (offb : ¬h ∣ b)
    (offthird : ¬h ∣ S.m+R+s+t-b) :
    S.X (b+p) (S.m+(R+s)-(b+p)) = S.X b (S.m+(R+s)-b) := by
  have p0 : 0 < p := by have := D.guard.room; omega
  have hp : h ≤ t := Nat.le_of_dvd D.tpos D.h_t
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have m3 := D.guard.three
  have sC : s ≤ S.c := by have := F.total_fit; omega
  have R0 := D.pulse.positive
  have Rc := D.pulse_fit
  let c := S.m+R+s+t-b
  have bc : b+c = S.m+R+s+t := by dsimp [c]; omega
  have c0 : 0 < c := by dsimp [c]; omega
  have cpulse : c < S.m+R := by dsimp [c]; omega
  have sum : (S.m-t)+b+c = S.m+S.m+(R+s) := by omega
  have bM : b+p ≤ S.m+S.c := by omega
  have cM : c ≤ S.m+S.c := by omega
  have b0 : 0 < b := by omega
  have bpulse : b+p < S.m+R := by omega
  have yfit : b+p ≤ S.m+s := by omega
  have proper : b+p < S.m+(R+s) := by omega
  have mate1 : S.m+(R+s)-b ≤ S.m+S.c := by omega
  have mate2 : S.m+(R+s)-(b+p) ≤ S.m+S.c := by omega
  exact Carrier.tied_high_X_p_step_from_pulse S D F hs sh ct per slice bM cM sum
    b0 bpulse c0 cpulse yfit offb (by simpa [c] using offthird) proper mate1 mate2

/-- The same interior step can consume the actual whole-layer pulse
completion rather than an independently postulated physical slice. -/
theorem Carrier.tied_high_X_p_step_of_whole_layer
    {d p q h t d' R s b : ℕ} [NeZero d] {W : ℤ → HField}
    (S : Carrier HField d) (H0 : S.H = 0) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x)
    (low : p ≤ b) (high : b < 2*p) (offb : ¬h ∣ b)
    (offthird : ¬h ∣ S.m+R+s+t-b) :
    S.X (b+p) (S.m+(R+s)-(b+p)) = S.X b (S.m+(R+s)-b) := by
  obtain ⟨f, per, slice⟩ := Carrier.tied_slice_of_whole_layer S H0 R0 Rc lower value period
  exact Carrier.tied_high_X_p_step_interior_block S D F hs sh ct per slice low high offb offthird

/-- At the true inactive endpoint `a=m`, the remaining age-zero history
is killed by the literal leading Y axis.  No cycle or endpoint completion
is introduced. -/
theorem Guard.tied_terminal_inactive_first_divisible
    {X Y : ℕ → ℕ → HField} {m p h M R s b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (Rbox : m+R ≤ M) (sbox : m+s ≤ M) (hp : h ∣ p) (sh : s ≤ h)
    (mM : m ≤ M) (bM : b ≤ M) (cM : c ≤ M) (sum : m+b+c = m+m+(R+s))
    (offb : ¬h ∣ b) (offc : ¬h ∣ c) :
    TiedMixedTerm X Y m (R+s) m b c R = 0 := by
  have p0 : 0 < p := by have := G.room; omega
  have three := G.three
  have eq := G.tied_mixed_inactive_first_divisible pol pulse F Rbox sbox hp sh
    (a := m) mM bM cM sum offb offc le_rfl (by omega)
  have axis : Guard.layer Y m 0 m = 0 := G.layer_rows (by right; omega)
  rw [axis, mul_zero, add_zero] at eq
  exact eq

/-- The natural first representative of a private h-class has a genuinely
too-short wrap at every positive inactive grid shift.  The missing partner
is a zero row, not an actual positive exponent that may be completed. -/
theorem Guard.tied_first_class_wrap_is_zero_row {X Y : ℕ → ℕ → HField}
    {m p h R s a b c : ℕ} (G : Guard X Y m m 1 p)
    (hp : h ∣ p) (ha : h ∣ a) (am : a < m) (small : b < h)
    (sum : a+b+c = m+m+(R+s)) :
    m+(R+s) < c ∧ X (m+(R+s)-c) c = 0 := by
  have hx : h ∣ m-a := Nat.dvd_sub (hp.trans G.p_dvd) ha
  have hx0 : 0 < m-a := by omega
  have hxbound := Nat.le_of_dvd hx0 hx
  have beyond : m+(R+s) < c := by omega
  refine ⟨beyond, ?_⟩
  rw [Nat.sub_eq_zero_of_le beyond.le, G.rowX]

/-- The leading-probe placement for the smallest private representative is
outside the true box under the manuscript's `c<t` and `s=h` size range.
An alternative fitted comparison or sum-only correction is needed there. -/
theorem tied_first_class_probe_beyond_box {m span R h t b : ℕ}
    (ct : span < t) (small : b < h) :
    m+span < m+R+h+t-b := by
  omega

/-- Exact finite telescoping with no periodicity or cyclic completion. -/
theorem tied_finite_shift_sum (F : ℕ → HField) (L q : ℕ) :
    (∑ j ∈ range L, (F j-F (q+j))) =
      (∑ j ∈ range q, F j) - (∑ j ∈ range q, F (L+j)) := by
  have one : (∑ j ∈ range (L+q), F j) =
      (∑ j ∈ range L, F j) + ∑ j ∈ range q, F (L+j) := by
    rw [sum_range_add]
  have two : (∑ j ∈ range (L+q), F j) =
      (∑ j ∈ range q, F j) + ∑ j ∈ range L, F (q+j) := by
    rw [show L+q = q+L by omega, sum_range_add]
  rw [sum_sub_distrib]
  linear_combination two-one

/-- The short mean of the actual age-zero history is exactly the difference
of two fitted boundary sums.  Every X read in the statement is a genuine
proper pair; no full cyclic list is assumed. -/
theorem tied_zero_age_short_physical_mean {X Y : ℕ → ℕ → HField}
    {m M R s a b0 h q L : ℕ}
    (aq : a+q*h = m)
    (physical : ∀ j < L+q,
      0 < b0+j*h ∧ b0+j*h < m+(R+s) ∧
      b0+j*h ≤ M ∧ m+(R+s)-(b0+j*h) ≤ M) :
    (∀ j < L, a+(b0+(q+j)*h)+(m+(R+s)-(b0+j*h)) = m+m+(R+s)) ∧
    (∑ j ∈ range L,
      TiedEarlierProduct X Y m R s a (b0+(q+j)*h)
        (m+(R+s)-(b0+j*h)) 0) =
    ((∑ j ∈ range q, X (b0+j*h) (m+(R+s)-(b0+j*h))) -
      (∑ j ∈ range q, X (b0+(L+j)*h) (m+(R+s)-(b0+(L+j)*h)))) *
      Guard.layer Y m 0 a := by
  constructor
  · intro j jL
    have fit := physical j (by omega)
    have e : (q+j)*h = q*h+j*h := by ring
    omega
  let f : ℕ → HField := fun j => X (b0+j*h) (m+(R+s)-(b0+j*h))
  have term (j : ℕ) (jL : j < L) :
      TiedEarlierProduct X Y m R s a (b0+(q+j)*h)
        (m+(R+s)-(b0+j*h)) 0 = (f j-f (q+j)) * Guard.layer Y m 0 a := by
    have fit := physical j (by omega)
    have e : m+(R+s)-(m+(R+s)-(b0+j*h)) = b0+j*h := by omega
    simp only [TiedEarlierProduct, Nat.sub_zero, e, f]
  calc
    _ = ∑ j ∈ range L, (f j-f (q+j)) * Guard.layer Y m 0 a := by
      exact sum_congr rfl fun j hj => term j (mem_range.mp hj)
    _ = (∑ j ∈ range L, (f j-f (q+j))) * Guard.layer Y m 0 a := by rw [sum_mul]
    _ = ((∑ j ∈ range q, f j) - ∑ j ∈ range q, f (L+j)) * Guard.layer Y m 0 a := by
      rw [tied_finite_shift_sum]
    _ = _ := rfl

/-- A short mean vanishes once only its `q` *actual* boundary p-steps are
paid.  The interior need not be assigned a cyclic completion. -/
theorem tied_zero_age_short_mean_of_boundary {X Y : ℕ → ℕ → HField}
    {m p M R s a b0 h q L : ℕ}
    (aq : a+q*h = m) (period : L*h = p)
    (physical : ∀ j < L+q,
      0 < b0+j*h ∧ b0+j*h < m+(R+s) ∧
      b0+j*h ≤ M ∧ m+(R+s)-(b0+j*h) ≤ M)
    (boundary : ∀ j < q,
      X (b0+j*h+p) (m+(R+s)-(b0+j*h+p)) =
        X (b0+j*h) (m+(R+s)-(b0+j*h))) :
    (∑ j ∈ range L,
      TiedEarlierProduct X Y m R s a (b0+(q+j)*h)
        (m+(R+s)-(b0+j*h)) 0) = 0 := by
  rw [(tied_zero_age_short_physical_mean aq physical).2]
  have ends : (∑ j ∈ range q, X (b0+j*h) (m+(R+s)-(b0+j*h))) =
      ∑ j ∈ range q, X (b0+(L+j)*h) (m+(R+s)-(b0+(L+j)*h)) := by
    refine sum_congr rfl fun j hj => ?_
    have e : b0+(L+j)*h = b0+j*h+p := by nlinarith [period]
    rw [e]
    exact (boundary j (mem_range.mp hj)).symm
  rw [ends, sub_self, zero_mul]

/-- The boundary p-steps of a fitted short h-class mean are produced from
the actual first pulse and the private current-Y step.  No period of the
higher X grade is assumed. -/
theorem Carrier.tied_zero_age_short_mean_from_pulse
    {d p q h t d' R s a b0 K L : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (aq : a+K*h = S.m) (period : L*h = p)
    (physical : ∀ j < L+K,
      0 < b0+j*h ∧ b0+j*h < S.m+(R+s) ∧
      b0+j*h ≤ S.m+S.c ∧ S.m+(R+s)-(b0+j*h) ≤ S.m+S.c)
    (boundary_fits : ∀ j < K,
      p ≤ b0+j*h ∧ b0+j*h < 2*p ∧ ¬h ∣ b0+j*h ∧
        ¬h ∣ S.m+R+s+t-(b0+j*h)) :
    (∑ j ∈ range L,
      TiedEarlierProduct S.X S.Y S.m R s a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) 0) = 0 := by
  apply tied_zero_age_short_mean_of_boundary aq period physical
  intro j jK
  obtain ⟨low, high, offb, offthird⟩ := boundary_fits j jK
  exact Carrier.tied_high_X_p_step_interior_block S D F hs sh ct per slice low high offb offthird

/-- On genuinely fitted inactive-window triples at the first divisible
age, the true short h-class mean of the pulse/current contribution vanishes.
All required boundary p-steps are derived from the actual earlier pulse. -/
theorem Carrier.tied_inactive_short_current_mean_from_pulse
    {d p q h t d' R s a b0 K L : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (aq : a+K*h = S.m) (period : L*h = p) (window : S.m-p < a)
    (physical : ∀ j < L+K,
      0 < b0+j*h ∧ b0+j*h < S.m+(R+s) ∧
      b0+j*h ≤ S.m+S.c ∧ S.m+(R+s)-(b0+j*h) ≤ S.m+S.c)
    (boundary_fits : ∀ j < K,
      p ≤ b0+j*h ∧ b0+j*h < 2*p ∧ ¬h ∣ b0+j*h ∧
        ¬h ∣ S.m+R+s+t-(b0+j*h))
    (private_legs : ∀ j < L,
      ¬h ∣ b0+(K+j)*h ∧ ¬h ∣ S.m+(R+s)-(b0+j*h)) :
    ∑ j ∈ range L,
      TiedMixedTerm S.X S.Y S.m (R+s) a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) R = 0 := by
  have am : a ≤ S.m := by omega
  have aM : a ≤ S.m+S.c := by omega
  have totals := (tied_zero_age_short_physical_mean (X := S.X) (Y := S.Y) aq physical).1
  have each : ∀ j ∈ range L,
      TiedMixedTerm S.X S.Y S.m (R+s) a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) R +
      TiedEarlierProduct S.X S.Y S.m R s a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) 0 = 0 := by
    intro j hj
    have jL := mem_range.mp hj
    have rightfit := physical (K+j) (by omega)
    have leftfit := physical j (by omega)
    obtain ⟨offb, offc⟩ := private_legs j jL
    have eq := D.guard.tied_mixed_inactive_first_divisible S.polarized D.pulse F
      (by have := D.pulse_fit; omega) F.total_fit D.h_p sh
      aM rightfit.2.2.1 leftfit.2.2.2 (totals j jL) offb offc am window
    simpa only [TiedEarlierProduct, Nat.sub_zero] using eq
  have total : (∑ j ∈ range L,
      (TiedMixedTerm S.X S.Y S.m (R+s) a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) R +
       TiedEarlierProduct S.X S.Y S.m R s a (b0+(K+j)*h)
        (S.m+(R+s)-(b0+j*h)) 0)) = 0 := sum_eq_zero each
  have history := Carrier.tied_zero_age_short_mean_from_pulse S D F hs sh ct per slice aq period
    physical boundary_fits
  rw [sum_add_distrib, history, add_zero] at total
  exact total

/-- The natural private class in the first inactive window has a fully
fitted short mean.  Its only excluded companion residue is checked on the
true physical leg; all boundary steps come from the actual pulse. -/
theorem Carrier.tied_inactive_regular_class_mean
    {d p q h t d' R s a K L r : ℕ} {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (aq : a+K*h = S.m) (period : L*h = p) (KL : K < L)
    (r0 : 0 < r) (rh : r < h)
    (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range L,
      TiedMixedTerm S.X S.Y S.m (R+s) a (p+r+(K+j)*h)
        (S.m+(R+s)-(p+r+j*h)) R = 0 := by
  have h0 : 0 < h := by have := D.short; omega
  have p0 : 0 < p := by have := D.guard.room; omega
  have m3 := D.guard.three
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have Rc := D.pulse_fit
  have sC : s ≤ S.c := by have := F.total_fit; omega
  have R0 := D.pulse.positive
  have Ule : R+s < p := by omega
  have Kp : K*h < p := by
    have le := Nat.mul_lt_mul_of_pos_right KL h0
    omega
  have window : S.m-p < a := by omega
  have off_r : ¬h ∣ r := by
    intro div
    have bound := Nat.le_of_dvd r0 div
    omega
  have off_b (j : ℕ) : ¬h ∣ p+r+j*h := by
    intro div
    have mult : h ∣ p+j*h := dvd_add D.h_p (dvd_mul_left h j)
    have d := Nat.dvd_sub div mult
    apply off_r
    have e : p+r+j*h-(p+j*h) = r := by omega
    exact e ▸ d
  have physical : ∀ j < L+K,
      0 < p+r+j*h ∧ p+r+j*h < S.m+(R+s) ∧
      p+r+j*h ≤ S.m+S.c ∧ S.m+(R+s)-(p+r+j*h) ≤ S.m+S.c := by
    intro j jbound
    have mult := Nat.mul_le_mul_right h (show j+1 ≤ L+K by omega)
    have e : (j+1)*h = j*h+h := by ring
    have e' : (L+K)*h = L*h+K*h := by ring
    have small : p+r+j*h < 3*p := by nlinarith [mult, e, e', period, Kp]
    have atmost : R+s ≤ p+r+j*h := by omega
    exact ⟨by omega, by omega, by omega, by omega⟩
  have off_c (j : ℕ) (jbound : j < L+K) :
      ¬h ∣ S.m+(R+s)-(p+r+j*h) := by
    intro div
    have d := dvd_add div (dvd_mul_left h j)
    have fit := physical j jbound
    have e : S.m+(R+s)-(p+r+j*h)+j*h = S.m+(R+s)-(p+r) := by omega
    exact offcomp (e ▸ d)
  have boundary_fits : ∀ j < K,
      p ≤ p+r+j*h ∧ p+r+j*h < 2*p ∧ ¬h ∣ p+r+j*h ∧
        ¬h ∣ S.m+R+s+t-(p+r+j*h) := by
    intro j jK
    have mult := Nat.mul_le_mul_right h (show j+1 ≤ L by omega)
    have e : (j+1)*h = j*h+h := by ring
    have small : p+r+j*h < 2*p := by nlinarith [mult, e, period]
    have jbound : j < L+K := by omega
    have off := off_c j jbound
    have pfit := physical j jbound
    have offthird : ¬h ∣ S.m+R+s+t-(p+r+j*h) := by
      intro div
      have d := Nat.dvd_sub div D.h_t
      have e : S.m+R+s+t-(p+r+j*h)-t = S.m+(R+s)-(p+r+j*h) := by omega
      exact off (e ▸ d)
    exact ⟨by omega, small, off_b j, offthird⟩
  have private_legs : ∀ j < L,
      ¬h ∣ p+r+(K+j)*h ∧ ¬h ∣ S.m+(R+s)-(p+r+j*h) := by
    intro j jL
    exact ⟨off_b (K+j), off_c j (by omega)⟩
  have result := Carrier.tied_inactive_short_current_mean_from_pulse S D F hs sh ct per slice
    (b0 := p+r) aq period window physical boundary_fits private_legs
  simpa only [Nat.add_assoc] using result

/-- The excluded physical companion residue is exactly the simultaneous
pulse class `r ≡ R (mod h)`, provided the true subtraction fits. -/
theorem tied_companion_grid_iff {m p h R s r : ℕ}
    (hm : h ∣ m) (hp : h ∣ p) (hs : h ∣ s) (fit : p+r ≤ m+(R+s)) :
    h ∣ m+(R+s)-(p+r) ↔ (h : ℤ) ∣ (R : ℤ)-r := by
  have base : (h : ℤ) ∣ (m : ℤ)+(s : ℤ)-(p : ℤ) := by
    exact dvd_sub (dvd_add (by exact_mod_cast hm) (by exact_mod_cast hs)) (by exact_mod_cast hp)
  have e : ((m+(R+s)-(p+r) : ℕ) : ℤ) = (m : ℤ)+s-p+(R : ℤ)-r := by
    rw [Nat.cast_sub fit]
    push_cast
    ring
  constructor
  · intro div
    have div' : (h : ℤ) ∣ ((m+(R+s)-(p+r) : ℕ) : ℤ) := by exact_mod_cast div
    rw [e] at div'
    have out := dvd_sub div' base
    have ident : ((m : ℤ)+s-p+R-r) - (m+s-p) = (R : ℤ)-r := by ring
    rwa [ident] at out
  · intro div
    have out := dvd_add base div
    have ident : ((m : ℤ)+s-p) + (R-r) = (m : ℤ)+s-p+R-r := by ring
    rw [ident, ← e] at out
    exact_mod_cast out

/-- The natural regular private h-class mean, fully assembled from the
actual whole-layer pulse on an inactive grid leg.  All periodic boundary
reads and all physical fits are derived inside the preceding adapters. -/
theorem Carrier.tied_inactive_regular_mean_of_whole_layer
    {d p q h t d' R s a r : ℕ} [NeZero d] {W : ℤ → HField}
    (S : Carrier HField d) (H0 : S.H = 0) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s) (sh : s ≤ h)
    (ct : S.c < t) (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x)
    (am : a ≤ S.m) (window : S.m-p < a) (ha : h ∣ a)
    (r0 : 0 < r) (rh : r < h) (offcomp : ¬h ∣ S.m+(R+s)-(p+r)) :
    ∑ j ∈ range (p/h),
      TiedMixedTerm S.X S.Y S.m (R+s) a (p+r+((S.m-a)/h+j)*h)
        (S.m+(R+s)-(p+r+j*h)) R = 0 := by
  have h0 : 0 < h := by have := D.short; omega
  have hx : h ∣ S.m-a := Nat.dvd_sub (D.h_p.trans D.guard.p_dvd) ha
  have Keq : ((S.m-a)/h)*h = S.m-a := by
    rw [Nat.mul_comm, Nat.mul_div_cancel' hx]
  have Leq : (p/h)*h = p := by
    rw [Nat.mul_comm, Nat.mul_div_cancel' D.h_p]
  have xlt : S.m-a < p := by have := D.guard.three; omega
  have Klt : (S.m-a)/h < p/h := by nlinarith [xlt, Keq, Leq]
  have aq : a+((S.m-a)/h)*h = S.m := by omega
  obtain ⟨f, per, slice⟩ := Carrier.tied_slice_of_whole_layer S H0 R0 Rc lower value period
  exact Carrier.tied_inactive_regular_class_mean S D F hs sh ct per slice
    aq Leq Klt r0 rh offcomp

end SkewExistenceAyb.Induction
