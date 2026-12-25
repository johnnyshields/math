/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedActivePMixedStep

/-! A genuine carrier-row alternative for the active-p mixed test. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- If the two high-X grid legs lie strictly before a real vanished carrier
row, the isolated mixed p-step holds by the actual row zeros, not by the
previously proved scalar equivalence. -/
theorem Carrier.tied_active_p_step_of_actual_row_gap
    {d p q h t d' R s r lag : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r))
    (before_row : S.m-(t+p) < lag)
    (rows : ∀ i < lag, ∀ j ≤ S.m+S.c, S.X i j = 0) :
    S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p) := by
  obtain ⟨⟨a0, b0, aM, bM, ah, bh⟩, ⟨c0, d0, cM, dM, ch, dh⟩⟩ :=
    Carrier.tied_active_p_reflected_X_pair_fits S D hs r0 rh room companion
  have earlier : S.m-(t+2*p) < lag := by omega
  rw [rows _ earlier _ bM, rows _ before_row _ dM]

/-- A real vanished carrier row band through both reflected grid legs is
preserved by the actual finite chain of common changes. -/
theorem Changed.tied_carry_row_gap {X Y X' Y' : ℕ → ℕ → HField}
    (ch : Changed X Y X' Y') {lag N : ℕ}
    (rows : ∀ i < lag, ∀ j ≤ N, X i j = 0) :
    ∀ i < lag, ∀ j ≤ N, X' i j = 0 := by
  intro i il j jN
  have z := ch.rows_zero i N (fun k ki q qN => rows k (by omega) q qN)
  exact z i le_rfl j jN

/-- The two adjacent real drives differ by the physical pulse/current
difference and two distinct leading-Y-weighted high-X differences.  This
records the test's input rather than declaring the scalar balance zero. -/
theorem tied_active_p_drives_difference_exact {X Y : ℕ → ℕ → HField}
    {m p t R s : ℕ} (room : R+s+t < p)
    (three : 3*p ≤ m) :
    TiedActivePDrive X Y m p t R s 1 - TiedActivePDrive X Y m p t R s 0 =
      (TiedMixedTerm X Y m (R+s) (m-p) (R+s+t+2*p) (m-(t+p)) R -
       TiedMixedTerm X Y m (R+s) (m-p) (R+s+t+p) (m-t) R) +
      Guard.layer Y m 0 (m-t) *
        (X (m-(t+2*p)) (R+s+t+2*p) -
          X (m-(t+p)) (R+s+t+p)) +
      Guard.layer Y m 0 (R+s+t) *
        (X (m-t) (R+s+t)-X (m-(t+p)) (R+s+t+p)) := by
  have tfit : t+2*p ≤ m := by omega
  have bfit : R+s+t+2*p ≤ m+(R+s) := by omega
  have e0 : m+(R+s)-(R+s+t+p) = m-(t+p) := by omega
  have e1 : m+(R+s)-(R+s+t+2*p) = m-(t+2*p) := by omega
  have ec0 : m+(R+s)-(m-t) = R+s+t := by omega
  have ec1 : m+(R+s)-(m-(t+p)) = R+s+t+p := by omega
  unfold TiedActivePDrive
  simp only [Nat.reduceAdd, one_mul, zero_mul, add_zero, e0, e1, ec0, ec1]
  ring

/-- The active-p row is genuinely nonzero in the current grid class whenever
the corresponding actual failure probe witnesses it.  This is the exact
additional multiplier needed by a new physical placement; no nonzero
value is inferred from the support gcd alone. -/
theorem Carrier.tied_active_p_current_multiplier_of_witness
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (probe : Guard.layer S.Y S.m s (S.m-p) ≠ 0) :
    (h ∣ S.m-p ∧ h ∣ s+p) ∧ S.Y (S.m-p) (s+p) ≠ 0 := by
  have pm : p ≤ S.m := by have := D.guard.three; omega
  have grid : h ∣ S.m-p := Nat.dvd_sub (D.h_p.trans D.guard.p_dvd) D.h_p
  have mate : h ∣ s+p := dvd_add hs D.h_p
  refine ⟨⟨grid, mate⟩, ?_⟩
  unfold Guard.layer at probe
  rw [ite_eq_left (by omega), show S.m+s-(S.m-p) = s+p by omega] at probe
  exact probe

/-- If the physical current-Y grid-pair at the old p-site vanishes, the
first complementary active-p test has a zero current multiplier. -/
theorem Carrier.tied_active_p_no_current_multiplier
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (zero : S.Y (S.m-p) (s+p) = 0) :
    Guard.layer S.Y S.m s (S.m-p) = 0 := by
  unfold Guard.layer
  rw [ite_eq_left (by have := D.guard.three; omega),
    show S.m+s-(S.m-p) = s+p by have := D.guard.three; omega, zero]

/-- On the first two active-p placements, all three Y factors of the
pulse/current term are actual values.  Their vanishing is a sufficient
local input; it is not obtained by filling the simultaneous grid pair. -/
theorem Carrier.tied_active_p_current_zero_if_three_reads_zero
    {d p t R s : ℕ}
    (S : Carrier HField d)
    (k : ℕ)
    (za : Guard.layer S.Y S.m s (S.m-p) = 0)
    (zb : Guard.layer S.Y S.m s (R+s+t+(k+1)*p) = 0)
    (zc : Guard.layer S.Y S.m s (S.m-(t+k*p)) = 0) :
    TiedMixedTerm S.X S.Y S.m (R+s) (S.m-p)
      (R+s+t+(k+1)*p) (S.m-(t+k*p)) R = 0 := by
  rw [tied_mixed_term_current, za, zb, zc]
  ring

/-- The old X diagonal is supported on the actual p-grid in both axes,
including real axis zeros. -/
theorem Guard.tied_old_X_two_grid {X Y : ℕ → ℕ → HField} {m p i j : ℕ}
    (G : Guard X Y m m 1 p) (total : i+j=m) (ne : X i j ≠ 0) :
    p ∣ i ∧ p ∣ j := by
  have di : p ∣ i := G.supp i (by omega) (by simpa [show j=m-i by omega] using ne)
  have dj : p ∣ j := by rw [show j=m-i by omega]; exact Nat.dvd_sub G.p_dvd di
  exact ⟨di, dj⟩

/-- When the private target exponent lies on neither the zero nor `U`
p-residue, both fresh sources vanish on the true old-X p-grid. -/
theorem Guard.tied_mixed_X_same_order_invariant {X Y : ℕ → ℕ → HField}
    {m p U i j : ℕ} (G : Guard X Y m m 1 p) (U0 : 0 < U)
    (total : i+j=m+U) (offi : ¬p ∣ i) (offj : ¬p ∣ j) (θ : HField) :
    substXY (shift θ U) X i j = X i j := by
  have first : (((i-U : ℕ) : HField)) * X (i-U) j = 0 := by
    by_cases fit : U ≤ i
    · have zero : X (i-U) j = 0 := by
        by_contra ne
        have grid := G.tied_old_X_two_grid (i := i-U) (j := j) (by omega) ne
        exact offj grid.2
      rw [zero, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have second : (((j-U : ℕ) : HField)) * X i (j-U) = 0 := by
    by_cases fit : U ≤ j
    · have zero : X i (j-U) = 0 := by
        by_contra ne
        have grid := G.tied_old_X_two_grid (i := i) (j := j-U) (by omega) ne
        exact offi grid.1
      rw [zero, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  rw [substXY_shift_at θ U0 G.belowX total, first, second, add_zero, mul_zero, add_zero]

/-- At the actual companion target, the two first sources of an order-U
common substitution vanish by the old-X p-grid.  The second sources are
retained as physical old X coefficients. -/
theorem Guard.tied_reflected_X_step_shift_price
    {X Y : ℕ → ℕ → HField} {m p h t U : ℕ}
    (G : Guard X Y m m 1 p) (U0 : 0 < U) (ht : h ∣ t) (hp : h ∣ p)
    (offU : ¬h ∣ U) (room : U+t < p) (θ : HField) :
    (substXY (shift θ U) X (m-(t+2*p)) (U+t+2*p) -
      substXY (shift θ U) X (m-(t+p)) (U+t+p)) =
    (X (m-(t+2*p)) (U+t+2*p)-X (m-(t+p)) (U+t+p)) +
      θ * (((t+2*p : ℕ) : HField) * X (m-(t+2*p)) (t+2*p) -
        ((t+p : ℕ) : HField) * X (m-(t+p)) (t+p)) := by
  have three := G.three
  have off1 : ¬h ∣ U+t+p := by
    intro d
    have sub := Nat.dvd_sub d (dvd_add ht hp)
    apply offU
    have e : U+t+p-(t+p) = U := by omega
    exact e ▸ sub
  have off2 : ¬h ∣ U+t+2*p := by
    intro d
    have sub := Nat.dvd_sub d (dvd_add ht (dvd_mul_of_dvd_right hp 2))
    apply offU
    have e : U+t+2*p-(t+2*p) = U := by omega
    exact e ▸ sub
  have first1 : (((m-(t+p)-U : ℕ) : HField)) * X (m-(t+p)-U) (U+t+p) = 0 := by
    by_cases fit : U ≤ m-(t+p)
    · have old : X (m-(t+p)-U) (U+t+p) = 0 := by
        by_contra ne
        have grid := G.tied_old_X_two_grid (i := m-(t+p)-U) (j := U+t+p) (by omega) ne
        exact off1 (hp.trans grid.2)
      rw [old, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have first2 : (((m-(t+2*p)-U : ℕ) : HField)) * X (m-(t+2*p)-U) (U+t+2*p) = 0 := by
    by_cases fit : U ≤ m-(t+2*p)
    · have old : X (m-(t+2*p)-U) (U+t+2*p) = 0 := by
        by_contra ne
        have grid := G.tied_old_X_two_grid (i := m-(t+2*p)-U) (j := U+t+2*p) (by omega) ne
        exact off2 (hp.trans grid.2)
      rw [old, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have x1 := substXY_shift_at θ U0 G.belowX (i := m-(t+p)) (j := U+t+p) (by omega)
  have x2 := substXY_shift_at θ U0 G.belowX (i := m-(t+2*p)) (j := U+t+2*p) (by omega)
  rw [show U+t+p-U = t+p by omega, first1, zero_add] at x1
  rw [show U+t+2*p-U = t+2*p by omega, first2, zero_add] at x2
  linear_combination x2-x1

/-- The two fresh old-X sources are genuine zeros: their second exponents
are the nonzero residues `t` modulo `p`. -/
theorem Guard.tied_reflected_old_sources_zero
    {X Y : ℕ → ℕ → HField} {m p t : ℕ} (G : Guard X Y m m 1 p)
    (t0 : 0 < t) (tp : t < p) :
    X (m-(t+p)) (t+p) = 0 ∧ X (m-(t+2*p)) (t+2*p) = 0 := by
  have off (k : ℕ) : ¬p ∣ t+k*p := by
    intro div
    have sub := Nat.dvd_sub div (dvd_mul_left p k)
    have pt : p ∣ t := by simpa using sub
    have bound := Nat.le_of_dvd t0 pt
    omega
  constructor
  · have h := G.tied_old_off_grid (dvd_refl p) (off 1)
    simp only [one_mul] at h
    rw [G.skX] at h
    exact neg_eq_zero.mp h
  · have h := G.tied_old_off_grid (dvd_refl p) (off 2)
    rw [G.skX] at h
    exact neg_eq_zero.mp h

/-- At the actual companion age, every order-`R+s` common change leaves the
high-X target difference invariant.  The vanishing price follows from
physical old-X support, not from a higher-grade periodicity assumption. -/
theorem Carrier.tied_reflected_X_same_order_invariant
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (θ : HField) :
    (substXY (shift θ (R+s)) S.X (S.m-(t+2*p)) (R+s+t+2*p) -
      substXY (shift θ (R+s)) S.X (S.m-(t+p)) (R+s+t+p)) =
    (S.X (S.m-(t+2*p)) (R+s+t+2*p)-S.X (S.m-(t+p)) (R+s+t+p)) := by
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have offU : ¬h ∣ R+s := by
    intro d
    have sub := Nat.dvd_sub d hs
    apply hR
    simpa using sub
  have U0 : 0 < R+s := by have := D.pulse.positive; omega
  have tlt : t < p := by omega
  obtain ⟨zero1, zero2⟩ := D.guard.tied_reflected_old_sources_zero D.tpos tlt
  have price := D.guard.tied_reflected_X_step_shift_price U0 D.h_t D.h_p offU room θ
  rw [zero1, zero2, mul_zero, mul_zero, sub_zero, mul_zero, add_zero] at price
  exact price

/-- An actual order-`R+s` common change preserves every coefficient through
the current Y failure total and every lower X pulse coefficient. -/
theorem Carrier.tied_high_order_change_preserves_first_failure
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (θ : HField) :
    let U := R+s
    let S' := S.change θ U (by have := D.pulse.positive; omega)
    Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m (s+1) ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
  let U := R+s
  have U0 : 0 < U := by dsimp [U]; have := D.pulse.positive; omega
  let S' := S.change θ U U0
  have ch : Changed S.X S.Y S'.X S'.Y := by
    change Changed S.X S.Y (substXY (shift θ U) S.X) (substXY (shift θ U) S.Y)
    exact Changed.step θ U U0 Changed.refl
  have guard' : Guard S'.X S'.Y S'.m S'.m 1 p := by
    change Guard (substXY (shift θ U) S.X) (substXY (shift θ U) S.Y) S.m S.m 1 p
    exact D.guard.tied_shift θ U0
  have profile' : Profile S'.Y S'.m S'.m p q t d' W := by
    change Profile (substXY (shift θ U) S.Y) S.m S.m p q t d' W
    exact Changed.tied_profile ch D.guard D.profile
  have tm : t ≤ S.m := by
    have := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
    have := D.guard.three
    omega
  obtain ⟨support', anchor'⟩ := Changed.tied_support_anchor ch D.guard tm D.support D.anchor
  have pulse' : TiedFirstXPulse S'.X S'.m (S'.m+S'.c) R := by
    change TiedFirstXPulse (substXY (shift θ U) S.X) S.m (S.m+S.c) R
    exact TiedFirstXPulse.tied_shift_above D.guard D.pulse (by dsimp [U]; have := F.positive; omega) θ
  have ready' : TiedRestartReady S' p q h t d' R W := by
    refine ⟨guard', profile', pulse', ?_, ?_, D.tpos, D.h_t, D.h_p, ?_, ?_⟩
    · simpa only [S', Carrier.change] using D.pulse_fit
    · simpa only [S', Carrier.change] using D.short
    · simpa only [S', Carrier.change] using support'
    · simpa only [S', Carrier.change] using anchor'
  have below : TiedBelowSame S.X S.Y S'.X S'.Y S.m (s+1) := by
    intro i j total
    have strict : i+j < S.m+U := by dsimp [U]; have := D.pulse.positive; omega
    change substXY (shift θ U) S.X i j = S.X i j ∧ substXY (shift θ U) S.Y i j = S.Y i j
    exact ⟨substXY_eq_of_lt θ U0 D.guard.belowX strict,
      substXY_eq_of_lt θ U0 D.guard.belowY strict⟩
  have F' : TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
    change TiedFirstYFailure (substXY (shift θ U) S.Y) S.m (S.m+S.c) h s
    refine ⟨F.positive, F.total_fit, ?_, ?_⟩
    · obtain ⟨i, iM, j, jM, total, ne, off⟩ := F.failure
      refine ⟨i, iM, j, jM, total, ?_, off⟩
      rwa [substXY_eq_of_lt θ U0 D.guard.belowY (by dsimp [U]; have := D.pulse.positive; omega)]
    · intro i iM j jM total ne
      apply F.earlier i iM j jM total
      rwa [substXY_eq_of_lt θ U0 D.guard.belowY (by dsimp [U]; omega)] at ne
  exact ⟨ch, ready', below, F'⟩

/-- The same-order change at the *higher* total preserves the actual
unresolved mixed X difference and every piece of the first-failure data. -/
theorem Carrier.tied_active_p_high_order_normalization_no_help
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (hs : h ∣ s)
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (θ : HField) :
    let S' := S.change θ (R+s) (by have := D.pulse.positive; omega)
    Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m (s+1) ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      (S'.X (S'.m-(t+2*p)) (R+s+t+2*p) -
       S'.X (S'.m-(t+p)) (R+s+t+p) =
       S.X (S.m-(t+2*p)) (R+s+t+2*p) -
       S.X (S.m-(t+p)) (R+s+t+p)) := by
  let U := R+s
  have U0 : 0 < U := by dsimp [U]; have := D.pulse.positive; omega
  let S' := S.change θ U U0
  have preserved := Carrier.tied_high_order_change_preserves_first_failure S D F θ
  change Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
    TiedBelowSame S.X S.Y S'.X S'.Y S.m (s+1) ∧
    TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s at preserved
  refine ⟨preserved.1, preserved.2.1, preserved.2.2.1, preserved.2.2.2, ?_⟩
  change substXY (shift θ U) S.X (S.m-(t+2*p)) (U+t+2*p) -
      substXY (shift θ U) S.X (S.m-(t+p)) (U+t+p) = _
  exact Carrier.tied_reflected_X_same_order_invariant S D hs r0 rh room companion θ

/-- The actual active old p-entry forces the carrier minimum at or below p.
A row-gap proof of the missing high-X step would require its vanishing
threshold strictly above the first reflected mixed leg; no such threshold is
asserted by `TiedRestartReady`. -/
theorem Carrier.tied_active_p_support_minimum
    {d p q h t d' R : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (active : S.X (S.m-p) p ≠ 0) : S.Q ≤ p := by
  have pm : p ≤ S.m := by have := D.guard.three; omega
  have support := S.a_supp (S.m-p) p (by omega) active
  have Qm := S.hQm
  omega

/-- A genuine vanished-row threshold cannot exceed an actually nonzero
old coefficient on the carrier diagonal. -/
theorem Carrier.tied_row_gap_bounded_by_active_p {d p lag : ℕ}
    (S : Carrier HField d) (pm : p ≤ S.m) (active : S.X (S.m-p) p ≠ 0)
    (rows : ∀ i < lag, ∀ j ≤ S.m+S.c, S.X i j = 0) : lag ≤ p := by
  have ne : S.X p (S.m-p) ≠ 0 := by
    rw [S.X_skew p (S.m-p)]
    exact neg_ne_zero.mpr active
  by_contra no
  exact ne (rows p (by omega) (S.m-p) (by omega))

/-- Therefore, if the first reflected mixed leg is at or above `p`, a
whole-row gap strong enough to kill it is incompatible with the actual
active old-p coefficient. -/
theorem Carrier.tied_reflected_full_row_gap_impossible
    {d p t lag : ℕ} (S : Carrier HField d) (pm : p ≤ S.m)
    (active : S.X (S.m-p) p ≠ 0) (late : p ≤ S.m-(t+p))
    (before_row : S.m-(t+p) < lag)
    (rows : ∀ i < lag, ∀ j ≤ S.m+S.c, S.X i j = 0) : False := by
  have bound := Carrier.tied_row_gap_bounded_by_active_p S pm active rows
  omega

/-- Under the checked higher-data leading-profile size, the actual active
old p-site and the whole-row gap required by the naive lag route cannot
coexist.  This remains true already at the three-block boundary. -/
theorem Carrier.tied_naive_lag_route_impossible
    {d p q h t d' R lag : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (active : S.X (S.m-p) p ≠ 0)
    (before_row : S.m-(t+p) < lag)
    (rows : ∀ i < lag, ∀ j ≤ S.m+S.c, S.X i j = 0) : False := by
  have pm : p ≤ S.m := by have := D.guard.three; omega
  have tp2 := D.profile.tied_wrap_anchor_twice_lt D.guard D.tpos D.anchor
  have three := D.guard.three
  exact Carrier.tied_reflected_full_row_gap_impossible S pm active (by omega) before_row rows

/-- A true first-block active old coefficient is impossible; hence the
coefficient at the first reflected grid leg of the proposed test is zero. -/
theorem Guard.tied_small_old_entry_zero {X Y : ℕ → ℕ → HField}
    {m p j : ℕ} (G : Guard X Y m m 1 p) (j0 : 0 < j) (jp : j < p)
    (jm : j ≤ m) : X j (m-j) = 0 := by
  by_contra ne
  have div := G.supp j jm ne
  have bound := Nat.le_of_dvd j0 div
  omega

/-- Every positive actual old-active shift is at least its support gcd. -/
theorem Guard.tied_positive_multiple_ge_period {X Y : ℕ → ℕ → HField}
    {m p x : ℕ} (G : Guard X Y m m 1 p)
    (x0 : 0 < x) (xm : x ≤ m) (active : X (m-x) x ≠ 0) : p ≤ x := by
  have old : X x (m-x) ≠ 0 := by
    rw [G.skX x (m-x)]
    exact neg_ne_zero.mpr active
  have div := G.supp x xm old
  exact Nat.le_of_dvd x0 div

/-- A true zero current-Y private partner kills a physical pulse/current
mixed contribution outright at its three actual legs. -/
theorem tied_current_pulse_zero_of_actual_Y_zeros {X Y : ℕ → ℕ → HField}
    {m R s a b c : ℕ}
    (za : Guard.layer Y m s a = 0) (zb : Guard.layer Y m s b = 0)
    (zc : Guard.layer Y m s c = 0) :
    TiedMixedTerm X Y m (R+s) a b c R = 0 := by
  rw [tied_mixed_term_current, za, zb, zc]
  ring

/-- At the true three-block boundary, the later reflected mixed X leg lies
below p; the stated strong row gap would pay the step, although the active-p
hypothesis makes that whole-row gap impossible by the preceding theorem. -/
theorem Carrier.tied_active_p_three_block_row_gap
    {d p q h t d' R s r lag : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (boundary : S.m = 3*p)
    (lag_lower : 2*p-t < lag)
    (rows : ∀ i < lag, ∀ j ≤ S.m+S.c, S.X i j = 0) :
    S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p) := by
  apply Carrier.tied_active_p_step_of_actual_row_gap S D hs r0 rh room companion
    (by omega) rows

/-- A substituted carrier keeps any supplied row bound, the whole-layer
guard/profile, and both physical leading diagonals on the same arrays. -/
theorem tied_changed_lag_row_bundle
    {X Y X' Y' : ℕ → ℕ → HField} {m p lag N : ℕ}
    (G : Guard X Y m m 1 p) (ch : Changed X Y X' Y')
    (rows : ∀ i < lag, ∀ j ≤ N, X i j = 0) :
    Guard X' Y' m m 1 p ∧
      (∀ i < lag, ∀ j ≤ N, X' i j = 0) ∧
      (∀ i j, i+j = m → X' i j = X i j ∧ Y' i j = Y i j) := by
  refine ⟨Changed.tied_guard ch G, Changed.tied_carry_row_gap ch rows, ?_⟩
  intro i j total
  have diag := Changed.tied_diagonals ch G
  exact ⟨diag.1 i j total, diag.2 i j total⟩

/-- Both actual target X coefficients, not only their difference, are
unchanged by a common substitution at the higher cost `R+s`. -/
theorem Carrier.tied_reflected_X_each_same_order
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (θ : HField) :
    substXY (shift θ (R+s)) S.X (S.m-(t+p)) (R+s+t+p) =
        S.X (S.m-(t+p)) (R+s+t+p) ∧
      substXY (shift θ (R+s)) S.X (S.m-(t+2*p)) (R+s+t+2*p) =
        S.X (S.m-(t+2*p)) (R+s+t+2*p) := by
  have hR := Carrier.tied_companion_first_pulse_off_grid S D hs r0 rh companion
  have offU : ¬h ∣ R+s := by
    intro d
    have sub := Nat.dvd_sub d hs
    apply hR
    simpa using sub
  have U0 : 0 < R+s := by have := D.pulse.positive; omega
  have tp : t < p := by omega
  have three := D.guard.three
  have off1 : ¬h ∣ R+s+t+p := by
    intro div
    have sub := Nat.dvd_sub div (dvd_add D.h_t D.h_p)
    apply offU
    have e : R+s+t+p-(t+p) = R+s := by omega
    exact e ▸ sub
  have off2 : ¬h ∣ R+s+t+2*p := by
    intro div
    have sub := Nat.dvd_sub div (dvd_add D.h_t (dvd_mul_of_dvd_right D.h_p 2))
    apply offU
    have e : R+s+t+2*p-(t+2*p) = R+s := by omega
    exact e ▸ sub
  obtain ⟨z1, z2⟩ := D.guard.tied_reflected_old_sources_zero D.tpos tp
  have fresh1 := substXY_shift_at θ U0 D.guard.belowX
    (i := S.m-(t+p)) (j := R+s+t+p) (by omega)
  have fresh2 := substXY_shift_at θ U0 D.guard.belowX
    (i := S.m-(t+2*p)) (j := R+s+t+2*p) (by omega)
  have first1 : (((S.m-(t+p)-(R+s) : ℕ) : HField)) *
      S.X (S.m-(t+p)-(R+s)) (R+s+t+p) = 0 := by
    by_cases fit : R+s ≤ S.m-(t+p)
    · have old : S.X (S.m-(t+p)-(R+s)) (R+s+t+p) = 0 := by
        by_contra ne
        have grid := D.guard.tied_old_X_two_grid
          (i := S.m-(t+p)-(R+s)) (j := R+s+t+p) (by omega) ne
        exact off1 (D.h_p.trans grid.2)
      rw [old, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have first2 : (((S.m-(t+2*p)-(R+s) : ℕ) : HField)) *
      S.X (S.m-(t+2*p)-(R+s)) (R+s+t+2*p) = 0 := by
    by_cases fit : R+s ≤ S.m-(t+2*p)
    · have old : S.X (S.m-(t+2*p)-(R+s)) (R+s+t+2*p) = 0 := by
        by_contra ne
        have grid := D.guard.tied_old_X_two_grid
          (i := S.m-(t+2*p)-(R+s)) (j := R+s+t+2*p) (by omega) ne
        exact off2 (D.h_p.trans grid.2)
      rw [old, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  rw [show R+s+t+p-(R+s) = t+p by omega, first1, z1, mul_zero, add_zero, mul_zero, add_zero] at fresh1
  rw [show R+s+t+2*p-(R+s) = t+2*p by omega, first2, z2, mul_zero, add_zero, mul_zero, add_zero] at fresh2
  exact ⟨fresh1, fresh2⟩

/-- The same literal high-X p-step is invariant in both directions under
an order-`R+s` common substitution. -/
theorem Carrier.tied_reflected_X_step_iff_same_order
    {d p q h t d' R s r : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (hs : h ∣ s) (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) (θ : HField) :
    (substXY (shift θ (R+s)) S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      substXY (shift θ (R+s)) S.X (S.m-(t+p)) (R+s+t+p)) ↔
    (S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p)) := by
  obtain ⟨first, second⟩ := Carrier.tied_reflected_X_each_same_order S D hs r0 rh room companion θ
  rw [first, second]

/-- An explicit local carrier-row comparison at the actual high-X total
closes the mixed step without assuming a global higher-age period. -/
theorem Carrier.tied_active_p_step_of_local_row_comparison
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (row_compare : ∀ i ≤ S.m, ∀ j ≤ S.m, i+j = S.m+R+s →
      h ∣ i → ¬h ∣ j → p ≤ j → j+p ≤ S.m →
      S.X (i-p) (j+p) = S.X i j)
    (hs : h ∣ s) (room : R+s+t < p)
    (offR : ¬h ∣ R) :
    S.X (S.m-(t+2*p)) (R+s+t+2*p) =
      S.X (S.m-(t+p)) (R+s+t+p) := by
  have three := D.guard.three
  have p0 : 0 < p := by have := D.guard.room; omega
  have hm : h ∣ S.m := D.h_p.trans D.guard.p_dvd
  have igrid : h ∣ S.m-(t+p) := Nat.dvd_sub hm (dvd_add D.h_t D.h_p)
  have offj : ¬h ∣ R+s+t+p := by
    intro div
    have sub := Nat.dvd_sub div (dvd_add (dvd_add hs D.h_t) D.h_p)
    apply offR
    have eq : R+s+t+p-(s+t+p) = R := by omega
    exact eq ▸ sub
  have ip : S.m-(t+p)-p = S.m-(t+2*p) := by omega
  have jp : R+s+t+p+p = R+s+t+2*p := by omega
  have step := row_compare (S.m-(t+p)) (by omega) (R+s+t+p)
    (by omega) (by omega) igrid offj (by omega) (by omega)
  simpa only [ip, jp] using step

end SkewExistenceAyb.Induction
