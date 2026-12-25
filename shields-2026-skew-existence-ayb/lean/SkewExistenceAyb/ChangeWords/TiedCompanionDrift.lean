/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedCompanionMean

/-! Physical higher-drift probes and first-failure preservation at a grid age. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- At an h-divisible substitution order, every off-h target coefficient is
unchanged: both possible fresh sources have leading support on both axes. -/
theorem Guard.tied_shift_divisible_offgrid {X Y : ℕ → ℕ → HField}
    {m p h s i j : ℕ} (G : Guard X Y m m 1 p) (s0 : 0 < s)
    (hm : h ∣ m) (hs : h ∣ s)
    (support : ∀ z ≤ m, Y z (m-z) ≠ 0 → h ∣ z)
    (total : i+j = m+s) (off : ¬h ∣ i ∨ ¬h ∣ j) (θ : HField) :
    substXY (shift θ s) Y i j = Y i j := by
  have lead := tied_leading_Y_grid (M := m+s) hm support
  have first : (((i-s : ℕ) : HField)) * Y (i-s) j = 0 := by
    by_cases fits : s ≤ i
    · have z : Y (i-s) j = 0 := by
        by_contra ne
        have grid := lead (i-s) (by omega) j (by omega) (by omega) ne
        have hi : h ∣ i := by
          have d := dvd_add grid.1 hs
          simpa [Nat.sub_add_cancel fits] using d
        exact off.elim (fun no => no hi) (fun no => no grid.2)
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have second : (((j-s : ℕ) : HField)) * Y i (j-s) = 0 := by
    by_cases fits : s ≤ j
    · have z : Y i (j-s) = 0 := by
        by_contra ne
        have grid := lead i (by omega) (j-s) (by omega) (by omega) ne
        have hj : h ∣ j := by
          have d := dvd_add grid.2 hs
          simpa [Nat.sub_add_cancel fits] using d
        exact off.elim (fun no => no grid.1) (fun no => no hj)
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  rw [substXY_shift_at θ s0 G.belowY total, first, second, add_zero, mul_zero, add_zero]

/-- Thus a genuine first h-grid failure at a divisible age survives every
common change at that age; no two-private witness is required. -/
theorem TiedFirstYFailure.tied_shift_divisible {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (F : TiedFirstYFailure Y m M h s)
    (hm : h ∣ m) (hs : h ∣ s) (support : ∀ z ≤ m, Y z (m-z) ≠ 0 → h ∣ z)
    (θ : HField) : TiedFirstYFailure (substXY (shift θ s) Y) m M h s := by
  apply TiedFirstYFailure.tied_shift_if_survives G F θ
  obtain ⟨i, iM, j, jM, total, ne, off⟩ := F.failure
  refine ⟨i, iM, j, jM, total, ?_, off⟩
  rwa [G.tied_shift_divisible_offgrid F.positive hm hs support total off θ]

/-- When `h ∣ s` but the finer original `q` does not divide `s`, one
actual order-s common change equalizes the current grid probes while
preserving the very same first h-grid failure and earlier X pulse. -/
theorem Carrier.tied_q_off_age_normalization
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (qt : q ∣ t) (qs : ¬q ∣ s)
    (qsupport : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → q ∣ j) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
  have qp : q ∣ p := D.profile.qd.trans D.profile.dp
  obtain ⟨θ, probeθ⟩ := D.guard.tied_normalize_original_probe D.profile F.positive
    D.tpos qt qp qs qsupport D.anchor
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
  have F' : TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
    change TiedFirstYFailure (substXY (shift θ s) S.Y) S.m (S.m+S.c) h s
    exact TiedFirstYFailure.tied_shift_divisible D.guard F (D.h_p.trans D.guard.p_dvd) hs D.support θ
  have probe' : Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
    change Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) =
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p)
    exact probeθ
  exact ⟨S', rfl, rfl, rfl, rfl, rfl, ch, ready', below, F', probe'⟩

/-- At any fitted leading probe, the full fresh change includes both
physical old-Y sources.  Neither is assumed to vanish. -/
theorem Guard.tied_probe_shift_full {X Y : ℕ → ℕ → HField}
    {m p u s : ℕ} (G : Guard X Y m m 1 p)
    (s0 : 0 < s) (fit : u+s ≤ m) (θ : HField) :
    Guard.layer (substXY (shift θ s) Y) m s (m-u) =
      Guard.layer Y m s (m-u) + θ *
        ((((m-u)-s : ℕ) : HField) * Guard.layer Y m 0 ((m-u)-s) +
          (u : HField) * Guard.layer Y m 0 (m-u)) := by
  have fresh := substXY_shift_at θ s0 G.belowY (i := m-u) (j := u+s) (by omega)
  have e1 : m+s-(m-u) = u+s := by omega
  have e2 : m+0-((m-u)-s) = u+s := by omega
  have e3 : m+0-(m-u) = u := by omega
  have e4 : u+s-s = u := by omega
  rw [e4] at fresh
  unfold Guard.layer
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), e1, e2, e3, fresh]

/-- Exact price of the two actual probes, including the third leading probe
at offset `t+s`.  It is `p` times the difference of the two genuine old
leading coefficients; no grid-source vanishing is imposed. -/
theorem Guard.tied_probe_price_full {X Y : ℕ → ℕ → HField}
    {m p q t d s : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (s0 : 0 < s) (t0 : 0 < t) (fit : t+s+p < m) (θ : HField) :
    (Guard.layer (substXY (shift θ s) Y) m s (m-t) -
      Guard.layer (substXY (shift θ s) Y) m s (m-t-p)) =
    (Guard.layer Y m s (m-t)-Guard.layer Y m s (m-t-p)) +
      θ * ((p : HField) *
        (Guard.layer Y m 0 (m-(t+s))-Guard.layer Y m 0 (m-t))) := by
  have c2 : Guard.layer Y m 0 (m-t-p) = Guard.layer Y m 0 (m-t) := by
    simpa using P.tied_arbitrary_probe_leading (u := t) (k := 1) t0
      (by simpa only [one_mul] using (show t+p < m by omega))
  have d2 : Guard.layer Y m 0 (m-t-p-s) = Guard.layer Y m 0 (m-(t+s)) := by
    have d := P.tied_arbitrary_probe_leading (u := t+s) (k := 1) (by omega) (by simpa using fit)
    have e : m-(t+s)-p = m-t-p-s := by omega
    simpa [e] using d
  have f1 := G.tied_probe_shift_full s0 (u := t) (by omega) θ
  have f2 := G.tied_probe_shift_full s0 (u := t+p) (by omega) θ
  have e1 : m-(t+p) = m-t-p := by omega
  rw [e1, c2, d2] at f2
  have e3 : m-t-s = m-(t+s) := by omega
  rw [e3] at f1
  push_cast at f1 f2 ⊢
  have cast1 : (((m-(t+s) : ℕ) : HField)) =
      (((m-t-p-s : ℕ) : HField)) + (p : HField) := by
    have e : m-(t+s) = (m-t-p-s)+p := by omega
    exact_mod_cast e
  rw [cast1] at f1
  linear_combination f1-f2

/-- A nonzero actual price from the third leading probe is exactly the
sufficient condition for an order-s probe normalization. -/
theorem Guard.tied_normalize_probe_of_nonzero_price {X Y : ℕ → ℕ → HField}
    {m p q t d s : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (s0 : 0 < s) (t0 : 0 < t) (fit : t+s+p < m)
    (different : Guard.layer Y m 0 (m-(t+s)) ≠ Guard.layer Y m 0 (m-t)) :
    ∃ θ : HField,
      Guard.layer (substXY (shift θ s) Y) m s (m-t) =
        Guard.layer (substXY (shift θ s) Y) m s (m-t-p) := by
  have p0 : (p : HField) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := G.room; omega)
  have diff0 : Guard.layer Y m 0 (m-(t+s))-Guard.layer Y m 0 (m-t) ≠ 0 := sub_ne_zero.mpr different
  let θ := -(Guard.layer Y m s (m-t)-Guard.layer Y m s (m-t-p)) /
    ((p : HField) * (Guard.layer Y m 0 (m-(t+s))-Guard.layer Y m 0 (m-t)))
  refine ⟨θ, ?_⟩
  apply sub_eq_zero.mp
  rw [G.tied_probe_price_full P s0 t0 fit θ]
  dsimp [θ]
  field_simp
  all_goals ring

/-- If the two leading coefficients agree, the same-order common change
cannot alter the probe difference at all; this is the exact zero-price
obstruction rather than a failed choice of scalar. -/
theorem Guard.tied_zero_price_probe_invariant {X Y : ℕ → ℕ → HField}
    {m p q t d s : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (s0 : 0 < s) (t0 : 0 < t) (fit : t+s+p < m)
    (same : Guard.layer Y m 0 (m-(t+s)) = Guard.layer Y m 0 (m-t)) (θ : HField) :
    Guard.layer (substXY (shift θ s) Y) m s (m-t) -
        Guard.layer (substXY (shift θ s) Y) m s (m-t-p) =
      Guard.layer Y m s (m-t)-Guard.layer Y m s (m-t-p) := by
  rw [G.tied_probe_price_full P s0 t0 fit θ, same, sub_self, mul_zero, mul_zero, add_zero]

/-- At a q-off age, the extra leading probe is an actual q-private zero;
therefore the full two-source price reduces to the original nonzero anchor. -/
theorem Guard.tied_third_probe_zero_of_q_off {X Y : ℕ → ℕ → HField}
    {m p q t s : ℕ} (G : Guard X Y m m 1 p)
    (qp : q ∣ p) (qt : q ∣ t) (qs : ¬q ∣ s) (fit : t+s ≤ m)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → q ∣ j) :
    Guard.layer Y m 0 (m-(t+s)) = 0 := by
  have off : ¬q ∣ m-(t+s) := by
    intro div
    have d := Nat.dvd_sub (qp.trans G.p_dvd) div
    have e : m-(m-(t+s)) = t+s := by omega
    rw [e] at d
    have diff := Nat.dvd_sub d qt
    apply qs
    simpa using diff
  exact tied_layer_off_grid support off

/-- A nonzero first anchor and a q-off target force a nonzero full probe
price; no source on the finer q-grid is dropped without proof. -/
theorem Guard.tied_nonzero_price_of_q_off {X Y : ℕ → ℕ → HField}
    {m p q t s : ℕ} (G : Guard X Y m m 1 p)
    (qp : q ∣ p) (qt : q ∣ t) (qs : ¬q ∣ s) (fit : t+s ≤ m)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → q ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    Guard.layer Y m 0 (m-(t+s)) ≠ Guard.layer Y m 0 (m-t) := by
  rw [G.tied_third_probe_zero_of_q_off qp qt qs fit support]
  exact Ne.symm anchor

/-- With zero full price and initially different probes, no common
same-order scalar can normalize them. -/
theorem Guard.tied_zero_price_blocks_same_order {X Y : ℕ → ℕ → HField}
    {m p q t d s : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (s0 : 0 < s) (t0 : 0 < t) (fit : t+s+p < m)
    (same : Guard.layer Y m 0 (m-(t+s)) = Guard.layer Y m 0 (m-t))
    (different : Guard.layer Y m s (m-t) ≠ Guard.layer Y m s (m-t-p)) :
    ∀ θ : HField, Guard.layer (substXY (shift θ s) Y) m s (m-t) ≠
      Guard.layer (substXY (shift θ s) Y) m s (m-t-p) := by
  intro θ eq
  apply different
  apply sub_eq_zero.mp
  rw [← G.tied_zero_price_probe_invariant P s0 t0 fit same θ, eq, sub_self]

/-- All three leading probes used in the full price are proper under the
higher-data sizes; in particular the extra offset is exactly `t+s`. -/
theorem Carrier.tied_third_leading_probe_fits
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (sh : s ≤ h) (ct : S.c < t) (hq : h ∣ q) (q0 : 0 < q) :
    0 < t+s ∧ t+s+p < S.m ∧
      0 < S.m-(t+s+p) ∧ t+s+p ≤ S.m+S.c := by
  have room := Carrier.tied_companion_probe_room S D ct sh hq q0
  have three := D.guard.three
  have t0 := D.tpos
  omega

/-- Any selected same-order normalization at a divisible h-age preserves
the first failure, the earlier pulse and all same-carrier leading data. -/
theorem Carrier.tied_divisible_normalized_change
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (θ : HField)
    (probeθ : Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) =
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p)) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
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
  have probe' : Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
    change Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) =
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p)
    exact probeθ
  exact ⟨S', rfl, rfl, rfl, rfl, rfl, ch, ready', below, first', probe'⟩

/-- An actual nonzero third-probe price pays the grid-age probe without
losing the first failure or its earlier pulse. -/
theorem Carrier.tied_nonzero_price_normalization
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (fit : t+s+p < S.m)
    (different : Guard.layer S.Y S.m 0 (S.m-(t+s)) ≠ Guard.layer S.Y S.m 0 (S.m-t)) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
  obtain ⟨θ, probeθ⟩ := D.guard.tied_normalize_probe_of_nonzero_price D.profile
    F.positive D.tpos fit different
  exact Carrier.tied_divisible_normalized_change S D F Rs hs θ probeθ

/-- Strictly earlier actual X values transport the first pulse slice,
including its fitted proper endpoints. -/
theorem TiedBelowSame.tied_first_pulse_slice
    {X Y X' Y' : ℕ → ℕ → HField} {m R s : ℕ} {f : ℤ → HField}
    (same : TiedBelowSame X Y X' Y' m s) (Rs : R < s)
    (slice : ∀ u w : ℕ, 0 < u → u < m+R → u+w = m+R → X u w = f (-u)) :
    ∀ u w : ℕ, 0 < u → u < m+R → u+w = m+R → X' u w = f (-u) := by
  intro u w u0 ult total
  rw [(same u w (by omega)).1]
  exact slice u w u0 ult total

/-- After a nonzero-price normalization, the current grid-probe term in
the exact companion scalar vanishes on the same physical carrier.  The
weighted high-X reads and higher-Y second difference remain explicit. -/
theorem Carrier.tied_companion_scalar_after_nonzero_price
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (sh : s ≤ h) (ct : S.c < t)
    (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (fit : t+s+p < S.m)
    (different : Guard.layer S.Y S.m 0 (S.m-(t+s)) ≠ Guard.layer S.Y S.m 0 (S.m-t))
    (r0 : 0 < r) (rh : r < h) (room : R+s+t < p)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.c = S.c ∧ Changed S.X S.Y S'.X S'.Y ∧
      TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      (∑ j ∈ range (p/h),
        (S'.X (p+r+j*h) (S'.m+(R+s)-(p+r+j*h)) -
         S'.X (p+r+j*h+p) (S'.m+(R+s)-(p+r+j*h+p))) *
          (Guard.layer S'.Y S'.m 0 (S'.m+R+s+t-(p+r+j*h)) +
           Guard.layer S'.Y S'.m 0 (S'.m-t))) =
      S'.X (S'.m-p) p *
        (Guard.layer S'.Y S'.m (R+s) (R+s+t) +
         Guard.layer S'.Y S'.m (R+s) (R+s+t+2*p) -
         2*Guard.layer S'.Y S'.m (R+s) (R+s+t+p)) := by
  obtain ⟨S', em, eH, ec, eQ, eg, ch, ready', below, first', probe'⟩ :=
    Carrier.tied_nonzero_price_normalization S D F Rs hs fit different
  have slice' : ∀ u w : ℕ, 0 < u → u < S'.m+R → u+w = S'.m+R → S'.X u w = f (-u) := by
    simpa only [em] using TiedBelowSame.tied_first_pulse_slice below Rs slice
  have ct' : S'.c < t := by simpa only [ec] using ct
  have companion' : h ∣ S'.m+(R+s)-(p+r) := by simpa only [em] using companion
  have scalar := Carrier.tied_companion_scalar_of_equal_probes S' ready' first' hs sh ct' per slice'
    r0 rh room companion' probe'.symm
  exact ⟨S', em, ec, ch, ready', below, first', probe', scalar⟩

/-- Under the higher-data sizes the nonzero-price scalar branch has a
fitted third leading probe, so no out-of-box substitute is needed. -/
theorem Carrier.tied_companion_scalar_after_nonzero_price_higher
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (sh : s ≤ h) (ct : S.c < t) (hq : h ∣ q) (q0 : 0 < q)
    (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (different : Guard.layer S.Y S.m 0 (S.m-(t+s)) ≠ Guard.layer S.Y S.m 0 (S.m-t))
    (r0 : 0 < r) (rh : r < h)
    (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.c = S.c ∧ Changed S.X S.Y S'.X S'.Y ∧
      TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      (∑ j ∈ range (p/h),
        (S'.X (p+r+j*h) (S'.m+(R+s)-(p+r+j*h)) -
         S'.X (p+r+j*h+p) (S'.m+(R+s)-(p+r+j*h+p))) *
          (Guard.layer S'.Y S'.m 0 (S'.m+R+s+t-(p+r+j*h)) +
           Guard.layer S'.Y S'.m 0 (S'.m-t))) =
      S'.X (S'.m-p) p *
        (Guard.layer S'.Y S'.m (R+s) (R+s+t) +
         Guard.layer S'.Y S'.m (R+s) (R+s+t+2*p) -
         2*Guard.layer S'.Y S'.m (R+s) (R+s+t+p)) := by
  have fit := (Carrier.tied_third_leading_probe_fits S D sh ct hq q0).2.1
  have room := Carrier.tied_companion_probe_room S D ct sh hq q0
  exact Carrier.tied_companion_scalar_after_nonzero_price S D F Rs hs sh ct per slice
    fit different r0 rh room companion

/-- The chronological physical companion drift at the first divisible
age.  All strict intermediate histories cancel at their own totals; the
actual old-X/higher-Y endpoint, pulse/current-Y difference and both
high-X endpoint differences remain visible. -/
theorem Guard.tied_companion_pointwise_higher_drift
    {X Y : ℕ → ℕ → HField} {m p q h t d M R s b c : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (sh : s ≤ h) (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (t0 : 0 < t) (hp : h ∣ p)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (mM : m ≤ M) (bM : b+p ≤ M) (cM : c ≤ M)
    (sum : (m-t)+b+c = m+m+(R+s)) (offb : ¬h ∣ b) :
    (TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R -
      TiedMixedTerm X Y m (R+s) (m-t) b c R) -
    X c (m-c) *
      ((Guard.layer Y m (R+s) (m-t-p)-Guard.layer Y m (R+s) (m-t)) +
       (Guard.layer Y m (R+s) (b+p)-Guard.layer Y m (R+s) b)) +
    ((X b (m+(R+s)-b) - X (b+p) (m+(R+s)-(b+p))) *
       (Guard.layer Y m 0 c + Guard.layer Y m 0 (m-t)) +
     (X (m-t) (m+(R+s)-(m-t)) - X (m-t-p) (m+(R+s)-(m-t-p))) *
       Guard.layer Y m 0 c) = 0 := by
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  have fit : t+p < m := by have := G.three; omega
  have offbp : ¬h ∣ b+p := by
    intro div
    have d := Nat.dvd_sub div hp
    apply offb
    simpa using d
  have za : X (m-t) (m-(m-t)) = 0 := by
    simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega)
  have za' : X (m-t-p) (m-(m-t-p)) = 0 := by
    simpa using G.tied_probe_old_zero t0 tp (i := 1) (by simpa using fit.le)
  have zb : X b (m-b) = 0 := G.tied_old_off_grid hp offb
  have zb' : X (b+p) (m-(b+p)) = 0 := G.tied_old_off_grid hp offbp
  have paired := G.tied_companion_explicit_probe P pol F.positive t0 hp support anchor mM bM cM sum offb
  rw [G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox (by omega) bM cM,
    G.tied_companion_before_last_first_divisible pulse F hp sh Rbox sbox (by omega) (by omega) cM,
    G.tied_companion_old_endpoint_delta za za' zb zb'] at paired
  exact paired

/-- The same drift when the true common third old leg is inactive; this
does not assert any period of the higher Y layer. -/
theorem Guard.tied_companion_higher_drift_inactive
    {X Y : ℕ → ℕ → HField} {m p q h t d M R s b c : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (F : TiedFirstYFailure Y m M h s)
    (sh : s ≤ h) (Rbox : m+R ≤ M) (sbox : m+s ≤ M)
    (t0 : 0 < t) (hp : h ∣ p)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (mM : m ≤ M) (bM : b+p ≤ M) (cM : c ≤ M)
    (sum : (m-t)+b+c = m+m+(R+s)) (offb : ¬h ∣ b) (offc : ¬p ∣ c) :
    (TiedMixedTerm X Y m (R+s) (m-t-p) (b+p) c R -
      TiedMixedTerm X Y m (R+s) (m-t) b c R) +
    ((X b (m+(R+s)-b) - X (b+p) (m+(R+s)-(b+p))) *
       (Guard.layer Y m 0 c + Guard.layer Y m 0 (m-t)) +
     (X (m-t) (m+(R+s)-(m-t)) - X (m-t-p) (m+(R+s)-(m-t-p))) *
       Guard.layer Y m 0 c) = 0 := by
  have eq := G.tied_companion_pointwise_higher_drift P pol pulse F sh Rbox sbox
    t0 hp support anchor mM bM cM sum offb
  rw [G.tied_old_off_grid (dvd_refl p) offc, zero_mul, sub_zero] at eq
  exact eq

/-- The exact remaining companion balance after the current-age probes have
been paid.  It still compares actual high-X p-differences with the true
higher-Y second difference. -/
def TiedCompanionHigherBalance {d : ℕ} (S : Carrier HField d) (p h t R s r : ℕ) : Prop :=
  (∑ j ∈ range (p/h),
    (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
     S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
      (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
       Guard.layer S.Y S.m 0 (S.m-t))) =
  S.X (S.m-p) p *
    (Guard.layer S.Y S.m (R+s) (R+s+t) +
     Guard.layer S.Y S.m (R+s) (R+s+t+2*p) -
     2*Guard.layer S.Y S.m (R+s) (R+s+t+p))

/-- Under the actual finer q-grid and `q ∤ s`, the current grid-probe term
can be paid on the same first-failure carrier.  The strictly higher-age
physical balance is returned, not assumed or set to zero. -/
theorem Carrier.tied_companion_q_off_age_balance
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (sh : s ≤ h) (ct : S.c < t) (hq : h ∣ q) (q0 : 0 < q)
    (qt : q ∣ t) (qs : ¬q ∣ s)
    (qsupport : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → q ∣ j)
    (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (companion : h ∣ S.m+(R+s)-(p+r)) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.c = S.c ∧ Changed S.X S.Y S'.X S'.Y ∧
      TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      TiedCompanionHigherBalance S' p h t R s r := by
  have fit := (Carrier.tied_third_leading_probe_fits S D sh ct hq q0).2.1
  have qp : q ∣ p := D.profile.qd.trans D.profile.dp
  have different := D.guard.tied_nonzero_price_of_q_off qp qt qs (by omega) qsupport D.anchor
  obtain ⟨S', em, ec, ch, ready', below, first', probe', scalar⟩ :=
    Carrier.tied_companion_scalar_after_nonzero_price_higher S D F Rs hs sh ct hq q0
      per slice different r0 rh companion
  exact ⟨S', em, ec, ch, ready', below, first', probe', scalar⟩

/-- The actual weighted high-X p-difference on the fitted companion class. -/
def TiedCompanionWeightedHighX {d : ℕ} (S : Carrier HField d) (p h t R s r : ℕ) : Prop :=
  ∑ j ∈ range (p/h),
    (S.X (p+r+j*h) (S.m+(R+s)-(p+r+j*h)) -
     S.X (p+r+j*h+p) (S.m+(R+s)-(p+r+j*h+p))) *
      (Guard.layer S.Y S.m 0 (S.m+R+s+t-(p+r+j*h)) +
       Guard.layer S.Y S.m 0 (S.m-t)) = 0

/-- If the true old support minimum is beyond `p` and the age is off the
finer q-grid, a single physical normalization pays both the current-probe
term and the companion weighted high-X sum, while preserving the failure. -/
theorem Carrier.tied_q_off_weighted_zero_of_later_old_support
    {d p q h t d' R s r : ℕ} [NeZero p] [NeZero h] {W f : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : h ∣ s) (sh : s ≤ h) (ct : S.c < t) (hq : h ∣ q) (q0 : 0 < q)
    (qt : q ∣ t) (qs : ¬q ∣ s)
    (qsupport : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → q ∣ j)
    (per : Function.Periodic f h)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (r0 : 0 < r) (rh : r < h) (companion : h ∣ S.m+(R+s)-(p+r)) (pQ : p < S.Q) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ Changed S.X S.Y S'.X S'.Y ∧
      TiedRestartReady S' p q h t d' R W ∧
      TiedBelowSame S.X S.Y S'.X S'.Y S.m s ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      TiedCompanionWeightedHighX S' p h t R s r := by
  obtain ⟨S', em, eH, ec, eQ, eg, ch, ready', below, first', probe'⟩ :=
    Carrier.tied_q_off_age_normalization S D F Rs hs qt qs qsupport
  have slice' : ∀ u w : ℕ, 0 < u → u < S'.m+R → u+w = S'.m+R → S'.X u w = f (-u) := by
    simpa only [em] using TiedBelowSame.tied_first_pulse_slice below Rs slice
  have ct' : S'.c < t := by simpa only [ec] using ct
  have companion' : h ∣ S'.m+(R+s)-(p+r) := by simpa only [em] using companion
  have pQ' : p < S'.Q := by simpa only [eQ] using pQ
  have room := Carrier.tied_companion_probe_room S D ct sh hq q0
  have weighted := Carrier.tied_companion_weighted_high_X_zero S' ready' first' hs sh ct' per slice'
    r0 rh room companion' pQ' probe'.symm
  exact ⟨S', em, ec, eQ, ch, ready', below, first', probe', weighted⟩

end SkewExistenceAyb.Induction
