/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedPulseInputs
import SkewExistenceAyb.Cases.SameLifts
import SkewExistenceAyb.Layers.WholeLayerLag

/-! Invariant leading data on the actual carrier after common substitutions. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- A common change transports the tied guard: its actual old diagonal,
including support generation, is unchanged. -/
theorem Guard.tied_shift {X Y : ℕ → ℕ → HField} {m p : ℕ}
    (G : Guard X Y m m 1 p) (θ : HField) {r : ℕ} (r0 : 0 < r) :
    Guard (substXY (shift θ r) X) (substXY (shift θ r) Y) m m 1 p := by
  have dx : ∀ i j, i+j=m → substXY (shift θ r) X i j = X i j :=
    fun i j ij => substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ r0) G.belowX ij
  have rowY : ∀ j, substXY (shift θ r) Y 0 j = 0 :=
    fun j => substXY_row_zero _ _ (fun j => G.rows 0 one_pos j) j
  exact
    { skX := SkewExistenceAyb.Layers.substXY_skew _ _ G.skX
      skY := SkewExistenceAyb.Layers.substXY_skew _ _ G.skY
      rowX := fun j => substXY_row_zero _ _ G.rowX j
      pol := fun a ha b hb c hc => polarized_subst (constantCoeff_shift θ r) X Y G.pol ha hb hc
      belowX := fun i j ij => substXY_eq_zero G.belowX ij
      belowY := fun i j ij => substXY_eq_zero G.belowY ij
      rows := fun i hi j => by
        obtain rfl : i = 0 := by omega
        exact rowY j
      nm := G.nm
      v_pos := G.v_pos
      room := G.room
      p_dvd := G.p_dvd
      three := G.three
      supp := fun x xm ne => G.supp x xm (by rwa [dx x (m-x) (by omega)] at ne)
      gen := by
        rw [← G.gen]
        congr 1
        ext z
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun x => and_congr_right fun xm => ?_
        rw [dx x (m-x) (by omega)] }

/-- Any finite sequence of the actual common changes preserves the guard. -/
theorem Changed.tied_guard {X Y X' Y' : ℕ → ℕ → HField} {m p : ℕ}
    (ch : Changed X Y X' Y') (G : Guard X Y m m 1 p) : Guard X' Y' m m 1 p := by
  induction ch with
  | refl => exact G
  | step θ r hr ch ih => exact ih.tied_shift θ hr

/-- Both actual leading diagonals are invariant under the common changes. -/
theorem Changed.tied_diagonals {X Y X' Y' : ℕ → ℕ → HField} {m p : ℕ}
    (ch : Changed X Y X' Y') (G : Guard X Y m m 1 p) :
    (∀ i j, i+j=m → X' i j = X i j) ∧ (∀ i j, i+j=m → Y' i j = Y i j) := by
  induction ch with
  | refl => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | step θ r hr ch ih =>
    have pre := Changed.tied_guard ch G
    refine ⟨?_, ?_⟩
    · intro i j ij
      rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) pre.belowX ij]
      exact ih.1 i j ij
    · intro i j ij
      rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) pre.belowY ij]
      exact ih.2 i j ij

/-- The actual opposite leading profile is transported only through its
proven unchanged physical diagonal. -/
theorem Changed.tied_profile {X Y X' Y' : ℕ → ℕ → HField} {m p q t d : ℕ} {W : ℤ → HField}
    (ch : Changed X Y X' Y') (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W) :
    Profile Y' m m p q t d W := by
  have dy := (Changed.tied_diagonals ch G).2
  exact
    { per := P.per
      odd := P.odd
      blank := P.blank
      diag := fun j j0 jm => by rw [dy j (m-j) (by omega)]; exact P.diag j j0 jm
      perd := P.perd
      least := P.least
      qd := P.qd
      dp := P.dp
      d0 := P.d0
      bound := P.bound
      low := P.low }

/-- The true leading grid and the nonzero anchor survive every common
change because they are read on the unchanged diagonal. -/
theorem Changed.tied_support_anchor {X Y X' Y' : ℕ → ℕ → HField} {m p h t : ℕ}
    (ch : Changed X Y X' Y') (G : Guard X Y m m 1 p) (tm : t ≤ m)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    (∀ j ≤ m, Y' j (m-j) ≠ 0 → h ∣ j) ∧ Guard.layer Y' m 0 (m-t) ≠ 0 := by
  have dy := (Changed.tied_diagonals ch G).2
  constructor
  · intro j jm ne
    apply support j jm
    rwa [dy j (m-j) (by omega)] at ne
  · intro zero
    apply anchor
    unfold Guard.layer at zero ⊢
    rw [ite_eq_left (by omega)] at zero ⊢
    rw [dy (m-t) (m+0-(m-t)) (by omega)] at zero
    exact zero

/-- The exact nonzero physical pulse converts back to the whole-layer
lower-gap and true integer-indexed live slice, without choosing a completion. -/
theorem Carrier.tied_pulse_raw {d R : ℕ} (S : Carrier HField d)
    (pulse : TiedFirstXPulse S.X S.m (S.m+S.c) R) :
    S.Lower R ∧ ∃ z : ℤ, -(R : ℤ) < z ∧ z < S.m ∧ S.xL R z ≠ 0 := by
  constructor
  · intro i iM j jM lo hi
    apply pulse.before (i+j-S.m) (by omega) (by omega) i iM j jM
    omega
  · obtain ⟨i, iM, j, jM, total, ne⟩ := pulse.present
    have i0 : 0 < i := by
      by_contra nz
      have : i = 0 := by omega
      exact ne (by rw [this, S.X_row])
    have j0 : 0 < j := by
      by_contra nz
      have : j = 0 := by omega
      exact ne (by rw [this, S.X_skew, S.X_row, neg_zero])
    refine ⟨(S.m : ℤ)-i, by omega, by omega, ?_⟩
    unfold Carrier.xL
    rw [show (S.m : ℤ)-((S.m : ℤ)-i) = (i : ℤ) by ring,
      show (S.m : ℤ)-i+(R : ℤ) = (j : ℤ) by omega,
      S.ext_nat S.X i j iM jM]
    exact ne

/-- The actual carrier selected by `whole_layer_carrier` retains the
initial tied guard, physical profile, leading support and anchor.  Its
first-pulse/no-pulse alternative refers to those very same changed arrays. -/
theorem tied_shared_carrier_from_whole_layer
    {d p q h t d' : ℕ} [NeZero d] {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W) (tm : t ≤ S.m)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      Changed S.X S.Y S'.X S'.Y ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧
      Profile S'.Y S'.m S'.m p q t d' W ∧
      (∀ j ≤ S'.m, S'.Y j (S'.m-j) ≠ 0 → h ∣ j) ∧
      Guard.layer S'.Y S'.m 0 (S'.m-t) ≠ 0 ∧
      (S'.Lower (S.c+1) ∨ ∃ R, R ≤ S'.c ∧
        TiedFirstXPulse S'.X S'.m (S'.m+S'.c) R) := by
  obtain ⟨S', em, eH, ec, eQ, ch, alt⟩ := tied_pulse_from_whole_layer S
  have guard' : Guard S'.X S'.Y S'.m S'.m 1 p := by
    simpa only [em] using Changed.tied_guard ch G
  have profile' : Profile S'.Y S'.m S'.m p q t d' W := by
    simpa only [em] using Changed.tied_profile ch G P
  obtain ⟨support', anchor'⟩ := Changed.tied_support_anchor ch G tm support anchor
  refine ⟨S', em, eH, ec, eQ, ch, guard', profile', ?_, ?_, alt⟩
  · simpa only [em] using support'
  · simpa only [em] using anchor'

/-- On the selected changed carrier, an actual first-Y-failure witness and
the explicitly chosen probe at an off-grid age feed the existing physical
first-failure square directly. -/
theorem Carrier.tied_pulse_failure_on_shared_carrier
    {d p q h t d' R : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (pulse : TiedFirstXPulse S.X S.m (S.m+S.c) R) (Rc : R ≤ S.c)
    (short : S.c-R < h) (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0)
    (failure : ∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c,
      S.m < i+j ∧ i+j ≤ S.m+S.c ∧ S.Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    ∃ s, TiedFirstYFailure S.Y S.m (S.m+S.c) h s ∧
      (¬h ∣ s →
       Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p) →
       ∀ k, k < S.m/p →
        Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
        (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 →
          S.X (S.m-k*p) (s+k*p) = S.X S.m s)) := by
  obtain ⟨lower, live⟩ := Carrier.tied_pulse_raw S pulse
  exact Carrier.tied_first_failure_square S G P pulse.positive Rc lower live
    short t0 ht hp support anchor failure

/-- The fresh change at the current age moves a fitted leading-grid probe
by exactly its physical leading multiplier. -/
theorem Guard.tied_probe_shift_formula {X Y : ℕ → ℕ → HField}
    {m p h u s : ℕ} (G : Guard X Y m m 1 p)
    (s0 : 0 < s) (um : u ≤ m) (hu : h ∣ u) (hm : h ∣ m) (hs : ¬h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j) (θ : HField) :
    Guard.layer (substXY (shift θ s) Y) m s (m-u) =
      Guard.layer Y m s (m-u) + θ * (u : HField) * Guard.layer Y m 0 (m-u) := by
  have off : ¬h ∣ u+s := by
    intro hd
    have diff := Nat.dvd_sub hd hu
    apply hs
    simpa using diff
  have lead := tied_leading_Y_grid (M := m+s) hm support
  have first : (((m-u)-s : ℕ) : HField) * Y ((m-u)-s) (u+s) = 0 := by
    by_cases fits : s ≤ m-u
    · have z : Y ((m-u)-s) (u+s) = 0 := by
        by_contra ne
        have grid := lead ((m-u)-s) (by omega) (u+s) (by omega) (by omega) ne
        exact off grid.2
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have fresh := substXY_shift_at θ s0 G.belowY (i := m-u) (j := u+s) (by omega)
  rw [show u+s-s = u by omega, first, zero_add] at fresh
  unfold Guard.layer
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show m+s-(m-u) = u+s by omega,
    show m+0-(m-u) = u by omega, fresh]
  ring

/-- A single actual order-`s` common change sets the two original probes
equal; its price is `p` times the unchanged nonzero leading coefficient. -/
theorem Guard.tied_normalize_original_probe {X Y : ℕ → ℕ → HField}
    {m p q h t d s : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (s0 : 0 < s) (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p) (hs : ¬h ∣ s)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    ∃ θ : HField,
      Guard.layer (substXY (shift θ s) Y) m s (m-t) =
        Guard.layer (substXY (shift θ s) Y) m s (m-t-p) := by
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have fit : t+p < m := by have := G.three; omega
  have equal0 : Guard.layer Y m 0 (m-t-p) = Guard.layer Y m 0 (m-t) := by
    simpa using P.tied_probe_leading t0 (i := 1) (by simpa using fit)
  have p0 : (p : HField) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let θ := (Guard.layer Y m s (m-t) - Guard.layer Y m s (m-t-p)) /
    ((p : HField) * Guard.layer Y m 0 (m-t))
  refine ⟨θ, ?_⟩
  have f1 := G.tied_probe_shift_formula s0 (u := t) (by omega) ht (hp.trans G.p_dvd) hs support θ
  have f2 := G.tied_probe_shift_formula s0 (u := t+p) (by omega) (dvd_add ht hp)
    (hp.trans G.p_dvd) hs support θ
  rw [show m-(t+p) = m-t-p by omega, equal0] at f2
  rw [f1, f2]
  dsimp [θ]
  push_cast
  field_simp
  all_goals ring

/-- A change at an order strictly above the first pulse leaves all of its
actual entries and its strict earlier-X gap unchanged. -/
theorem TiedFirstXPulse.tied_shift_above {X Y : ℕ → ℕ → HField}
    {m p M R s : ℕ} (G : Guard X Y m m 1 p)
    (pulse : TiedFirstXPulse X m M R) (Rs : R < s) (θ : HField) :
    TiedFirstXPulse (substXY (shift θ s) X) m M R := by
  have s0 : 0 < s := by have := pulse.positive; omega
  refine ⟨pulse.positive, ?_, ?_⟩
  · intro u u0 uR i iM j jM total
    rw [substXY_eq_of_lt θ s0 G.belowX (by omega)]
    exact pulse.before u u0 uR i iM j jM total
  · obtain ⟨i, iM, j, jM, total, ne⟩ := pulse.present
    refine ⟨i, iM, j, jM, total, ?_⟩
    rwa [substXY_eq_of_lt θ s0 G.belowX (by omega)]

/-- Every two-private coefficient at the first off-grid age is unchanged by
the order-`s` common change: neither leading source can occupy an off-grid
leg. -/
theorem Guard.tied_shift_two_private {X Y : ℕ → ℕ → HField}
    {m p h s i j : ℕ} (G : Guard X Y m m 1 p) (s0 : 0 < s)
    (hm : h ∣ m) (support : ∀ z ≤ m, Y z (m-z) ≠ 0 → h ∣ z)
    (total : i+j = m+s) (offi : ¬h ∣ i) (offj : ¬h ∣ j) (θ : HField) :
    substXY (shift θ s) Y i j = Y i j := by
  have lead := tied_leading_Y_grid (M := m+s) hm support
  have first : (((i-s : ℕ) : HField)) * Y (i-s) j = 0 := by
    by_cases fits : s ≤ i
    · have z : Y (i-s) j = 0 := by
        by_contra ne
        have grid := lead (i-s) (by omega) j (by omega) (by omega) ne
        exact offj grid.2
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  have second : (((j-s : ℕ) : HField)) * Y i (j-s) = 0 := by
    by_cases fits : s ≤ j
    · have z : Y i (j-s) = 0 := by
        by_contra ne
        have grid := lead i (by omega) (j-s) (by omega) (by omega) ne
        exact offi grid.1
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  rw [substXY_shift_at θ s0 G.belowY total, first, second, add_zero, mul_zero, add_zero]

/-- Exact first-failure preservation for the current-age change: all
strictly earlier Y totals are unchanged, and the single remaining obligation
is a surviving off-grid coefficient on the actual failure total. -/
theorem TiedFirstYFailure.tied_shift_if_survives {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (F : TiedFirstYFailure Y m M h s)
    (θ : HField)
    (survives : ∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧
      substXY (shift θ s) Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    TiedFirstYFailure (substXY (shift θ s) Y) m M h s := by
  refine ⟨F.positive, F.total_fit, survives, ?_⟩
  intro i iM j jM before ne
  have same := substXY_eq_of_lt θ F.positive G.belowY before
  apply F.earlier i iM j jM before
  rwa [← same]

/-- A two-private failure is a concrete sufficient condition for preserving
the selected first failure under the current-age normalization. -/
theorem TiedFirstYFailure.tied_shift_two_private {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (F : TiedFirstYFailure Y m M h s)
    (hm : h ∣ m) (support : ∀ z ≤ m, Y z (m-z) ≠ 0 → h ∣ z)
    (θ : HField)
    (witness : ∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧ Y i j ≠ 0 ∧ ¬h ∣ i ∧ ¬h ∣ j) :
    TiedFirstYFailure (substXY (shift θ s) Y) m M h s := by
  apply TiedFirstYFailure.tied_shift_if_survives G F θ
  obtain ⟨i, iM, j, jM, total, ne, offi, offj⟩ := witness
  refine ⟨i, iM, j, jM, total, ?_, Or.inl offi⟩
  rwa [G.tied_shift_two_private F.positive hm support total offi offj θ]

/-- Exact physical criterion for a target coefficient to survive the
order-`s` substitution.  This is the unresolved single-grid-leg case when
no two-private witness is available. -/
theorem Guard.tied_shift_survivor_iff {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (s0 : 0 < s) (θ : HField) :
    (∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧
      substXY (shift θ s) Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) ↔
    (∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧
      Y i j + θ * (((i-s : ℕ) : HField) * Y (i-s) j +
        ((j-s : ℕ) : HField) * Y i (j-s)) ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) := by
  constructor <;> rintro ⟨i, iM, j, jM, total, ne, off⟩
  · exact ⟨i, iM, j, jM, total, by rwa [← substXY_shift_at θ s0 G.belowY total], off⟩
  · exact ⟨i, iM, j, jM, total, by rwa [substXY_shift_at θ s0 G.belowY total], off⟩

/-- If normalization destroys the selected first failure, its complete
off-grid target slice is exactly the negative of the fresh gauge source.
Conversely that identity destroys every off-grid target coefficient. -/
theorem Guard.tied_failure_destroyed_iff_gauge {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (s0 : 0 < s) (θ : HField) :
    (¬∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧
      substXY (shift θ s) Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) ↔
    (∀ i ≤ M, ∀ j ≤ M, i+j = m+s → (¬h ∣ i ∨ ¬h ∣ j) →
      Y i j = -θ * (((i-s : ℕ) : HField) * Y (i-s) j +
        ((j-s : ℕ) : HField) * Y i (j-s))) := by
  constructor
  · intro no i iM j jM total off
    have zero : substXY (shift θ s) Y i j = 0 := by
      by_contra ne
      exact no ⟨i, iM, j, jM, total, ne, off⟩
    rw [substXY_shift_at θ s0 G.belowY total] at zero
    linear_combination zero
  · intro gauge ⟨i, iM, j, jM, total, ne, off⟩
    apply ne
    rw [substXY_shift_at θ s0 G.belowY total, gauge i iM j jM total off]
    ring

/-- The whole-layer periodic completion yields the genuine physical slice
formula at a tie, without assigning a value to a missing axis. -/
theorem Carrier.tied_slice_of_whole_layer {d h R : ℕ} [NeZero d]
    (S : Carrier HField d) (H0 : S.H = 0) (R0 : 0 < R) (Rc : R ≤ S.c)
    (lower : S.Lower R)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x) :
    ∃ f : ℤ → HField, Function.Periodic f h ∧
      ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u) := by
  let f : ℤ → HField := fun z => (S.layer R R0 Rc lower).strip.F (z : ZMod d)
  refine ⟨f, ?_, ?_⟩
  · intro z
    change (S.layer R R0 Rc lower).strip.F ((z+(h : ℤ) : ℤ) : ZMod d) =
      (S.layer R R0 Rc lower).strip.F (z : ZMod d)
    rw [Int.cast_add, Int.cast_natCast]
    exact period (z : ZMod d)
  · intro u w u0 ult total
    have uM : u ≤ S.m+S.c := by omega
    have wM : w ≤ S.m+S.c := by omega
    have zlo : -(R : ℤ) < (S.m : ℤ)-u := by omega
    have zhi : (S.m : ℤ)-u < S.m := by omega
    have eq := value ((S.m : ℤ)-u) zlo zhi
    unfold Carrier.xL at eq
    rw [show (S.m : ℤ)-((S.m : ℤ)-u) = (u : ℤ) by ring,
      show (S.m : ℤ)-u+(R : ℤ) = (w : ℤ) by omega,
      S.ext_nat S.X u w uM wM, H0] at eq
    have mz : (S.m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.hdm
    simp only [Int.cast_sub, Int.cast_natCast, mz, zero_sub] at eq
    norm_num at eq
    simpa only [f, Int.cast_neg, Int.cast_natCast] using eq

/-- Through the first pulse, the previously checked homogeneous comparison
supplies the original probes on the *same* carrier, provided the written
whole-slice profile and physical fit are supplied. -/
theorem Carrier.tied_low_age_probe
    {d p h t R s : ℕ} {f : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (pulse : TiedFirstXPulse S.X S.m (S.m+S.c) R) (Rc : R ≤ S.c)
    (per : Function.Periodic f h) (hp : h ∣ p)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (slice : ∀ u w : ℕ, 0 < u → u < S.m+R → u+w = S.m+R → S.X u w = f (-u))
    (sr : s ≤ R) (t0 : 0 < t) (st : s+t < p) :
    Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p) := by
  have gap := (pulse.target_gap_iff (show S.m+R ≤ S.m+S.c by omega)).2 (le_rfl : R ≤ R)
  have tp : t < p := by omega
  exact G.same_lifts_low per (hp.trans G.p_dvd) support gap slice sr t0 st (by simpa using tp)

/-- The low-age branch uses the true whole-layer slice to produce its probe
and then discharges the tied square on the same changed carrier. -/
theorem Carrier.tied_whole_layer_low_failure
    {d p q h t d' R s : ℕ} [NeZero d] {W : ℤ → HField}
    (S : Carrier HField d) (H0 : S.H = 0) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (R0 : 0 < R) (Rc : R ≤ S.c) (lower : S.Lower R)
    (live : ∃ z : ℤ, -(R : ℤ) < z ∧ z < S.m ∧ S.xL R z ≠ 0)
    (value : ∀ z : ℤ, -(R : ℤ) < z → z < S.m →
      S.xL R z = (S.layer R R0 Rc lower).strip.F (((z-S.H : ℤ) : ZMod d)))
    (period : ∀ x : ZMod d,
      (S.layer R R0 Rc lower).strip.F (x+h) = (S.layer R R0 Rc lower).strip.F x)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (short : S.c-R < h) (sr : s ≤ R)
    (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p) (hs : ¬h ∣ s) (st : s+t < p)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0) :
    ∀ k, k < S.m/p →
      Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
      (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 →
        S.X (S.m-k*p) (s+k*p) = S.X S.m s) := by
  obtain ⟨f, per, slice⟩ := Carrier.tied_slice_of_whole_layer S H0 R0 Rc lower value period
  have pulse := Carrier.tied_first_pulse S R0 lower live
  have probe := Carrier.tied_low_age_probe S G pulse Rc per hp support slice sr t0 st
  exact Carrier.tied_last_square_from_first_failure S G P R0 Rc lower live F short
    t0 ht hp hs support anchor probe

/-- A current-age normalization on the same actual carrier preserves an
earlier first pulse and a two-private first Y failure, establishes the
original probe, and discharges the tied first-failure square. -/
theorem Carrier.tied_normalized_shared_failure
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (G : Guard S.X S.Y S.m S.m 1 p)
    (P : Profile S.Y S.m S.m p q t d' W)
    (pulse : TiedFirstXPulse S.X S.m (S.m+S.c) R) (Rc : R ≤ S.c)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (Rs : R < s)
    (short : S.c-R < h) (t0 : 0 < t) (ht : h ∣ t) (hp : h ∣ p) (hs : ¬h ∣ s)
    (support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0)
    (private_failure : ∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c, i+j = S.m+s ∧
      S.Y i j ≠ 0 ∧ ¬h ∣ i ∧ ¬h ∣ j) :
    ∃ S' : Carrier HField d,
      S'.m = S.m ∧ S'.c = S.c ∧ Changed S.X S.Y S'.X S'.Y ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧ Profile S'.Y S'.m S'.m p q t d' W ∧
      TiedFirstXPulse S'.X S'.m (S'.m+S'.c) R ∧
      TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      ∀ k, k < S'.m/p →
        Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-k*p) ∧
        (0 < k → S'.X (S'.m-k*p) (k*p) ≠ 0 →
          S'.X (S'.m-k*p) (s+k*p) = S'.X S'.m s) := by
  obtain ⟨θ, probeθ⟩ := G.tied_normalize_original_probe P F.positive t0 ht hp hs support anchor
  let S' := S.change θ s F.positive
  have ch : Changed S.X S.Y S'.X S'.Y := by
    change Changed S.X S.Y (substXY (shift θ s) S.X) (substXY (shift θ s) S.Y)
    exact Changed.step θ s F.positive Changed.refl
  have guard' : Guard S'.X S'.Y S'.m S'.m 1 p := by
    change Guard (substXY (shift θ s) S.X) (substXY (shift θ s) S.Y) S.m S.m 1 p
    exact G.tied_shift θ F.positive
  have profile' : Profile S'.Y S'.m S'.m p q t d' W := by
    change Profile (substXY (shift θ s) S.Y) S.m S.m p q t d' W
    exact Changed.tied_profile ch G P
  have changed_lead := Changed.tied_support_anchor ch G (by have := G.three; have := P.tied_wrap_anchor_twice_lt G t0 anchor; omega) support anchor
  have support' : ∀ j ≤ S'.m, S'.Y j (S'.m-j) ≠ 0 → h ∣ j := by
    simpa only [S', Carrier.change] using changed_lead.1
  have anchor' : Guard.layer S'.Y S'.m 0 (S'.m-t) ≠ 0 := by
    simpa only [S', Carrier.change] using changed_lead.2
  have pulse' : TiedFirstXPulse S'.X S'.m (S'.m+S'.c) R := by
    change TiedFirstXPulse (substXY (shift θ s) S.X) S.m (S.m+S.c) R
    exact TiedFirstXPulse.tied_shift_above G pulse Rs θ
  have F' : TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
    change TiedFirstYFailure (substXY (shift θ s) S.Y) S.m (S.m+S.c) h s
    exact TiedFirstYFailure.tied_shift_two_private G F (hp.trans G.p_dvd) support θ private_failure
  have probe' : Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
    change Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) =
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p)
    exact probeθ
  obtain ⟨lower', live'⟩ := Carrier.tied_pulse_raw S' pulse'
  have result := Carrier.tied_last_square_from_first_failure S' guard' profile' pulse'.positive
    (by simpa only [S', Carrier.change] using Rc) lower' live' F'
    (by simpa only [S', Carrier.change] using short) t0 ht hp hs support' anchor' probe'
  exact ⟨S', rfl, rfl, ch, guard', profile', pulse', F', probe', result⟩

end SkewExistenceAyb.Induction
