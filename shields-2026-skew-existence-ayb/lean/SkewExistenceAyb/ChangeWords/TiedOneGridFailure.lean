/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedSharedCarrier

/-! Restart after a first off-grid layer is removed by probe normalization. -/
namespace SkewExistenceAyb.Induction
open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- All actual coefficients through a tested total are on both grid axes. -/
def TiedGridThrough (Y : ℕ → ℕ → HField) (m M h s : ℕ) : Prop :=
  ∀ i ≤ M, ∀ j ≤ M, i+j ≤ m+s → Y i j ≠ 0 → h ∣ i ∧ h ∣ j

/-- No off-grid coefficient occurs through the whole tested span. -/
def TiedGridComplete (Y : ℕ → ℕ → HField) (M h : ℕ) : Prop :=
  ∀ i ≤ M, ∀ j ≤ M, i+j ≤ M → Y i j ≠ 0 → h ∣ i ∧ h ∣ j

/-- If the target-age normalization destroys every off-grid entry of the
first failure, the true grid advances through that entire total. -/
theorem Guard.tied_shift_destroyed_grid {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (F : TiedFirstYFailure Y m M h s)
    (θ : HField)
    (destroyed : ¬∃ i ≤ M, ∃ j ≤ M, i+j = m+s ∧
      substXY (shift θ s) Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    TiedGridThrough (substXY (shift θ s) Y) m M h s := by
  intro i iM j jM total ne
  rcases lt_or_eq_of_le total with earlier | equal
  · have same := substXY_eq_of_lt θ F.positive G.belowY earlier
    apply F.earlier i iM j jM earlier
    rwa [← same]
  · by_contra bad
    have off : ¬h ∣ i ∨ ¬h ∣ j := by tauto
    exact destroyed ⟨i, iM, j, jM, equal, ne, off⟩

/-- After a fully gridded tested total, either the whole span is gridded or
the least actual off-grid Y failure has a strictly greater age. -/
theorem Guard.tied_progress_or_complete {X Y : ℕ → ℕ → HField}
    {m p M h s : ℕ} (G : Guard X Y m m 1 p) (hp : h ∣ p)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (through : TiedGridThrough Y m M h s) :
    TiedGridComplete Y M h ∨ ∃ s', s < s' ∧ TiedFirstYFailure Y m M h s' := by
  classical
  by_cases exists_failure : ∃ i ≤ M, ∃ j ≤ M,
      m < i+j ∧ i+j ≤ M ∧ Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)
  · obtain ⟨s', F⟩ := G.tied_first_Y_failure_of_support hp support exists_failure
    right
    refine ⟨s', ?_, F⟩
    by_contra not_later
    obtain ⟨i, iM, j, jM, total, ne, off⟩ := F.failure
    have grid := through i iM j jM (by omega) ne
    exact off.elim (fun a => a grid.1) (fun b => b grid.2)
  · left
    intro i iM j jM total ne
    by_contra bad
    have off : ¬h ∣ i ∨ ¬h ∣ j := by tauto
    have above : m < i+j := by
      by_contra not_above
      have grid := through i iM j jM (by omega) ne
      exact off.elim (fun a => a grid.1) (fun b => b grid.2)
    exact exists_failure ⟨i, iM, j, jM, above, total, ne, off⟩

/-- The same-carrier data that survive every normalization strictly after the
first X pulse. -/
structure TiedRestartReady {d : ℕ} (S : Carrier HField d)
    (p q h t d' R : ℕ) (W : ℤ → HField) : Prop where
  guard : Guard S.X S.Y S.m S.m 1 p
  profile : Profile S.Y S.m S.m p q t d' W
  pulse : TiedFirstXPulse S.X S.m (S.m+S.c) R
  pulse_fit : R ≤ S.c
  short : S.c-R < h
  tpos : 0 < t
  h_t : h ∣ t
  h_p : h ∣ p
  support : ∀ j ≤ S.m, S.Y j (S.m-j) ≠ 0 → h ∣ j
  anchor : Guard.layer S.Y S.m 0 (S.m-t) ≠ 0

/-- One actual normalization step.  A surviving failure is handled at its
same age; a destroyed failure grids that whole tested total and either ends
the search or produces a strictly later first failure. -/
theorem Carrier.tied_normalization_restart_step
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s)
    (Rs : R < s) (hs : ¬h ∣ s) :
    ∃ θ : HField,
      let S' := S.change θ s F.positive
      Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧
      Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) ∧
      ((TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s ∧
        ∀ k, k < S'.m/p →
          Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-k*p) ∧
          (0 < k → S'.X (S'.m-k*p) (k*p) ≠ 0 →
            S'.X (S'.m-k*p) (s+k*p) = S'.X S'.m s)) ∨
       (TiedGridThrough S'.Y S'.m (S'.m+S'.c) h s ∧
        (∀ i ≤ S.m+S.c, ∀ j ≤ S.m+S.c, i+j = S.m+s → (¬h ∣ i ∨ ¬h ∣ j) →
          S.Y i j = -θ * (((i-s : ℕ) : HField) * S.Y (i-s) j +
            ((j-s : ℕ) : HField) * S.Y i (j-s))) ∧
        (TiedGridComplete S'.Y (S'.m+S'.c) h ∨
          ∃ s', s < s' ∧ TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s'))) := by
  classical
  obtain ⟨θ, probeθ⟩ := D.guard.tied_normalize_original_probe D.profile F.positive
    D.tpos D.h_t D.h_p hs D.support D.anchor
  refine ⟨θ, ?_⟩
  dsimp only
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
  have probe' : Guard.layer S'.Y S'.m s (S'.m-t) = Guard.layer S'.Y S'.m s (S'.m-t-p) := by
    change Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t) =
      Guard.layer (substXY (shift θ s) S.Y) S.m s (S.m-t-p)
    exact probeθ
  change Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧ _ ∧ _
  refine ⟨ch, ready', probe', ?_⟩
  by_cases survives : ∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c, i+j = S.m+s ∧
      substXY (shift θ s) S.Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)
  · left
    have first' : TiedFirstYFailure S'.Y S'.m (S'.m+S'.c) h s := by
      change TiedFirstYFailure (substXY (shift θ s) S.Y) S.m (S.m+S.c) h s
      exact TiedFirstYFailure.tied_shift_if_survives D.guard F θ survives
    refine ⟨first', ?_⟩
    obtain ⟨lower', live'⟩ := Carrier.tied_pulse_raw S' ready'.pulse
    exact Carrier.tied_last_square_from_first_failure S' guard' profile' ready'.pulse.positive
      ready'.pulse_fit lower' live' first' ready'.short ready'.tpos ready'.h_t ready'.h_p
      hs ready'.support ready'.anchor probe'
  · right
    have through : TiedGridThrough S'.Y S'.m (S'.m+S'.c) h s := by
      change TiedGridThrough (substXY (shift θ s) S.Y) S.m (S.m+S.c) h s
      exact D.guard.tied_shift_destroyed_grid F θ survives
    have gauge := (D.guard.tied_failure_destroyed_iff_gauge F.positive θ).1 survives
    exact ⟨through, gauge, guard'.tied_progress_or_complete ready'.h_p ready'.support through⟩

/-- Finite sequences of common changes compose without changing their order. -/
theorem Changed.tied_compose {X Y X' Y' X'' Y'' : ℕ → ℕ → HField}
    (first : Changed X Y X' Y') (second : Changed X' Y' X'' Y'') :
    Changed X Y X'' Y'' := by
  induction second with
  | refl => exact first
  | step θ r hr prior ih => exact Changed.step θ r hr ih

/-- Actual coefficients on both arrays strictly before a tested total agree;
this is stronger than merely preserving their grid support. -/
def TiedBelowSame (X Y X' Y' : ℕ → ℕ → HField) (m s : ℕ) : Prop :=
  ∀ i j, i+j < m+s → X' i j = X i j ∧ Y' i j = Y i j

/-- A current-age normalization leaves both real arrays strictly below
that age unchanged. -/
theorem Guard.tied_shift_below_same {X Y : ℕ → ℕ → HField} {m p s : ℕ}
    (G : Guard X Y m m 1 p) (s0 : 0 < s) (θ : HField) :
    TiedBelowSame X Y (substXY (shift θ s) X) (substXY (shift θ s) Y) m s := by
  intro i j below
  exact ⟨substXY_eq_of_lt θ s0 G.belowX below, substXY_eq_of_lt θ s0 G.belowY below⟩

/-- A restart ends at a fully gridded span, a first failure at a grid age,
or a first failure at an off-grid age whose original probe and tied square
have both been paid. -/
def TiedRestartOutcome {d : ℕ} (S : Carrier HField d) (p h t start : ℕ) : Prop :=
  TiedGridComplete S.Y (S.m+S.c) h ∨
  ∃ s, start ≤ s ∧ TiedFirstYFailure S.Y S.m (S.m+S.c) h s ∧
    (h ∣ s ∨
      (¬h ∣ s ∧
       Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-p) ∧
       ∀ k, k < S.m/p →
        Guard.layer S.Y S.m s (S.m-t) = Guard.layer S.Y S.m s (S.m-t-k*p) ∧
        (0 < k → S.X (S.m-k*p) (k*p) ≠ 0 → S.X (S.m-k*p) (s+k*p) = S.X S.m s)))

/-- Moving the starting lower bound backwards does not alter a restart outcome. -/
theorem TiedRestartOutcome.mono {d p h t a b : ℕ} {S : Carrier HField d}
    (hab : a ≤ b) (out : TiedRestartOutcome S p h t b) : TiedRestartOutcome S p h t a := by
  rcases out with grid | ⟨s, bs, first, result⟩
  · exact Or.inl grid
  · exact Or.inr ⟨s, hab.trans bs, first, result⟩

/-- Well-founded restart through the finite span.  The grid-age branch is
returned separately; each disappearing off-grid failure is passed only to
a strictly later physical failure after all ready data have been preserved. -/
theorem Carrier.tied_restart
    {d p q h t d' R s : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (F : TiedFirstYFailure S.Y S.m (S.m+S.c) h s) (Rs : R < s) :
    ∃ T : Carrier HField d, T.m = S.m ∧ T.H = S.H ∧ T.c = S.c ∧ T.Q = S.Q ∧ T.g = S.g ∧
      Changed S.X S.Y T.X T.Y ∧ TiedRestartReady T p q h t d' R W ∧
      TiedBelowSame S.X S.Y T.X T.Y S.m s ∧ TiedRestartOutcome T p h t s := by
  classical
  by_cases grid_age : h ∣ s
  · exact ⟨S, rfl, rfl, rfl, rfl, rfl, Changed.refl, D, (fun _ _ _ => ⟨rfl, rfl⟩),
      Or.inr ⟨s, le_rfl, F, Or.inl grid_age⟩⟩
  · obtain ⟨θ, step⟩ := Carrier.tied_normalization_restart_step S D F Rs grid_age
    let S' := S.change θ s F.positive
    change Changed S.X S.Y S'.X S'.Y ∧ TiedRestartReady S' p q h t d' R W ∧ _ ∧ _ at step
    have same : TiedBelowSame S.X S.Y S'.X S'.Y S.m s := by
      change TiedBelowSame S.X S.Y (substXY (shift θ s) S.X)
        (substXY (shift θ s) S.Y) S.m s
      exact D.guard.tied_shift_below_same F.positive θ
    obtain ⟨ch, ready, probe, survived | ⟨through, gauge, progress⟩⟩ := step
    · obtain ⟨first, square⟩ := survived
      refine ⟨S', rfl, rfl, rfl, rfl, rfl, ch, ready, same, Or.inr ⟨s, le_rfl, first, Or.inr ?_⟩⟩
      exact ⟨grid_age, probe, square⟩
    · rcases progress with complete | ⟨s', later, next⟩
      · exact ⟨S', rfl, rfl, rfl, rfl, rfl, ch, ready, same, Or.inl complete⟩
      · obtain ⟨T, em, eH, ec, eQ, eg, ch', ready', same', out⟩ :=
          Carrier.tied_restart S' ready next (by omega)
        refine ⟨T, ?_, ?_, ?_, ?_, ?_, Changed.tied_compose ch ch', ready', ?_, ?_⟩
        · simpa only [S', Carrier.change] using em
        · simpa only [S', Carrier.change] using eH
        · simpa only [S', Carrier.change] using ec
        · simpa only [S', Carrier.change] using eQ
        · simpa only [S', Carrier.change] using eg
        · intro i j hij
          have early := same i j hij
          have later' := same' i j (by change i+j < S.m+s'; omega)
          exact ⟨later'.1.trans early.1, later'.2.trans early.2⟩
        · exact TiedRestartOutcome.mono (by omega) out
termination_by S.c - s
decreasing_by
  have fit := next.total_fit
  simp only [Carrier.change] at fit ⊢
  omega

/-- Starting from an actual off-grid coefficient, select the genuine first
failure and either leave its low-age case separate or run the finite
post-pulse restart. -/
theorem Carrier.tied_restart_from_actual_failure
    {d p q h t d' R : ℕ} {W : ℤ → HField}
    (S : Carrier HField d) (D : TiedRestartReady S p q h t d' R W)
    (failure : ∃ i ≤ S.m+S.c, ∃ j ≤ S.m+S.c,
      S.m < i+j ∧ i+j ≤ S.m+S.c ∧ S.Y i j ≠ 0 ∧ (¬h ∣ i ∨ ¬h ∣ j)) :
    ∃ s, TiedFirstYFailure S.Y S.m (S.m+S.c) h s ∧
      (s ≤ R ∨ ∃ T : Carrier HField d,
        T.m = S.m ∧ T.H = S.H ∧ T.c = S.c ∧ T.Q = S.Q ∧ T.g = S.g ∧
        Changed S.X S.Y T.X T.Y ∧ TiedRestartReady T p q h t d' R W ∧
        TiedBelowSame S.X S.Y T.X T.Y S.m s ∧ TiedRestartOutcome T p h t s) := by
  obtain ⟨s, first⟩ := D.guard.tied_first_Y_failure_of_support D.h_p D.support failure
  refine ⟨s, first, ?_⟩
  by_cases low : s ≤ R
  · exact Or.inl low
  · exact Or.inr (Carrier.tied_restart S D first (by omega))

end SkewExistenceAyb.Induction
