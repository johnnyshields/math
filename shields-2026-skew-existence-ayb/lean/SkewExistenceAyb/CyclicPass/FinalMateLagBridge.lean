/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateTerminalRow
import SkewExistenceAyb.History.PitchMotion

/-!
# The true coefficient read behind a missing current-period increment

The table increment is read from two actual opposite-array entries at outputs `v+z` and
`v+n`, where `z=n-u`.  The carrier's terminal zeros are not substituted for these entries.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- The actual two-entry identity for the current table: the two outputs are `v+z` and
`v+n`, and both raw exponents are read on the true side of the `N`-box. -/
theorem final_lagbridge_current_two_entries {F G : Diagram} {N n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (hu : u ≤ n) (_fit : v + n ≤ N) :
    oppositeList (substXY φ (ent h.turn.xM)) N (n - u) (v + u) -
        oppositeList (substXY φ (ent h.turn.xM)) N (n - u) v =
      -(substXY φ (ent h.turn.xM) (v + n) (N - (v + u)) -
        substXY φ (ent h.turn.xM) (v + (n - u)) (N - v)) := by
  unfold oppositeList
  rw [show v + u + (n - u) = v + n by omega,
    substXY_skew φ (ent h.turn.xM) h.turn.ent_skew (N - (v + u)) (v + n),
    substXY_skew φ (ent h.turn.xM) h.turn.ent_skew (N - v) (v + (n - u))]
  ring

/-- A positive-grade completed-table increment is exactly that physical two-entry read
whenever both individual opposite entries fit the true box.  Its carrier product need not
fit, and no missing joint point is filled. -/
theorem final_lagbridge_fitted_two_entries {F G : Diagram} {N p n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hu : u < n) (fit : v + n ≤ N)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) -
        fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v =
      -(substXY φ (ent h.turn.xM) (v + n) (N - (v + u)) -
        substXY φ (ent h.turn.xM) (v + (n - u)) (N - v)) := by
  have read := fittedCompletion_agrees F₀ fitPeriod
  rw [read (n - u) (v + u) (by omega) (by omega) (by omega),
    read (n - u) v (by omega) (by omega) (by omega)]
  exact final_lagbridge_current_two_entries h φ hu.le fit

/-- If both actual output rows lie strictly below the true opposite lag, the current
increment is zero.  This is a lag-row cutoff, not a claimed remaining-width inequality. -/
theorem final_lagbridge_below_opposite_lag {F G : Diagram} {N p n u v T : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hT : 0 < T) (hTN : T ≤ N)
    (low : ∀ i < T, uA h.turn.left i = uA h.turn.right i)
    (hu : u < n) (cut : v + n < T)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v := by
  have rows := final_minimum_substituted_lag_rows h.turn φ hT hTN low
  have e := final_lagbridge_fitted_two_entries (v := v) h φ F₀ hu (by omega) fitPeriod
  rw [rows (v + n) (by omega) (N - (v + u)),
    rows (v + (n - u)) (by omega) (N - v), sub_self, neg_zero] at e
  exact sub_eq_zero.mp e

/-- A real current mover must meet or pass the true opposite lag row.  This is a row cutoff,
not a lower bound on the remaining carrier width. -/
theorem final_lagbridge_mover_meets_opposite_lag {F G : Diagram} {N p n u v T : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hT : 0 < T) (hTN : T ≤ N)
    (low : ∀ i < T, uA h.turn.left i = uA h.turn.right i)
    (hu : u < n)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (move : fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) ≠
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v) :
    T ≤ v + n := by
  by_contra hcut
  exact move (final_lagbridge_below_opposite_lag h φ F₀ hT hTN low hu (by omega) fitPeriod)

/-- Exact contribution of a common substitution beyond a raw physical coefficient. -/
noncomputable def finalLagCorrection (φ : PowerSeries HField) (M : ℕ → ℕ → HField)
    (a b : ℕ) : HField := substXY φ M a b - M a b

/-- The moving current-table increment splits into the actual raw two-entry difference and
the actual substitution-correction difference.  Neither part is assumed zero. -/
theorem final_lagbridge_raw_and_correction {F G : Diagram} {N p n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hu : u < n) (fit : v + n ≤ N)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) -
        fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v =
      -(ent h.turn.xM (v + n) (N - (v + u)) -
        ent h.turn.xM (v + (n - u)) (N - v)) -
      (finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) -
        finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v)) := by
  have e := final_lagbridge_fitted_two_entries h φ F₀ hu fit fitPeriod
  unfold finalLagCorrection
  linear_combination e

/-- Equality of the finite compensated raw windows through the current grade gives equality
of the two genuine raw entries.  The compensating unit and all lower-grade terms are retained
in `sums`. -/
theorem final_lagbridge_raw_from_compensated {F G : Diagram} {N n u v : ℕ}
    (h : Coequal F G N) (hu : u ≤ n) (fit : v + n ≤ N)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (sums : ∀ w ≤ n - u,
      (∑ b ∈ range (N + w - (v + n) + 1), ent h.turn.xM (v + n) b *
          coeff (N + w - (v + n) - b) (wS h.turn.left)) =
        ∑ b ∈ range (N + w - (v + (n - u)) + 1),
          ent h.turn.xM (v + (n - u)) b *
            coeff (N + w - (v + (n - u)) - b) (wS h.turn.left)) :
    ent h.turn.xM (v + n) (N - (v + u)) =
      ent h.turn.xM (v + (n - u)) (N - v) := by
  have unit : coeff 0 (wS h.turn.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
  have e := History.entries_translate (ent h.turn.xM) (fun k => coeff k (wS h.turn.left)) unit
    (n := N) (x := v + (n - u)) (f := u) (v := n - u) (by omega) below
    (fun w hw => by
      simpa [show v + (n - u) + u = v + n by omega,
        show N + w - (v + (n - u)) - u = N + w - (v + n) by omega] using sums w hw)
  simpa [show v + (n - u) + u = v + n by omega,
    show N + (n - u) - (v + (n - u)) - u = N - (v + u) by omega,
    show N - v - u = N - (v + u) by omega,
    show N + (n - u) - (v + (n - u)) = N - v by omega] using e

/-- A substitution flat through the current grade fixes both physical entries and hence pays
the correction comparison.  Flatness is an explicit angular input, not inferred from the
carrier's terminal zeros. -/
theorem final_lagbridge_correction_of_flat {F G : Diagram} {N n u v : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (hu : u ≤ n) (fit : v + n ≤ N)
    (flat : ∀ t, 2 ≤ t → t ≤ n - u + 1 → coeff t φ = 0)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0) :
    finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) =
      finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v) := by
  have e₁ := History.substXY_eq_of_flat h0 h1 (T := n - u + 1) flat
    (M := ent h.turn.xM) (n := N) below (i := v + n) (b := N - (v + u)) (by omega)
  have e₂ := History.substXY_eq_of_flat h0 h1 (T := n - u + 1) flat
    (M := ent h.turn.xM) (n := N) below (i := v + (n - u)) (b := N - v) (by omega)
  simp [finalLagCorrection, e₁, e₂]

/-- The finite compensated window identities follow from exactly the corresponding finite
set of true log-row derivative comparisons.  Positive `v` is essential: it keeps every
derivative letter positive, including at the final grade. -/
theorem final_lagbridge_compensated_of_log_rows {F G : Diagram} {N n u v : ℕ}
    (h : Coequal F G N) (hu : u < n) (v0 : 0 < v) (fit : v + n ≤ N)
    (derivatives : ∀ w ≤ n - u, ∀ a a' : ℕ+,
      (a : ℕ) = v + (n - u) - w → (a' : ℕ) = v + n - w →
      dh a' (logRow h.turn.left h.turn.right (v + n)) =
        dh a (logRow h.turn.left h.turn.right (v + (n - u)))) :
    ∀ w ≤ n - u,
      (∑ b ∈ range (N + w - (v + n) + 1), ent h.turn.xM (v + n) b *
          coeff (N + w - (v + n) - b) (wS h.turn.left)) =
        ∑ b ∈ range (N + w - (v + (n - u)) + 1),
          ent h.turn.xM (v + (n - u)) b *
            coeff (N + w - (v + (n - u)) - b) (wS h.turn.left) := by
  intro w hw
  let a : ℕ+ := ⟨v + (n - u) - w, by omega⟩
  let a' : ℕ+ := ⟨v + n - w, by omega⟩
  have logc : ∀ i, 0 < i →
      coeff i (zlog h.turn.right) - coeff i (zlog h.turn.left) =
        i * logRow h.turn.left h.turn.right i := by
    intro i hi
    unfold logRow
    rw [mul_div_cancel₀]
    exact Nat.cast_ne_zero.2 hi.ne'
  have left := dh_row h.turn a' (by dsimp [a']; omega) (i := v + n)
    (by omega) (by omega) (logc (v + n) (by omega))
  have right := dh_row h.turn a (by dsimp [a]; omega) (i := v + (n - u))
    (by omega) (by omega) (logc (v + (n - u)) (by omega))
  have eq := derivatives w hw a a' rfl rfl
  rw [left, right] at eq
  simpa [show N - (a' : ℕ) = N + w - (v + n) by dsimp [a']; omega,
    show N - (a : ℕ) = N + w - (v + (n - u)) by dsimp [a]; omega] using eq

/-- The exact conditional bridge to the missing table increment: the finite compensated
raw-window identity and the difference of substitution corrections are separate physical
obligations. -/
theorem final_lagbridge_missing_step_of_windows {F G : Diagram} {N p n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hu : u < n) (fit : v + n ≤ N)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (sums : ∀ w ≤ n - u,
      (∑ b ∈ range (N + w - (v + n) + 1), ent h.turn.xM (v + n) b *
          coeff (N + w - (v + n) - b) (wS h.turn.left)) =
        ∑ b ∈ range (N + w - (v + (n - u)) + 1),
          ent h.turn.xM (v + (n - u)) b *
            coeff (N + w - (v + (n - u)) - b) (wS h.turn.left))
    (correction : finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) =
      finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v)) :
    fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v := by
  have raw := final_lagbridge_raw_from_compensated h hu.le fit below sums
  have e := final_lagbridge_raw_and_correction h φ F₀ hu fit fitPeriod
  rw [raw, sub_self, correction, sub_self, neg_zero, sub_zero] at e
  exact sub_eq_zero.mp e

/-- Exact finite derivative-and-correction exit for a positive missing representative.
The derivative comparisons are only those indexed by `0≤w≤n-u`, not an assumed period
of the current list. -/
theorem final_lagbridge_missing_step_of_log_rows {F G : Diagram} {N p n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hu : u < n) (v0 : 0 < v) (fit : v + n ≤ N)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (derivatives : ∀ w ≤ n - u, ∀ a a' : ℕ+,
      (a : ℕ) = v + (n - u) - w → (a' : ℕ) = v + n - w →
      dh a' (logRow h.turn.left h.turn.right (v + n)) =
        dh a (logRow h.turn.left h.turn.right (v + (n - u))))
    (correction : finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) =
      finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v)) :
    fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v := by
  exact final_lagbridge_missing_step_of_windows h φ F₀ hu fit fitPeriod below
    (final_lagbridge_compensated_of_log_rows h hu v0 fit derivatives) correction

/-- A genuine positive moving residue forces a failure of at least one precise physical
bridge: a finite raw log-row derivative comparison or the actual substitution-correction
comparison. -/
theorem final_lagbridge_mover_requires_physical_defect {F G : Diagram} {N p n u v : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hu : u < n) (v0 : 0 < v) (fit : v + n ≤ N)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (move : fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) ≠
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v) :
    (∃ w, w ≤ n - u ∧ ∃ a a' : ℕ+,
      (a : ℕ) = v + (n - u) - w ∧ (a' : ℕ) = v + n - w ∧
      dh a' (logRow h.turn.left h.turn.right (v + n)) ≠
        dh a (logRow h.turn.left h.turn.right (v + (n - u)))) ∨
    finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) ≠
      finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v) := by
  classical
  by_cases corr : finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) =
      finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v)
  swap
  · exact Or.inr corr
  left
  by_contra no
  have derivatives : ∀ w ≤ n - u, ∀ a a' : ℕ+,
      (a : ℕ) = v + (n - u) - w → (a' : ℕ) = v + n - w →
      dh a' (logRow h.turn.left h.turn.right (v + n)) =
        dh a (logRow h.turn.left h.turn.right (v + (n - u))) := by
    intro w hw a a' ha ha'
    by_contra hd
    exact no ⟨w, hw, a, a', ha, ha', hd⟩
  exact move (final_lagbridge_missing_step_of_log_rows h φ F₀ hu v0 fit fitPeriod below derivatives corr)

/-- The two exact physical failures that can account for a positive moving residue. -/
def FinalLagBridgeDefect {F G : Diagram} {N : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (n u v : ℕ) : Prop :=
  (∃ w, w ≤ n - u ∧ ∃ a a' : ℕ+,
    (a : ℕ) = v + (n - u) - w ∧ (a' : ℕ) = v + n - w ∧
    dh a' (logRow h.turn.left h.turn.right (v + n)) ≠
      dh a (logRow h.turn.left h.turn.right (v + (n - u)))) ∨
  finalLagCorrection φ (ent h.turn.xM) (v + n) (N - (v + u)) ≠
    finalLagCorrection φ (ent h.turn.xM) (v + (n - u)) (N - v)

/-- A stationary-mate mover supplies a **positive** physically unfitted current residue,
whose individual opposite entries still fit and which must carry the exact derivative or
substitution defect.  Two-residue frequency support rules out losing the sole witness at
the literal axis. -/
theorem final_lagbridge_unfitted_mover_defect {F G : Diagram} {N p n u r b : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p) (hu : u < n)
    (strict : ∀ a c, a + c < N → substXY φ (ent h.xM) a c ≠ 0 → p ∣ a ∧ p ∣ c)
    (fitR : r ≤ N) (roff : ¬ p ∣ r)
    (active : carrierList (substXY φ (ent h.xM)) N u r ≠ 0)
    (mate : ∀ a, fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (a + (N - r)) =
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) a)
    (positive : PositiveBox (substXY φ (ent h.xM))
      (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) N p n u)
    (fitPeriod : ∀ z a, 0 < z → z ≤ n → z + (a + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (a + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z a)
    (below : ∀ a c, a + c < N → ent h.turn.xM a c = 0)
    (move : fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (b + u) ≠
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) b) :
    ∃ v, 0 < v ∧ v < listPeriod (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u)) ∧
      N < r + v + n ∧
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) (v + u) ≠
        fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ (n - u) v ∧
      FinalLagBridgeDefect h φ n u v := by
  let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
  have per := fittedCompletion_periodic (substXY φ (ent h.turn.xM)) N p F₀ (n - u)
  have Kle : listPeriod (W (n - u)) ≤ p := by
    exact Nat.le_of_dvd hp (listPeriod_dvd (W (n - u)) per)
  dsimp [W] at Kle
  obtain ⟨v, w, vK, wK, ne, vm, wm, vover, wover⟩ :=
    final_frequency_two_unfitted hp pN hu strict per fitR roff active mate positive move
  by_cases v0 : 0 < v
  · refine ⟨v, v0, vK, vover, vm, ?_⟩
    exact final_lagbridge_mover_requires_physical_defect h φ F₀ hu v0 (by omega) fitPeriod below vm
  · have w0 : 0 < w := by omega
    refine ⟨w, w0, wK, wover, wm, ?_⟩
    exact final_lagbridge_mover_requires_physical_defect h φ F₀ hu w0 (by omega) fitPeriod below wm

/-- A real matched owner opening at the **cost** `u`, with its transformed gauge trivial
through the current grade, gives the missing `u`-step from one fitted proper-conjugation
identity.  The owner and gauge are explicit physical hypotheses, not an assumed cyclic step. -/
theorem final_lagbridge_matched_owner_step {F G A B : Diagram} {N p n u v L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (v0 : 0 < v)
    (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := B) h.turn u L)
    (gauge : ∀ s, 0 < s → s ≤ n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  have item := Closeout.substituted_item hθ reach M
  have e := item.conj (j := v) (w := n - u) v0 (by omega)
  rw [sum_eq_single 0] at e
  · simp only [item.nu0, one_mul, Nat.add_zero, Nat.sub_zero] at e
    unfold Closeout.substRx at e
    rw [small_reads_subst_eq, small_reads_subst_eq,
      show u + v + (n - u) = v + n by omega,
      show u + v = v + u by omega] at e
    have cur := final_lagbridge_fitted_two_entries (v := v) h (PowerSeries.X * θ) F₀ hu fit fitPeriod
    rw [e, neg_zero] at cur
    exact sub_eq_zero.mp cur
  · intro s hs sne
    have := mem_range.mp hs
    rw [gauge s (Nat.pos_of_ne_zero sne) (by omega), zero_mul]
  · intro hbad
    exact (hbad (mem_range.mpr (by omega))).elim

/-- The genuine matched-owner coefficient identity at the current grade.  Only gauge
coefficients strictly below `n-u` are cleared; the current coefficient remains as an
explicit multiplier of the two actual leading entries. -/
theorem final_lagbridge_matched_owner_price {F G A B : Diagram} {N p n u v L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (v0 : 0 < v)
    (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := B) h.turn u L)
    (gaugeEarlier : ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) -
        fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v =
      coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.left)) *
        (substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) -
          substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v)) := by
  have item := Closeout.substituted_item hθ reach M
  have e := item.conj (j := v) (w := n - u) v0 (by omega)
  rw [sum_range_succ, sum_eq_single 0] at e
  rotate_left
  · intro s hs sne
    have hs' := mem_range.mp hs
    rw [gaugeEarlier s (Nat.pos_of_ne_zero sne) hs', zero_mul]
  · intro hbad
    exact (hbad (mem_range.mpr (by omega))).elim
  simp only [item.nu0, one_mul, Nat.add_zero, Nat.sub_zero] at e
  unfold Closeout.substRx at e
  simp only [small_reads_subst_eq] at e
  have cur := final_lagbridge_fitted_two_entries (v := v) h (PowerSeries.X * θ) F₀ hu fit fitPeriod
  have e' : substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + u)) -
        substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + (n - u)) (N - v) +
      coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.left)) *
        (substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) -
          substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v)) = 0 := by
    simpa only [show u + v + (n - u) = v + n by omega,
      show u + v = v + u by omega, show v + u + (n - u) = v + n by omega,
      Nat.add_sub_cancel_right] using e
  linear_combination cur - e'

/-- At every strictly earlier positive grade, the actual minimum makes the cost `u` a
period.  This transfers the two real owner entries without asserting the current-grade step. -/
theorem final_lagbridge_earlier_u_transfer {F G : Diagram} {N p n u r k v : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (pN : p ∣ N) (hu : u < n) (k0 : 0 < k) (kz : k < n - u)
    (fitCarrier : r + u ≤ N) (fitEntries : u + v + k ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    Closeout.substRx θ h.turn (u + v + k) (u + v) =
      Closeout.substRx θ h.turn (v + k) v := by
  let W := fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
  have Lp : periodLCM (fun z => listPeriod (W z)) (n - u) ∣ p :=
    actual_periodLCM_dvd W (n - u) p (fun z _ => fittedCompletion_periodic _ _ _ _ z)
  have axes := carrier_two_axes (substXY_skew (PowerSeries.X * θ) (ent h.xM) h.ent_skew)
    pN Lp minimum rfl hu.le fitCarrier roff soff active
  have kL : listPeriod (W k) ∣ periodLCM (fun z => listPeriod (W z)) (n - u) :=
    period_dvd_periodLCM _ kz
  have pu : ∀ b, W k (b + u) = W k b :=
    periodic_of_dvd (listPeriod_periodic (W k)) (kL.trans axes.2)
  have realRead := fittedCompletion_agrees F₀ fitPeriod
  have firstRead := realRead k (u + v) k0 (by omega) (by omega)
  have secondRead := realRead k v k0 (by omega) (by omega)
  have first := small_reads_rx_opposite (b := u + v) (k := k) h θ
  have second := small_reads_rx_opposite (b := v) (k := k) h θ
  rw [show u + v + k = (u + v) + k by omega, first, second, ← firstRead, ← secondRead,
    show u + v = v + u by omega]
  change -W k (v + u) = -W k v
  rw [pu]

/-- For a real matched cost-owner, the minimum and earlier measured grades clear its
transformed gauge strictly before the current grade, provided that grade is at most `d`.
No current-grade period is used. -/
theorem final_lagbridge_owner_earlier_gauge {F G A C : Diagram} {N p n u r d L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (zd : n - u ≤ d)
    (fitCarrier : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 a = B a)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := C) h.turn u L)
    (wide : p ≤ L) :
    ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) = 0 := by
  let W := fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
  have periodP : ∀ z a, W z (a + p) = W z a := fittedCompletion_periodic _ _ _ _
  have du := final_frequency_minimum_cost_floor
    (substXY_skew (PowerSeries.X * θ) (ent h.xM) h.ent_skew) pN periodP periodD minimum
    hu fitCarrier roff soff active
  have perD : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [W, periodD] using listPeriod_periodic (W 0) a
  have profile := final_regular_profile_of_initial hd perD B initial
  let C₀ : ZMod d → HField := fun x => -B x
  have oddC : ∀ x, C₀ (-x) = -C₀ x := by
    intro x
    simp only [C₀, odd, neg_neg]
  have leastC : ∀ s, (∀ x, C₀ (x + s) = C₀ x) → s = 0 := by
    intro s hs
    apply least s
    intro x
    exact neg_injective (hs x)
  have realProfile : ∀ b, 0 < b → b < N → (b < L ∨ u < b ∧ b < u + L) → ¬ d ∣ b →
      W 0 b = -C₀ b := by
    intro b _ _ _ boff
    simpa [C₀] using profile b boff
  have realRead := small_reads_leading_private h θ F₀ hp hdp C₀ base step realProfile
  have ownerEnd : u + L < N := h.turn.span_left ▸ M.left.lt_span
  have tests := small_opening_tests_from_private h.turn hd (s := n - u - 1) (by omega)
    h2 wide ownerEnd du C₀ oddC leastC realRead (fun k l k0 kbound l0 ld loff => by
      apply final_lagbridge_earlier_u_transfer h F₀ pN hu k0 (by omega) fitCarrier (by omega)
        roff soff active minimum fitPeriod)
  have gauge := small_opening_prefix h.turn hθ reach M tests
  intro s s0 sz
  exact gauge s s0 (by omega)

/-- A true moving current coefficient through a matched cost-owner forces both its current
gauge coefficient and the difference of the two **actual** leading entries to be nonzero. -/
theorem final_lagbridge_matched_owner_mover {F G A B : Diagram} {N p n u v L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (v0 : 0 < v)
    (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := B) h.turn u L)
    (gaugeEarlier : ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (move : fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) ≠
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v) :
    coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.left)) ≠ 0 ∧
      substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) ≠
        substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v) := by
  have price := final_lagbridge_matched_owner_price h F₀ hθ hu v0 fit ownerFit reach M gaugeEarlier
    fitPeriod
  have nz : coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.left)) *
      (substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) -
        substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v)) ≠ 0 := by
    rw [← price]
    exact sub_ne_zero.mpr move
  exact ⟨(mul_ne_zero_iff.mp nz).1, sub_ne_zero.mp (mul_ne_zero_iff.mp nz).2⟩

/-- If the two actual leading samples in the owner price are private and the weight is on
the leading `d`-period, they agree.  This closes that fitted owner subcase without assuming
a current-grade cyclic step. -/
theorem final_lagbridge_owner_d_weight_exit {F G A B : Diagram} {N p n u v L d : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (hθ : PowerSeries.constantCoeff θ = 1)
    (hu : u < n) (v0 : 0 < v) (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := B) h.turn u L)
    (gaugeEarlier : ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) = 0)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (dn : d ∣ n) (voff : ¬ p ∣ v) (vnoff : ¬ p ∣ v + n)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  let Y := substXY (PowerSeries.X * θ) (ent h.turn.xM)
  let W := fittedCompletion Y N p F₀
  have privateRead := fittedCompletion_private F₀ hp base step
  have per : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [W, Y, periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) a
  have level := periodic_of_dvd per dn v
  have rawLevel : oppositeList Y N 0 (v + n) = oppositeList Y N 0 v := by
    rw [← privateRead (v + n) (by omega) vnoff, ← privateRead v (by omega) voff]
    exact level
  have skew := substXY_skew (PowerSeries.X * θ) (ent h.turn.xM) h.turn.ent_skew
  have leading : Y (v + n) (N - (v + n)) = Y v (N - v) := by
    unfold oppositeList at rawLevel
    simp only [Nat.add_zero] at rawLevel
    have s1 : Y (v + n) (N - (v + n)) = -Y (N - (v + n)) (v + n) :=
      skew (v + n) (N - (v + n))
    have s0 : Y v (N - v) = -Y (N - v) v := skew v (N - v)
    rw [s1, s0, rawLevel]
  have price := final_lagbridge_matched_owner_price h F₀ hθ hu v0 fit ownerFit reach M gaugeEarlier
    fitPeriod
  change W (n - u) (v + u) - W (n - u) v = _ at price
  rw [show substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) = Y (v + n) (N - (v + n)) from rfl,
    show substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v) = Y v (N - v) from rfl,
    leading, sub_self, mul_zero] at price
  exact sub_eq_zero.mp price

/-- In the `d ∣ n` owner exit with `n-u≤d`, the minimum forces the current grade to be
exactly `d`; the exit is a sharp boundary case, not a general `n-u<d` argument. -/
theorem final_lagbridge_d_weight_is_boundary {X W : ℕ → ℕ → HField}
    {N p n u r d : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N)
    (periodP : ∀ z a, W z (a + p) = W z a) (periodD : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p)
    (hu : u < n) (zd : n - u ≤ d) (fit : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u) (active : carrierList X N u r ≠ 0)
    (dn : d ∣ n) : n - u = d := by
  have du := final_frequency_minimum_cost_floor skX pN periodP periodD minimum hu fit roff soff active
  have dz : d ∣ n - u := Nat.dvd_sub dn du
  have hle := Nat.le_of_dvd (show 0 < n - u by omega) dz
  omega

/-- Actual cost-owner exit: the minimum derives the earlier transformed-gauge vanishing,
and the real private leading reads kill the current increment when `d ∣ n`. -/
theorem final_lagbridge_actual_owner_d_weight_exit {F G A C : Diagram}
    {N p n u r v L d : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (zd : n - u ≤ d)
    (fitCarrier : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 a = B a)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := C) h.turn u L)
    (wide : p ≤ L) (v0 : 0 < v) (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (dn : d ∣ n) (voff : ¬ p ∣ v) (vnoff : ¬ p ∣ v + n) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  have gauge := final_lagbridge_owner_earlier_gauge h F₀ hp pN hd h2 hdp hθ hu zd fitCarrier
    roff soff active minimum periodD B odd least initial base step fitPeriod reach M wide
  exact final_lagbridge_owner_d_weight_exit h F₀ hp hθ hu v0 fit ownerFit reach M gauge periodD dn
    voff vnoff base step fitPeriod

end SkewExistenceAyb.CyclicPass
