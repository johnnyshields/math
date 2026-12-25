/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapShortPrePeriod
import SkewExistenceAyb.FirstGrid.PostRows

/-! # The two actual entries of the short lag mate -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers
  SkewExistenceAyb.FirstGrid
open PowerSeries (coeff)

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e δ d t p L Q w : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- At the two fitted physical entries, the genuine below-lag split says the anchor defect
is exactly their measured difference. -/
theorem Cycle.short_lag_mate_measured [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    X (n - d - Q) Q *
        (Y (t + Q) (n - t + w - Q) - Y t (n - t + w)) =
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have δd' := S.band.δ_le
  have left : tabC Y n w ((t : ℤ) - w) = -Y t (n - t + w) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - (t - w)).toNat = n - t + w := by omega
    have h2 : ((t : ℤ) - w + w).toNat = t := by omega
    rw [h1, h2, S.band.Y_skew]
  have right : tabC Y n w ((t : ℤ) - w + Q) =
      -Y (t + Q) (n - t + w - Q) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - (t - w + Q)).toNat = n - t + w - Q := by omega
    have h2 : ((t : ℤ) - w + Q + w).toNat = t + Q := by omega
    rw [h1, h2, S.band.Y_skew]
  have h := S.short_ungauged_below_lag_balance T wR wd E
  rw [left, right] at h
  linear_combination h

/-- The marker's two current-grade physical tests would settle the short anchor, but they
are stated as explicit extra hypotheses rather than deduced from the lower bands. -/
theorem Cycle.short_anchor_of_marker_tests [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (transverse : Y t (n - t + w) = 0)
    (far : Y (t + Q) (n - t + w - Q) = 0) :
    tabX X n d w (d + Q) = tabX X n d w d := by
  apply (S.short_old_anchor_iff_lag_mate T wR wd E).2
  rw [transverse, far]

/-- The actual first-and-last-power input settles every transverse test strictly before
`w`, and flattens the same substitution to that order. It does not include grade `w`. -/
theorem marker_tests_through_previous_grade
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ}
    (span : N = n + e) (step : ShortStep h φ t e d (w - 1)) :
    (∀ r, 2 ≤ r → r ≤ w → coeff r φ = 0) ∧
      ∀ j, 0 < j → j < w → substXY φ (ent h.xM) t (n - t + j) = 0 := by
  have room := step.room
  refine ⟨fun r r0 rw' => step.rows.1 r r0 (by omega), ?_⟩
  intro j j0 jw
  apply step.grades j t (n - t + j) j0 (by omega)
  omega

/-- At the first unpaid order, the marker's actual triangular transverse identity identifies
the missing lag entry as the raw current coefficient plus the fresh tangent times the real pivot.
The hypotheses below are exactly the marker's lower-row and lower-column input; no current
grade is assumed. -/
theorem marker_first_unpaid_transverse
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0) :
    substXY φ (ent h.xM) t (n - t + w) =
      ent h.xM t (n - t + w) +
        ((n - t : ℕ) : HField) * coeff (w + 1) φ * ent h.xM t (n - t) := by
  have room := step.room
  have t0 := step.t_pos
  have flat : ∀ r, 2 ≤ r → r ≤ w → coeff r φ = 0 :=
    (marker_tests_through_previous_grade h span step).1
  have hlast : ∀ a < N - (t + e), ent h.xM t a = 0 := by
    intro a ha
    apply last a
    omega
  have h := SkewExistenceAyb.Coefficient.transverse_entry h (D := t) (m := t + e) (j := w)
    t0 (by omega) (by omega) step.lag_low hlast step.constant step.linear flat
  have eq : N - (t + e) = n - t := by omega
  rwa [eq] at h

/-- If the fresh tangent is known to be zero by an independent marker argument, the unpaid
transverse comparison is exactly the raw lag-row coefficient. -/
theorem marker_transverse_iff_raw
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0) (flat : coeff (w + 1) φ = 0) :
    substXY φ (ent h.xM) t (n - t + w) = 0 ↔ ent h.xM t (n - t + w) = 0 := by
  rw [marker_first_unpaid_transverse h span ew step last, flat, mul_zero, zero_mul, add_zero]

/-- If the full current grade has already been obtained independently, the two-power marker
gives the current substitution coefficient and whole next row. This stronger input includes
both the current transverse and vertical tests; neither is inferred from prior grades. -/
theorem marker_current_tests_force_flat
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w) (wd : w < d)
    (step : ShortStep h φ t e d (w - 1))
    (newGrades : ∀ a b, a + b = n + w → substXY φ (ent h.xM) a b = 0) :
    coeff (w + 1) φ = 0 ∧
      (∀ q ≤ N, substXY φ (ent h.xM) (t + w) q = 0) := by
  have stepW : ShortStep h φ t e d w :=
    { step with
      e_le := by omega
      l_lt := wd
      grades := fun g a b g0 gw total => by
        rcases gw.lt_or_eq with lt | eq
        · exact step.grades g a b g0 (by omega) total
        · subst g
          exact newGrades a b (by omega) }
  have flat := stepW.rows
  exact ⟨flat.1 (w + 1) (by omega) le_rfl, (flat.2 w (by omega) le_rfl).2⟩

/-- Through the marker range the exact extra input needed to upgrade the previously
settled marker is the zero of the current physical grade; the existing marker does not
create that grade from the prior ones. -/
theorem marker_upgrade_iff_current_grade
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w) (wd : w < d)
    (step : ShortStep h φ t e d (w - 1)) :
    Nonempty (ShortStep h φ t e d w) ↔
      ∀ a b, a + b = n + w → substXY φ (ent h.xM) a b = 0 := by
  constructor
  · rintro ⟨up⟩ a b total
    exact up.grades w a b (by omega) le_rfl (by omega)
  · intro current
    exact ⟨{ step with
      e_le := by omega
      l_lt := wd
      grades := fun g a b g0 gw total => by
        rcases gw.lt_or_eq with lt | eq
        · exact step.grades g a b g0 (by omega) total
        · subst g
          exact current a b (by omega) }⟩

/-- The pre-change lag mate splits into two concrete obligations: the marker's transverse
entry and a zero on the actual far row. The latter lies strictly beyond the short post-row
window, because `Q` is a positive multiple of `p ≥ L > t`. -/
theorem Cycle.marker_gaps_imply_anchor [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (transverse : Y t (n - t + w) = 0)
    (far : Y (t + Q) (n - t + w - Q) = 0) :
    d ≤ Q ∧ t + d ≤ t + Q ∧
      tabX X n d w (d + Q) = tabX X n d w d := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have pQ := Nat.le_of_dvd T.Q_pos T.p_Q
  exact ⟨by omega, by omega, S.short_anchor_of_marker_tests T wR wd E transverse far⟩

/-- An established near-lag zero turns the measured comparison into a single necessary and
sufficient far-row zero. This is a candidate independence premise, not a consequence asserted
from the marker's previous-grade tests. -/
theorem Cycle.short_anchor_iff_far_row_of_transverse [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (transverse : Y t (n - t + w) = 0) :
    (tabX X n d w (d + Q) = tabX X n d w d) ↔
      Y (t + Q) (n - t + w - Q) = 0 := by
  rw [S.short_old_anchor_iff_lag_mate T wR wd E, transverse, eq_comm]

/-- The pre-change stage version pinpoints the same physical far-row condition. -/
theorem Stage.short_anchor_iff_far_row_of_transverse [CharZero K]
    {X' Y' : ℕ → ℕ → K} {N : ℕ}
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F w)
    (NT : N ≤ t + e) (wR : d - δ < w) (wN : w ≤ N) (wd : w < d)
    (transverse : Y' t (n - t + w) = 0) :
    (tabX X' n d w (d + Q) = tabX X' n d w d) ↔
      Y' (t + Q) (n - t + w - Q) = 0 := by
  have E := G.earlier le_rfl NT (by omega) wN
  exact G.cycle.short_anchor_iff_far_row_of_transverse G.sites wR wd E transverse

end SkewExistenceAyb.TermWindows
