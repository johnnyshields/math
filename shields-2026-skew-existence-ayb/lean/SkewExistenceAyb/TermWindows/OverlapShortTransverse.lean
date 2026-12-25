/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapShortLagMate

/-! # The first unpaid paired lag tests -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers
  SkewExistenceAyb.FirstGrid SkewExistenceAyb.LagMarker SkewExistenceAyb.Coefficient
open PowerSeries (coeff)

/-- The actual vertical and transverse entries at the first unpaid grade. The earlier
marker supplies flatness only through coefficient `w`; `short` is the genuine raw-column
condition used by the vertical test, and is not inferred from the current grade. -/
theorem marker_first_unpaid_paired
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w) (fit : t + w ≤ N)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (short : ∀ q, q + w ≤ n - t → ent h.xM (t + w) q = 0) :
    substXY φ (ent h.xM) (t + w) (n - t) =
        ent h.xM (t + w) (n - t) + (t : HField) * coeff (w + 1) φ * ent h.xM t (n - t) ∧
    substXY φ (ent h.xM) t (n - t + w) =
        ent h.xM t (n - t + w) + ((n - t : ℕ) : HField) * coeff (w + 1) φ *
          ent h.xM t (n - t) := by
  have room := step.room
  have td := step.b_le
  have t0 := step.t_pos
  have flat : ∀ r, 2 ≤ r → r ≤ w → coeff r φ = 0 :=
    (marker_tests_through_previous_grade h span step).1
  have nroom : t + e ≤ N := step.room
  have hshort : ∀ q, q + w ≤ N - (t + e) → ent h.xM (t + w) q = 0 := by
    intro q hq
    apply short q
    omega
  have hlast : ∀ a < N - (t + e), ent h.xM t a = 0 := by
    intro a ha
    apply last a
    omega
  have v := LagMarker.vertical_short h (D := t) (m := t + e) (j := w)
    t0 (by omega) (by omega) (by omega) (by omega) step.lag_low hlast hshort
    step.constant step.linear flat
  have eq : N - (t + e) = n - t := by omega
  rw [eq] at v
  exact ⟨v, marker_first_unpaid_transverse h span ew step last⟩

/-- Eliminating the fresh tangent between the two *actual* current marker entries leaves
one raw weighted relation. The vertical test alone does not set the transverse entry to zero. -/
theorem marker_vertical_transverse_relation
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w) (fit : t + w ≤ N)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (short : ∀ q, q + w ≤ n - t → ent h.xM (t + w) q = 0) :
    (t : HField) * substXY φ (ent h.xM) t (n - t + w) -
      ((n - t : ℕ) : HField) * substXY φ (ent h.xM) (t + w) (n - t) =
    (t : HField) * ent h.xM t (n - t + w) -
      ((n - t : ℕ) : HField) * ent h.xM (t + w) (n - t) := by
  obtain ⟨v, htr⟩ := marker_first_unpaid_paired h span ew fit step last short
  linear_combination (t : HField) * htr - ((n - t : ℕ) : HField) * v

/-- With the genuine current vertical test, the transverse test is exactly the corresponding
raw weighted relation. This is the first additional physical condition, not a conclusion
inferred by extending the marker. -/
theorem marker_transverse_iff_raw_relation
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (span : N = n + e) (ew : e < w) (fit : t + w ≤ N)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (short : ∀ q, q + w ≤ n - t → ent h.xM (t + w) q = 0)
    (vertical : substXY φ (ent h.xM) (t + w) (n - t) = 0) :
    substXY φ (ent h.xM) t (n - t + w) = 0 ↔
      (t : HField) * ent h.xM t (n - t + w) =
        ((n - t : ℕ) : HField) * ent h.xM (t + w) (n - t) := by
  have rel := marker_vertical_transverse_relation h span ew fit step last short
  rw [vertical, mul_zero, sub_zero] at rel
  have tne : (t : HField) ≠ 0 := Nat.cast_ne_zero.2 step.t_pos.ne'
  constructor
  · intro zero
    rw [zero, mul_zero] at rel
    exact sub_eq_zero.mp rel.symm
  · intro raw
    rw [raw, sub_self] at rel
    exact (mul_eq_zero.mp rel).resolve_left tne

/-- At the physical projected probe the lag-mate difference, the genuine current vertical
test, and the first raw marker discrepancy satisfy one exact equation. The far entry is
kept as a separate actual coefficient. -/
theorem Cycle.marker_projected_first_relation [CharZero HField]
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {n e δ d t p L Q w : ℕ}
    {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.xM)) n e d δ d t p L f F)
    (T : Sites X n d p Q) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X (substXY φ (ent h.xM)) n e d δ d t p w (w - (d - δ)))
    (span : N = n + e) (ew : e < w) (fit : t + w ≤ N)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (short : ∀ q, q + w ≤ n - t → ent h.xM (t + w) q = 0) :
    (t : HField) * X (n - d - Q) Q *
        substXY φ (ent h.xM) (t + Q) (n - t + w - Q) -
      (t : HField) * tabC (substXY φ (ent h.xM)) n 0 t *
        (tabX X n d w (d + Q) - tabX X n d w d) =
      X (n - d - Q) Q *
        (((n - t : ℕ) : HField) * substXY φ (ent h.xM) (t + w) (n - t) +
          (t : HField) * ent h.xM t (n - t + w) -
          ((n - t : ℕ) : HField) * ent h.xM (t + w) (n - t)) := by
  have measured := S.short_lag_mate_measured T wR wd E
  have marker := marker_vertical_transverse_relation h span ew fit step last short
  linear_combination (t : HField) * measured + X (n - d - Q) Q * marker

/-- The vertical test and an independent raw weighted marker equality pay the transverse
zero; the far physical row remains a separate unknown in the projected equation. -/
theorem Cycle.marker_projected_transverse [CharZero HField]
    {A B : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {n e δ d t p L Q w : ℕ}
    {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.xM)) n e d δ d t p L f F)
    (T : Sites X n d p Q) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X (substXY φ (ent h.xM)) n e d δ d t p w (w - (d - δ)))
    (span : N = n + e) (ew : e < w) (fit : t + w ≤ N)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (short : ∀ q, q + w ≤ n - t → ent h.xM (t + w) q = 0)
    (vertical : substXY φ (ent h.xM) (t + w) (n - t) = 0)
    (raw : (t : HField) * ent h.xM t (n - t + w) =
      ((n - t : ℕ) : HField) * ent h.xM (t + w) (n - t)) :
    substXY φ (ent h.xM) t (n - t + w) = 0 ∧
      X (n - d - Q) Q * substXY φ (ent h.xM) (t + Q) (n - t + w - Q) =
        tabC (substXY φ (ent h.xM)) n 0 t *
          (tabX X n d w (d + Q) - tabX X n d w d) := by
  have zero := (marker_transverse_iff_raw_relation h span ew fit step last short vertical).2 raw
  have measured := S.short_lag_mate_measured T wR wd E
  rw [zero, sub_zero] at measured
  exact ⟨zero, measured⟩

/-- The genuine first-coefficient marker comparison pays the transverse zero when its
quotient relation is supplied independently. The primitive first-discrepancy theorem also
uses the vertical integrality and all earlier quotient zeros. -/
theorem marker_transverse_of_independent_first_coefficient
    {A B P Z : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (spanEq : N = n + e) (ew : e < w)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z) (sameSpan : span P = span Z)
    (gap : t < n - t)
    (earlier : ∀ j, 0 < j → j < w → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (amplitude : ent h.xM t (n - t + w) =
      ent h.xM t (n - t) * coeff w (uS hZ * (uS hP)⁻¹))
    (independent : coeff w (uS hZ * (uS hP)⁻¹) =
      -(((n - t : ℕ) : HField) * coeff (w + 1) φ))
    (verticalIntegral : GaussIntegral ((t : HField) * coeff (w + 1) φ)) :
    substXY φ (ent h.xM) t (n - t + w) = 0 := by
  have θ0 : coeff (w + 1) φ = 0 :=
    LagMarker.first_discrepancy hP hZ sameSpan step.t_pos (by omega) gap earlier independent
      verticalIntegral
  have raw0 : ent h.xM t (n - t + w) = 0 := by
    rw [amplitude, independent, θ0, mul_zero, neg_zero, mul_zero]
  exact (marker_transverse_iff_raw h spanEq ew step last θ0).2 raw0

/-- With a true marker amplitude, the independent quotient relation required by the
first-discrepancy theorem is exactly the missing current transverse test. It is therefore
not supplied by the earlier marker alone. -/
theorem marker_first_coefficient_iff_transverse
    {A B P Z : Diagram} {N : ℕ} (h : Coequal A B N) {φ : PowerSeries HField}
    {n e d t w : ℕ} (spanEq : N = n + e) (ew : e < w)
    (step : ShortStep h φ t e d (w - 1))
    (last : ∀ a < n - t, ent h.xM t a = 0)
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (pivot : ent h.xM t (n - t) ≠ 0)
    (amplitude : ent h.xM t (n - t + w) =
      ent h.xM t (n - t) * coeff w (uS hZ * (uS hP)⁻¹)) :
    substXY φ (ent h.xM) t (n - t + w) = 0 ↔
      coeff w (uS hZ * (uS hP)⁻¹) =
        -(((n - t : ℕ) : HField) * coeff (w + 1) φ) := by
  rw [marker_first_unpaid_transverse h spanEq ew step last, amplitude]
  constructor
  · intro hzero
    have prod : ent h.xM t (n - t) *
        (coeff w (uS hZ * (uS hP)⁻¹) + ((n - t : ℕ) : HField) * coeff (w + 1) φ) = 0 := by
      linear_combination hzero
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp prod).resolve_left pivot)
  · intro relation
    rw [relation]
    ring

end SkewExistenceAyb.TermWindows
