/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Continuation
import SkewExistenceAyb.Shifted.BoxProducts

/-!
# The width-zero lag marker in the equal-head argument

The column `D` in the paper is `N-D` in the matrix indexing.  The vertical identity is
written before the integrality argument; its physical and substituted entries are distinct.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {F G : Diagram} {N D : ℕ}

/-- At width zero, the vertical zero gives the actual physical row/column identity
`[X]_(D+j,D) = -D θ_j [X]_(D,D)`.  Here the paper's second coordinate is
reversed relative to `ent`. -/
theorem small_regular_vertical_identity (h : Coequal F G N) {j : ℕ}
    (hD : 0 < D) (hDN : D ≤ N) (hj : 0 < j) (hjN : D + j ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (last : ∀ a < N - D, ent h.xM D a = 0)
    (short : ∀ q, q + j ≤ N - D → ent h.xM (D + j) q = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0)
    (test : substXY φ (ent h.xM) (D + j) (N - D) = 0) :
    ent h.xM (D + j) (N - D) =
      -((D : HField) * coeff (j + 1) φ * ent h.xM D (N - D)) := by
  have e := vertical_short h hD (m := D) le_rfl hDN hj hjN low last short h0 h1 flat
  rw [test] at e
  linear_combination -e

/-- Width-zero marker induction.  The explicit `opening` input is the proper gauge comparison:
for each possible first motion it supplies the two actual connected words and identifies their
first input quotient discrepancy as `-Q θ_j`.  Its lower coefficients must vanish.  The
marker itself supplies integrality of `D θ_j` and then both whole rows. -/
theorem small_regular_marker (h : Coequal F G N) {s Q : ℕ}
    (hD : 0 < D) (hs : s < D) (hDQ : D < Q)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + s → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - D) ≠ 0)
    (last : ∀ a < N - D, substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D < y → y ≤ D + s → y + D ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + D)) = 0)
    (vertical : ∀ j, 0 < j → j ≤ s →
      substXY φ (ent h.xM) (D + j) (N - D) = 0)
    (opening : ∀ j, 0 < j → j ≤ s →
      (∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) →
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = span Z ∧
        (∀ i, 0 < i → i < j → coeff i (uS hZ * (uS hP)⁻¹) = 0) ∧
        coeff j (uS hZ * (uS hP)⁻¹) = -((Q : HField) * coeff (j + 1) φ)) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s →
        (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
        ∀ a ≤ N, substXY φ (ent h.xM) (D + j) a = 0 := by
  have oneStep : ∀ j, 0 < j → j ≤ s →
      (∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) →
      coeff (j + 1) φ = 0 ∧
        (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
        ∀ a ≤ N, substXY φ (ent h.xM) (D + j) a = 0 := by
    intro j j0 js flat
    have marker := lag_marker_vertical_subst h (J₀ := 0) hD (by omega) j0 (by omega)
      low ne h0 h1 (fun i c a b d e => visible i c a (by simp only [Nat.zero_max] at b; omega) d e)
      (by simpa using input) (by simpa using last)
      (fun y a b c => by simpa using far y (by simpa using a) (by omega) (by simpa using c))
      flat (by simpa using vertical j j0 js)
    obtain ⟨P, Z, hP, hZ, hsPZ, zeros, first⟩ := opening j j0 js flat
    have zero : coeff (j + 1) φ = 0 :=
      first_discrepancy hP hZ hsPZ hD j0 hDQ zeros first marker.1
    exact ⟨zero, marker.2 zero⟩
  have flat : ∀ j ≤ s, ∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0 := by
    intro j
    induction j with
    | zero => intro _ t a b; omega
    | succ j ih =>
      intro hj t ht htj
      by_cases he : t = j + 2
      · subst t
        exact (oneStep (j + 1) (by omega) hj (ih (by omega))).1
      · exact ih (by omega) t ht (by omega)
  refine ⟨flat s le_rfl, ?_⟩
  intro j j0 js
  exact (oneStep j j0 js (fun t a b => flat (j - 1) (by omega) t a (by omega))).2

/-- The visible `d`-grid pays both marker strip hypotheses.  It does not pay the vertical
tests below the normalized diagonal, nor the proper-opening comparison. -/
theorem small_regular_marker_grid (h : Coequal F G N) {d s Q : ℕ}
    (hD : 0 < D) (hdD : d ∣ D) (hsd : s < d) (hDQ : D < Q)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (grid : ∀ i c, ¬ d ∣ i → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - D) ≠ 0)
    (last : ∀ a < N - D, substXY φ (ent h.xM) D a = 0)
    (vertical : ∀ j, 0 < j → j ≤ s →
      substXY φ (ent h.xM) (D + j) (N - D) = 0)
    (opening : ∀ j, 0 < j → j ≤ s →
      (∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) →
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = span Z ∧
        (∀ i, 0 < i → i < j → coeff i (uS hZ * (uS hP)⁻¹) = 0) ∧
        coeff j (uS hZ * (uS hP)⁻¹) = -((Q : HField) * coeff (j + 1) φ)) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s →
        (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
        ∀ a ≤ N, substXY φ (ent h.xM) (D + j) a = 0 := by
  have hd : 0 < d := by omega
  have hsD : s < D := lt_of_lt_of_le hsd (Nat.le_of_dvd hD hdD)
  obtain ⟨vis, far⟩ := tests_of_grid h (J₀ := 0) (δ := s) (g := d) φ hdD hd hsd grid
  apply small_regular_marker h hD hsD hDQ low ne h0 h1
    (fun i c a b e f => vis i c a (by simpa using b) e f) input last
    (fun y a b c => by simpa using far y (by simpa using a) b (by simpa using c))
    vertical opening

/-- The actual exceptional carrier is in the whole row furnished by the marker.  Skewness
converts the carrier's reversed placement; no joint opposite-list value is used. -/
theorem small_regular_carrier_zero (h : Coequal F G N) {X : ℕ → ℕ → HField}
    {n i t : ℕ} {φ : PowerSeries HField}
    (hX : ∀ a b, X a b = substXY φ (ent h.xM) a b)
    (skX : ∀ a b, X a b = -X b a)
    (hi : i ≤ N) (place : i + n = D + t)
    (row : ∀ a ≤ N, substXY φ (ent h.xM) (D + t) a = 0) :
    SkewExistenceAyb.Shifted.carrierList X N n i = 0 := by
  unfold SkewExistenceAyb.Shifted.carrierList
  rw [place, skX, hX, row (N - i) (by omega), neg_zero]

end SkewExistenceAyb.CyclicPass
