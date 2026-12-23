/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.PrimitiveParallelFinish

/-!
# Positive endpoint series

`lem:positive-endpoints`: coefficient extraction for the actual signed cofactor series of
an all-positive-entry top board, and opposite first differences for distinct normalized
literal profiles with the same top polynomial. The half-span recovery uses the actual
least-square monomials of the endpoint minors.
-/

noncomputable section

namespace SkewPeriodComparison.PositiveEndpointsClosure

open Finset MvPolynomial
open SkewClassInflation (ConnectedProfile)
open SkewJacobiNegative (CompleteRing)
open AtomInventory AtomInventoryWindows PrimitiveClassCorrelation

private abbrev EndpointField := FractionRing CompleteRing
private abbrev fieldMap := algebraMap CompleteRing EndpointField

/-- The actual top polynomial determines the row count and the span of a positive block,
so equality of that polynomial is sufficient for the checked endpoint recovery theorem. -/
theorem atomData_eq_of_topPoly_eq {X Y : ConnectedProfile}
    (hX : PositiveBlock X) (hY : PositiveBlock Y) (h : topPoly X = topPoly Y) :
    atomData X = atomData Y := by
  have hr := congrArg MvPolynomial.totalDegree h
  rw [topPoly_totalDegree, topPoly_totalDegree] at hr
  have le_span {U V : ConnectedProfile} (hV : PositiveBlock V) (he : topPoly U = topPoly V) :
      spN V ≤ spN U := by
    by_contra! hn
    have hz := below_topPoly U (sp V) (show spN U < ((sp V : ℕ+) : ℕ) from hn)
    rw [he] at hz
    exact kk_ne_zero V hV hz
  have hs := le_antisymm (le_span hX h.symm) (le_span hY h)
  have hs' : X.2.xi 0 = Y.2.xi 0 := by
    rw [← spN_cast X, ← spN_cast Y, hs]
  exact Prod.ext hr (Prod.ext hs' h)

/-- The coefficient of the actual signed endpoint product in `lem:positive-endpoints`.
The derivative is at a positive index, so setting the nonpositive top-board entries to
zero introduces no `h₀` term. -/
theorem coeff_positive_endpoint_series (X : ConnectedProfile) (d : ℕ) (hd : d < spN X) :
    let P := (topBoard X).det
    let χ := pderiv (sp X) P
    let j : ℕ+ := ⟨spN X - d, Nat.sub_pos_of_lt hd⟩
    PowerSeries.coeff d (leftEndpoint X * rightEndpoint X) =
      fieldMap (χ * pderiv j P - P * pderiv j χ) := by
  dsimp only
  rw [← topPoly_eq_det_topBoard, coeff_endpoint_product, endpointCross_self X d hd]
  rfl

/-- Both actual signed endpoint series have the same constant: the signed top cofactor. -/
theorem positive_endpoint_constants (X : ConnectedProfile) :
    PowerSeries.coeff 0 (leftEndpoint X) = fieldMap ((-1) ^ X.1 * kk X) ∧
      PowerSeries.coeff 0 (rightEndpoint X) = fieldMap ((-1) ^ X.1 * kk X) := by
  classical
  constructor
  · unfold leftEndpoint
    rw [map_sum]
    simp only [PowerSeries.coeff_monomial]
    rw [sum_eq_single 0]
    · simp only [sub_self, Int.toNat_zero, ite_true, leftTerm, ← kk_eq_top_cof]
    · intro i _ hi
      apply ite_eq_right
      have he := X.2.xi_strictAnti (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))
      omega
    · simp
  · unfold rightEndpoint
    rw [map_sum]
    simp only [PowerSeries.coeff_monomial]
    rw [sum_eq_single (Fin.last X.1)]
    · simp only [X.2.zeta_last, Int.toNat_zero, ite_true, rightTerm, ← kk_eq_top_cof]
    · intro i _ hi
      apply ite_eq_right
      have he := X.2.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last i) hi)
      rw [X.2.zeta_last] at he
      omega
    · simp

private theorem coeff_same_class_product {X Y : ConnectedProfile} (h : atomData X = atomData Y)
    {d : ℕ} (hd : d < spN X) :
    PowerSeries.coeff d (leftEndpoint X * rightEndpoint X) =
      PowerSeries.coeff d (leftEndpoint Y * rightEndpoint Y) := by
  rw [coeff_endpoint_product, coeff_endpoint_product, endpointCross_self_eq_of_class h d hd]

private theorem coeff_mul_congr_left (A B C : PowerSeries EndpointField) (d : ℕ)
    (h : ∀ e ≤ d, PowerSeries.coeff e A = PowerSeries.coeff e B) :
    PowerSeries.coeff d (A * C) = PowerSeries.coeff d (B * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega)]

private theorem right_agrees_before {X Y : ConnectedProfile} (hX : PositiveBlock X)
    (hclass : atomData X = atomData Y) {d : ℕ} (hd : d < spN X)
    (hL : ∀ e < d, PowerSeries.coeff e (leftEndpoint X) = PowerSeries.coeff e (leftEndpoint Y)) :
    ∀ e < d, PowerSeries.coeff e (rightEndpoint X) = PowerSeries.coeff e (rightEndpoint Y) := by
  intro e he
  have hprod (j : ℕ) (hj : j ≤ e) :
      PowerSeries.coeff j (leftEndpoint X * rightEndpoint X) =
        PowerSeries.coeff j (leftEndpoint X * rightEndpoint Y) :=
    (coeff_same_class_product hclass (by omega)).trans
      (coeff_mul_congr_left _ _ _ _ (fun k hk => hL k (by omega))).symm
  have h := coeff_mul_congr_left _ _ ((leftEndpoint X)⁻¹) e hprod
  have hu := PowerSeries.mul_inv_cancel _ (left_endpoint_constant_ne_zero X hX)
  simpa only [show leftEndpoint X * rightEndpoint X * (leftEndpoint X)⁻¹ =
      rightEndpoint X by rw [mul_right_comm, hu, one_mul],
    show leftEndpoint X * rightEndpoint Y * (leftEndpoint X)⁻¹ =
      rightEndpoint Y by rw [mul_right_comm, hu, one_mul]] using h

private theorem coeff_mul_at_first_possible (A B : PowerSeries EndpointField) (d : ℕ)
    (h : ∀ e < d, PowerSeries.coeff e A = 0) :
    PowerSeries.coeff d (A * B) = PowerSeries.coeff d A * PowerSeries.coeff 0 B := by
  rw [PowerSeries.coeff_mul, sum_eq_single (d, 0)]
  · intro ij hij hne
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hlt : ij.1 < d := by
      by_contra! hu
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [h ij.1 hlt, zero_mul]
  · intro hne
    exact (hne (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero d))).elim

/-- Distinct literal positive blocks with one top polynomial have a common first endpoint
order, strictly below half their span. Their two nonzero differences are exact negatives
in the common coefficient field, before any quotient or logarithm. -/
theorem opposite_first_endpoint_difference {X Y : ConnectedProfile}
    (hX : PositiveBlock X) (hY : PositiveBlock Y) (hTop : topPoly X = topPoly Y) (hne : X ≠ Y) :
    ∃ d : ℕ, 0 < d ∧ 2 * d < spN X ∧
      (∀ e < d, PowerSeries.coeff e (leftEndpoint X) = PowerSeries.coeff e (leftEndpoint Y) ∧
        PowerSeries.coeff e (rightEndpoint X) = PowerSeries.coeff e (rightEndpoint Y)) ∧
      let ΔL := PowerSeries.coeff d (leftEndpoint X) - PowerSeries.coeff d (leftEndpoint Y)
      let ΔR := PowerSeries.coeff d (rightEndpoint X) - PowerSeries.coeff d (rightEndpoint Y)
      ΔL ≠ 0 ∧ ΔR = -ΔL := by
  classical
  have hclass := atomData_eq_of_topPoly_eq hX hY hTop
  have hExists : ∃ d, 2 * d < spN X ∧
      PowerSeries.coeff d (leftEndpoint X) ≠ PowerSeries.coeff d (leftEndpoint Y) := by
    by_contra! he
    exact hne (PrimitiveParallelFinish.eq_of_early_left hX hY hclass he)
  let d := Nat.find hExists
  obtain ⟨hd, hDiff⟩ := Nat.find_spec hExists
  have hL (k : ℕ) (hk : k < d) :
      PowerSeries.coeff k (leftEndpoint X) = PowerSeries.coeff k (leftEndpoint Y) := by
    by_contra hne'
    exact (not_lt_of_ge (Nat.find_min' hExists ⟨by omega, hne'⟩)) hk
  have hRight := right_agrees_before hX hclass (show d < spN X by omega) hL
  have hr : X.1 = Y.1 := Nat.succ.inj (congrArg Prod.fst hclass)
  have hk : kk X = kk Y := by rw [kk_eq_kkD, kk_eq_kkD, hclass]
  have hSgn : fieldMap ((-1) ^ X.1 * kk X) = fieldMap ((-1) ^ Y.1 * kk Y) := by rw [hr, hk]
  obtain ⟨hXL, hXR⟩ := positive_endpoint_constants X
  have hYL := (positive_endpoint_constants Y).1
  have hZero : PowerSeries.coeff 0 (leftEndpoint X) = PowerSeries.coeff 0 (leftEndpoint Y) :=
    hXL.trans (hSgn.trans hYL.symm)
  have hPos : 0 < d := by
    by_contra! h
    have hz : Nat.find hExists = 0 := by omega
    exact hDiff (hz ▸ hZero)
  refine ⟨d, hPos, hd, fun k hk => ⟨hL k hk, hRight k hk⟩, sub_ne_zero.mpr hDiff, ?_⟩
  have hCX : PowerSeries.coeff 0 (rightEndpoint X) = PowerSeries.coeff 0 (leftEndpoint Y) :=
    hXR.trans (hSgn.trans hYL.symm)
  have hCY : PowerSeries.coeff 0 (leftEndpoint Y) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact left_endpoint_constant_ne_zero Y hY
  let L := leftEndpoint X - leftEndpoint Y
  let R := rightEndpoint X - rightEndpoint Y
  have hL0 (k : ℕ) (hk : k < d) : PowerSeries.coeff k L = 0 := by
    dsimp only [L]
    rw [map_sub, hL k hk, sub_self]
  have hR0 (k : ℕ) (hk : k < d) : PowerSeries.coeff k R = 0 := by
    dsimp only [R]
    rw [map_sub, hRight k hk, sub_self]
  have hdecomp : L * rightEndpoint X + R * leftEndpoint Y =
      leftEndpoint X * rightEndpoint X - leftEndpoint Y * rightEndpoint Y := by
    simp only [L, R]
    ring
  have h := congrArg (PowerSeries.coeff d) hdecomp
  rw [map_add, map_sub, coeff_same_class_product hclass (show d < spN X by omega), sub_self,
    coeff_mul_at_first_possible L _ d hL0, coeff_mul_at_first_possible R _ d hR0, hCX,
    ← add_mul] at h
  have hs := (mul_eq_zero.mp h).resolve_right hCY
  change PowerSeries.coeff d R = -PowerSeries.coeff d L
  linear_combination hs

end SkewPeriodComparison.PositiveEndpointsClosure
