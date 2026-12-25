/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSuffix

/-! # The actual zero-offset suffix equation

The compensated measured post at offset zero has coefficient one, not zero.
The independent unweighted first continuation is the real `ψ₀` test.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {n R M s : ℕ}

/-- At the actual suffix date, the difference of the two first continued inputs
is the negative of the true inverse-row force scalar. Both continuations use the
same genuine unit through the cut and solve the actual suffix masks. -/
theorem suffix_first_continuation_difference (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (y₀ yS : PowerSeries HField)
    (supp₀ : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix gap cut₀ fit).mask hA).S →
      coeff x.val y₀ = 0)
    (suppS : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff x.val yS = 0)
    (test₀ : ∀ p ∈ ((stripSuffix gap cut₀ fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * y₀)) = 0)
    (testS : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * yS)) = 0) :
    coeff 0 y₀ - coeff 0 yS = -∑ l,
      (((stripSuffix gap cut₀ fit).mask hA).inverse 0 l -
        ((stripSuffix slab cutS fit).mask hA).inverse 0 l) * postForce (uS hA) (n + R) l.val := by
  let W₀ := (stripSuffix gap cut₀ fit).mask hA
  let WS := (stripSuffix slab cutS fit).mask hA
  have e₀ := continuation_eq W₀.isPaddedInverse (uS hA) y₀ (n + R) supp₀ test₀
  have eS := continuation_eq WS.isPaddedInverse (uS hA) yS (n + R) suppS testS
  have e₀' := congrFun e₀ 0
  have eS' := congrFun eS 0
  simp only [vec, Fin.val_zero, Pi.neg_apply, mulVec, dotProduct] at e₀' eS'
  rw [e₀', eS']
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- The real first input comparison is exactly `ψ₀=0`. -/
theorem suffix_psi_iff_first_continuation (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (y₀ yS : PowerSeries HField)
    (supp₀ : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix gap cut₀ fit).mask hA).S → coeff x.val y₀ = 0)
    (suppS : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S → coeff x.val yS = 0)
    (test₀ : ∀ p ∈ ((stripSuffix gap cut₀ fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * y₀)) = 0)
    (testS : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * yS)) = 0) :
    (∑ l, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 l -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 l) * postForce (uS hA) (n + R) l.val = 0) ↔
      coeff 0 y₀ = coeff 0 yS := by
  have e := suffix_first_continuation_difference hA fit gap slab cut₀ cutS y₀ yS supp₀ suppS test₀ testS
  constructor
  · intro ψ
    rw [ψ, neg_zero, sub_eq_zero] at e
    exact e
  · intro measured
    rw [measured, sub_self, eq_comm, neg_eq_zero] at e
    exact e

private theorem split_at_date (F : PowerSeries HField) (d : ℕ) :
    (PowerSeries.trunc d F : PowerSeries HField) +
      PowerSeries.X ^ d * PowerSeries.mk (fun k => coeff (d + k) F) = F := by
  ext k
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases hk : k < d
  · rw [ite_eq_left hk, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add, Nat.add_sub_cancel' (by omega)]

/-- If a genuine continued input agrees with the initial unit before the suffix,
then `ψ₀` is exactly the difference of their measured first coefficients at
`n+R`. The continuation's support and tests are those of the actual second suffix. -/
theorem suffix_psi_of_measured_series (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (V : PowerSeries HField)
    (prior : ∀ k < n + R, coeff k V = coeff k (uS hA))
    (supp : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff (n + R + x.val) V = 0)
    (tests : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * V) = 0) :
    (∑ l, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 l -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 l) * postForce (uS hA) (n + R) l.val = 0) ↔
      coeff (n + R) (uS hA) = coeff (n + R) V := by
  let d := n + R
  let y₀ : PowerSeries HField := PowerSeries.mk (fun k => coeff (d + k) (uS hA))
  let yS : PowerSeries HField := PowerSeries.mk (fun k => coeff (d + k) V)
  have truncEq : (PowerSeries.trunc d (uS hA) : PowerSeries HField) = PowerSeries.trunc d V := by
    ext k
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with h
    · exact (prior k h).symm
    · rfl
  have testGap : ∀ p ∈ ((stripSuffix gap cut₀ fit).mask hA).P,
      coeff (d + p.val) (hS * ((PowerSeries.trunc d (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ d * y₀)) = 0 := by
    intro p hp
    rw [show (PowerSeries.trunc d (uS hA) : PowerSeries HField) +
      PowerSeries.X ^ d * y₀ = uS hA from split_at_date _ _]
    exact ((stripSuffix gap cut₀ fit).unit_continues hA).2 p hp
  have testSlab : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (d + p.val) (hS * ((PowerSeries.trunc d (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ d * yS)) = 0 := by
    intro p hp
    rw [truncEq, show (PowerSeries.trunc d V : PowerSeries HField) +
      PowerSeries.X ^ d * yS = V from split_at_date _ _]
    exact tests p hp
  have suppGap : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix gap cut₀ fit).mask hA).S →
      coeff x.val y₀ = 0 := by
    intro x hx
    change coeff x.val (PowerSeries.mk (fun k => coeff (d + k) (uS hA))) = 0
    rw [PowerSeries.coeff_mk]
    exact ((stripSuffix gap cut₀ fit).unit_continues hA).1 x hx
  have suppSlab : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff x.val yS = 0 := by
    intro x hx
    change coeff x.val (PowerSeries.mk (fun k => coeff (d + k) V)) = 0
    rw [PowerSeries.coeff_mk]
    exact supp x hx
  have e := suffix_psi_iff_first_continuation hA fit gap slab cut₀ cutS y₀ yS
    suppGap suppSlab testGap testSlab
  simpa only [y₀, yS, PowerSeries.coeff_mk, add_zero, d] using e

/-- A measured equality of the actual first continued coefficients produces the
physical offset-zero suffix row; no positive-offset result is involved. -/
theorem suffix_zero_row_of_measured_series (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (V : PowerSeries HField)
    (prior : ∀ k < n + R, coeff k V = coeff k (uS hA))
    (supp : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff (n + R + x.val) V = 0)
    (tests : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * V) = 0)
    (measured : coeff (n + R) (uS hA) = coeff (n + R) V)
    (short₀ : ((((stripSuffix gap cut₀ fit).mask hA).stopFrom 0).val) < n + R)
    (shortS : ((((stripSuffix slab cutS fit).mask hA).stopFrom 0).val) < n + R) :
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse 0 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse 0 0 := by
  have ψ := (suffix_psi_of_measured_series hA fit gap slab cut₀ cutS V prior supp tests).2 measured
  exact suffix_zero_of_physical_scalar hA fit gap slab cut₀ cutS short₀ shortS ψ

/-- At `v=R`, the first physical continuation comparison pays the combined
earlier scalar's high letters. The separate early strip remains untouched. -/
theorem suffix_base_pays_earlier_low (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (R0 : 0 < R) (fit : R ≤ M) (gap : CutGap A n M) (next : CutGap A (R + n) M)
    (slab : CutGap A s M) (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (w : Fin (M + 1)) (wR : w.val = R)
    (shortGap : ((gap.mask hA).stopFrom w).val < R + n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < R + n)
    (V : PowerSeries HField)
    (prior : ∀ k < n + R, coeff k V = coeff k (uS hA))
    (supp : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff (n + R + x.val) V = 0)
    (tests : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * V) = 0)
    (measured : coeff (n + R) (uS hA) = coeff (n + R) V)
    (short₀ : ((((stripSuffix gap cut₀ fit).mask hA).stopFrom 0).val) < n + R)
    (shortS : ((((stripSuffix slab cutS fit).mask hA).stopFrom 0).val) < n + R) :
    (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (R + n) := by
  have zeroRow := suffix_zero_row_of_measured_series hA fit gap slab cut₀ cutS V prior supp tests
    measured short₀ shortS
  have shifted : postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 := by
    simpa only [wR, Nat.sub_self, Fin.zero_eta] using zeroRow
  exact earlier_scalar_low_of_shifted_row hA hN R0 fit gap next slab cut₀ cutS w
    (by omega) shortGap shortSlab shifted

/-- The actual measured force ratio at offset zero is one; its compensated post
row is identically zero on every weak mask and thus gives no `ψ₀` equation. -/
theorem compensated_offset_zero_is_trivial (hA : IsConnectedSkew A) (W : WeakMask M) :
    postRow (uS hA) W.inverse 0 1 = 0 := by
  funext l
  have e := congrFun (actual_zero_postRow hA W) l
  simp only [postRow, zero_mul, sub_zero] at e
  simp only [postRow, one_mul, e, sub_self, Pi.zero_apply]

/-- The original dated force sum at the measured offset zero vanishes term by term
for the actual ratio one. It cannot by itself supply the unweighted `ψ₀` scalar. -/
theorem dated_force_sum_at_zero (hA : IsConnectedSkew A) (levels : Finset ℕ)
    (γ : ℕ → HField) (dates : ℕ → ℕ) (gap : ℕ → WeakMask M) (slab : WeakMask M) :
    (∑ i ∈ levels, γ i * ∑ l : Fin (M + 1),
      ((gap i).stopPostRow (uS hA) 0 1 l - slab.stopPostRow (uS hA) 0 1 l) *
        postForce (uS hA) (dates i) l.val) = 0 := by
  simp only [stopPostRow_eq, compensated_offset_zero_is_trivial, Pi.zero_apply,
    sub_self, zero_mul, sum_const_zero, mul_zero]

end SkewExistenceAyb.DescLoad
