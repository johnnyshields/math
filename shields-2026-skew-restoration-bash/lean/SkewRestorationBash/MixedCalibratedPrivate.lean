/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedChart
import SkewRestorationBash.OrdinaryAsymmetricPrivateGeometry
import SkewRestorationBash.OrdinaryAsymmetricDriver
import SkewRestorationBash.OrdinaryBalancedPrivate
import SkewRestorationBash.LivePoleInventory

/-!
# Physical private return in the calibrated mixed frame

The asymmetric private square reads only the actual upper corner at each of
the two marked sites, not either ordinary cap-rank formula.  In the balanced
case the positive-offset zero-bias implication does not set the scalar bias
to zero; the unit order belongs to a separate argument.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The full physical original private windows return from one strict actual
marked-driver contrast.  The opposed endpoint contrast, the source private
reference, and all four grid cuts are constructed here.  This uses no
ordinary case label and includes the genuine units of each private window. -/
theorem mixed_asymmetric_private_stationary_of_original
    {ω : MarkedInner} {D H : Diagram} {s t : ℤ} {n v : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hSize : n + 1 = span D * ω.period.toNat + ω.width)
    (hv : 0 < v) (hvM : v < span D)
    (hH0 : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH1 : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hcontrast : noTailConnection ⟨H, hH0⟩ (v * ω.period.toNat) ω.width 0 ≠
      noTailConnection ⟨rotate H, hH1⟩ (v * ω.period.toNat) ω.width 0) :
    MixedPrivateStationary H ω.period.toNat ω.width (span D) := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hpN : 0 < ω.period.toNat := by omega
  have hpw : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    change (ω.width : ℤ) < ω.period at h
    omega
  have hM : 2 ≤ span D := by omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hspan hpw cF cFr
  have hTurn := ordinary_actual_endpoint_driver_turn hH hH0 hH1 hM hpN hSize cH cHr
  have h := ordinary_asymmetric_private_words_of_original_grid hω hp hph hD hI hH hwhole
    hSize hv hvM hH0 hH1 hTurn hcontrast
  intro j hj hjM r hr hrp
  obtain ⟨J, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
  have hJ : J < span D := by exact_mod_cast hjM
  have hR : ω.width < R := by exact_mod_cast hr
  have hRp : R < ω.period.toNat := by exact_mod_cast hrp
  let i : Fin (ω.period.toNat - ω.width - 1) := ⟨R - (ω.width + 1), by omega⟩
  have hFirst : ω.width + 1 + i.val = R := by
    change ω.width + 1 + (R - (ω.width + 1)) = R
    omega
  have hNext : ω.width + 1 + J * ω.period.toNat + i.val = J * ω.period.toNat + R := by
    omega
  have hWords := h J hJ i
  rw [hFirst, hNext, Nat.cast_add, Nat.cast_mul] at hWords
  exact hWords

/-- Distinct directly measured monic options give distinct actual full-width
corners.  `none` means no spanning component, not a component with zero
parameter. -/
theorem mixed_observed_corner_injective {L K : Type*} [Field L] [CharZero L] [Field K]
    (e : Polynomial L →+* K) (he : Function.Injective e) :
    Function.Injective (observedLiveCorner e) := by
  have hmono (a : L) : e (Polynomial.X - Polynomial.C a) ≠ 0 := by
    apply (map_ne_zero_iff e he).mpr
    intro hz
    have h := congrArg (fun f : Polynomial L => f.coeff 1) hz
    simp at h
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      change 0 = -(e (Polynomial.X - Polynomial.C b))⁻¹ at hab
      exact ((neg_ne_zero.mpr (inv_ne_zero (hmono b))) hab.symm).elim
  | some a =>
    cases b with
    | none =>
      change -(e (Polynomial.X - Polynomial.C a))⁻¹ = 0 at hab
      exact ((neg_ne_zero.mpr (inv_ne_zero (hmono a))) hab).elim
    | some b =>
      change -(e (Polynomial.X - Polynomial.C a))⁻¹ =
        -(e (Polynomial.X - Polynomial.C b))⁻¹ at hab
      have hb := he (inv_injective (neg_injective hab))
      have hc := congrArg Polynomial.constantCoeff hb
      have h : a = b := by simpa using hc
      exact congrArg Option.some h

/-- The actual driver contrast is nonzero when the calibrated physical
corners read different native options at the same original stride. -/
theorem mixed_driver_contrast_of_observed_corners {L : Type*} [Field L] [CharZero L]
    (e : Polynomial L →+* CohField) (he : Function.Injective e)
    {n ell w : ℕ} (m p : NoTailRead n) {a b : Option L}
    (hm : noTailConnection m ell w 0 = observedLiveCorner e a)
    (hp : noTailConnection p ell w 0 = observedLiveCorner e b) (hab : a ≠ b) :
    noTailConnection m ell w 0 ≠ noTailConnection p ell w 0 := by
  rw [hm, hp]
  exact fun h => hab (mixed_observed_corner_injective e he h)

/-- When the two true private pins coincide, the private flag interval is empty.
There is no strict private flag position, including for a detached unit. -/
theorem mixed_private_stationary_of_adjacent_pins {H : Diagram} {p w M : ℕ}
    (hp : p = w + 1) : MixedPrivateStationary H p w M := by
  intro j hj hjM r hr hrp
  omega

/-- The positive-offset part of the constant positive-raw cap-ratio case.
The bias at zero may be any value; it is not an input to this conclusion. -/
theorem mixed_balanced_no_positive_change_of_zero_positive_bias {d M w : ℕ}
    (hM : 2 ≤ M) (A : ℕ → Matrix (Fin d) (Fin d) CohField) (c : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, 0 < q → c 1 q + c (M - 1) q = 0) :
    ∀ j, j + 1 < M → ∀ i k : Fin d, i < k → (A (j + 1) - A j) i k = 0 := by
  by_cases hzero : c 1 0 + c (M - 1) 0 = 0
  · apply ordinary_balanced_constant_cap_no_positive_change hM A c obs
    intro q
    cases q with
    | zero => exact hzero
    | succ q => exact hBias _ (Nat.succ_pos q)
  let grad (q : ℕ) := (c 1 q + c (M - 1) q) / 2
  have hgrad (q : ℕ) : c 1 q + c (M - 1) q = 2 * grad q := by
    dsimp [grad]
    ring
  have hg0 : grad 0 ≠ 0 := div_ne_zero hzero (by norm_num)
  have hAbove (q : ℕ) (hq : 0 < q) : grad q = 0 := by
    simp [grad, hBias q hq]
  classical
  intro j hj i k hik
  by_contra hne
  let S := (Finset.range d).filter fun q => ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
    k.val = i.val + q ∧ (A (j + 1) - A j) i k ≠ 0
  have hik' : i.val < k.val := hik
  have hS : k.val - i.val ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := k.isLt; omega), j, hj, i, k, by omega, hne⟩
  let v := S.max' ⟨_, hS⟩
  have hv := Finset.mem_filter.mp (Finset.max'_mem S (show S.Nonempty from ⟨_, hS⟩))
  have hUpper (b : ℕ) (hb : b + 1 < M) : BalancedPrivateUpperCut v (A (b + 1) - A b) := by
    intro a z hz
    by_contra hn
    have hmem : z.val - a.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := z.isLt; omega), b, hb, a, z, by omega, hn⟩
    have hle := Finset.le_max' S _ hmem
    omega
  have hz := ordinary_balanced_greatest_private_offset hM A c grad obs hgrad
    (Nat.zero_le w) hg0 hAbove v (Finset.mem_range.mp hv.1) hUpper hv.2
  have hle := Finset.le_max' S _ hS
  omega

end SkewRestorationBash
