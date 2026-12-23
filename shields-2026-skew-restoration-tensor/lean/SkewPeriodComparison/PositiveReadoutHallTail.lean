-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PositiveReadoutHallTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PositiveReadoutHallTail.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PositiveReadoutHallTail.lean (dependency closure of the cell admission)
import SkewPeriodComparison.PositivePrimeTransfer
import SkewPeriodComparison.EmptyReadoutHallTail

/-!
# Hall leakage for positive-width ordinary readouts

For `thm:hall-tail`, apply the prime-field tail theorem to the integral
modified row unit. If the raw row normalizer is `A` and the signed middle
scale is `θ`, the modified unit has parameter `A * θ * z`. The prime transfer
constructs this scale without inverting `A` until after reduction. Newton's
identity returns the logarithmic coefficient to the characteristic-zero
power-sum image, without division by the index in the reduced field.
-/

namespace SkewPeriodComparison.PositiveReadoutHallTail

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed HallIntegralLift HallTail PositivePrimeTransfer MvPolynomial

noncomputable section

private theorem rat_hallGen (b : ℤ) : ratMap (hallGen (R := ℤ) b) = hh b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb, map_zero]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]
    simp [ratMap]

private theorem rat_hall (s : ℕ) (F : IntegralComplete) :
    ratMap (hallDerivationR (R := ℤ) s F) = pDeriv s (ratMap F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [ratMap]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X f j ih =>
    have hX : ratMap (X j) = X j := by simp [ratMap]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, ih,
      hallDerivationR_X, rat_hallGen, pDeriv_X]

private theorem coeff_power_deriv {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (F : PowerSeries A) (n : ℕ) :
    (powerCoefficientDerivation D F).coeff n = D (F.coeff n) := by
  change (PowerSeries.mk fun m => D (F.coeff m)).coeff n = _
  exact PowerSeries.coeff_mk _ _

private theorem rat_power_deriv (s : ℕ) (F : PowerSeries IntegralComplete) :
    PowerSeries.map ratMap (powerCoefficientDerivation (hallDerivationR (R := ℤ) s) F) =
      coeffDeriv (pDeriv s) (PowerSeries.map ratMap F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_power_deriv, coeff_coeffDeriv, PowerSeries.coeff_map, rat_hall]

private theorem map_derivative {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : PowerSeries R) :
    PowerSeries.map f (PowerSeries.derivative U) = PowerSeries.derivative (PowerSeries.map f U) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]

private theorem log_coeff_mul_of_legal {ω : MarkedInner} (hω : ω.IsLegal) (s : ℕ) (j : ℕ+) :
    pDeriv s (compositionMap ω (pPoly j)) =
      (j : ℕ) * ratMap ((integralHallLog ω s).coeff (j : ℕ)) := by
  let F := emptyRowSeries ω
  let Z := Units.map (PowerSeries.map ratMap).toMonoidHom (integralRowUnit ω)
  let N := PowerSeries.map (compositionMap ω).toRingHom newtonSeries
  let E := coeffDeriv (pDeriv s)
  let G := PowerSeries.map ratMap (integralHallLog ω s)
  have hZ : (↑Z : PowerSeries Lambda) = F := integral_modified_row_map hω
  have hG : G * F = E F := by
    have hg : G = E F * (↑Z⁻¹ : PowerSeries Lambda) := by
      unfold G integralHallLog
      rw [map_mul, rat_power_deriv, integral_modified_row_map hω]
      rfl
    have hinv : (↑Z⁻¹ : PowerSeries Lambda) * F = 1 := by rw [← hZ, Units.inv_mul]
    rw [hg, mul_assoc, hinv, mul_one]
  have hN : N * F = PowerSeries.X * PowerSeries.derivative F := by
    have h := congrArg (PowerSeries.map (compositionMap ω).toRingHom) newtonSeries_mul_hSeries
    simpa only [map_mul, PowerSeries.map_X, map_derivative, emptyRowSeries, F, N] using h
  have hNE := congrArg E hN
  change coeffDeriv (pDeriv s) (N * F) =
    coeffDeriv (pDeriv s) (PowerSeries.X * PowerSeries.derivative F) at hNE
  rw [coeffDeriv_mul, coeffDeriv_mul, coeffDeriv_X, mul_zero, add_zero, coeffDeriv_derivative] at hNE
  change N * E F + F * E N = PowerSeries.X * PowerSeries.derivative (E F) at hNE
  have hd := congrArg PowerSeries.derivative hG
  rw [Derivation.leibniz] at hd
  simp only [smul_eq_mul] at hd
  have hNG := congrArg (N * ·) hG
  have hcancel : E N * F = (PowerSeries.X * PowerSeries.derivative G) * F := by
    linear_combination hNE - PowerSeries.X * hd + hNG - G * hN
  have hEq : E N = PowerSeries.X * PowerSeries.derivative G := by
    rw [← hZ] at hcancel
    have hh := congrArg (fun U : PowerSeries Lambda => U * (↑Z⁻¹ : PowerSeries Lambda)) hcancel
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hh
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  have hcoeff := congrArg (PowerSeries.coeff (j : ℕ)) hEq
  change (coeffDeriv (pDeriv s) N).coeff (j : ℕ) =
    (PowerSeries.X * PowerSeries.derivative G).coeff (j : ℕ) at hcoeff
  rw [coeff_coeffDeriv] at hcoeff
  change pDeriv s ((PowerSeries.map (compositionMap ω).toRingHom newtonSeries).coeff (j : ℕ)) =
    _ at hcoeff
  rw [PowerSeries.coeff_map, newtonSeries, PowerSeries.coeff_mk] at hcoeff
  have hXD : (PowerSeries.X * PowerSeries.derivative G).coeff (j : ℕ) =
      G.coeff (j : ℕ) * ((j : ℕ) : Lambda) := by
    rw [hn, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ]
  rw [hXD] at hcoeff
  change pDeriv s (compositionMap ω (pPoly j)) =
    ((PowerSeries.map ratMap (integralHallLog ω s)).coeff (j : ℕ)) *
      ((j : ℕ) : Lambda) at hcoeff
  rw [PowerSeries.coeff_map] at hcoeff
  simpa only [mul_comm] using hcoeff

/-- The characteristic-zero logarithmic identity uses the supplied readout,
with no inversion of the power-sum index in the integral coefficient ring. -/
theorem integer_log_coeff_mul (ω : MarkedInner) (hω : ω.IsReadoutLegal) (s : ℕ) (j : ℕ+) :
    pDeriv s (compositionMap ω (pPoly j)) =
      (j : ℕ) * ratMap ((integralHallLog ω s).coeff (j : ℕ)) := by
  rcases hω with hl | ⟨hE, hv⟩
  · exact log_coeff_mul_of_legal hl s j
  · exact EmptyReadoutHallTail.integer_log_coeff_mul_of_readout (.inr ⟨hE, hv⟩)
      (by rw [hv]; rfl) s j

private def liftSigma (ω : MarkedInner) : IntegralComplete := if ω.case = .b then -1 else 1

private theorem rat_liftSigma (ω : MarkedInner) : ratMap (liftSigma ω) = ooSigma ω := by
  unfold liftSigma ooSigma
  split_ifs <;> simp

private theorem reduce_sign_ne_zero {A : Type*} [CommRing A] [Nontrivial A]
    (f : IntegralComplete →+* A) (ω : MarkedInner) : f (liftSigma ω) ≠ 0 := by
  unfold liftSigma
  split_ifs <;> simp

private theorem rat_chi {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary) :
    ratMap (liftZ (ooChi ω)) = ooChi ω := by
  apply map_liftZ
  rw [ooChi_eq hω ho]
  exact integral_polynomial_mul (isPrimitiveIntegral_neg_one_pow _).1
    (integral_polynomial_mul (integral_polynomial_mul (integral_polynomial_cell_schur hω.isSkew_W)
      (integral_polynomial_cell_schur hω.isSkew_hatMarkFin))
      (integral_polynomial_cell_schur hω.isSkew_hatMiddleFin))

/-- Integral aligned covariance for the modified row unit. Its scale is the
signed middle scale multiplied by the row normalizer, not the raw scale. -/
theorem integral_modified_row_aligned {ω : MarkedInner} (hω : ω.IsLegal)
    (ho : ω.IsOrdinary) {k : ℕ} (hk : 0 < k) :
    powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat))
        (integralRowSeries ω) =
      PowerSeries.C (liftSigma ω * liftZ (ooChi ω) ^ k) *
        (PowerSeries.X ^ k * integralRowSeries ω) := by
  apply PowerSeries.map_injective ratMap map_intCast_injective
  rw [rat_power_deriv, integral_modified_row_map hω]
  simp only [map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    integral_modified_row_map hω, rat_liftSigma, rat_chi hω ho]
  rw [← map_pow PowerSeries.C, ← map_mul PowerSeries.C]
  have hF (n : ℕ) : (emptyRowSeries ω).coeff n = compositionMap ω (hPos n) := by
    rw [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk]
    rfl
  apply PowerSeries.ext
  intro n
  rw [coeff_coeffDeriv, hF, oo_hall_covariance hω ho hk, ← hh_natCast, pDeriv_hh hk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', hF]
  by_cases hn : k ≤ n
  · rw [ite_eq_left hn, ← Nat.cast_sub hn, hh_natCast]
  · rw [ite_eq_right hn, hh_of_neg (by omega), map_zero, mul_zero]

private theorem hall_iterate_reduction {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP A ℓ] {s e : ℕ}
    (f : IntegralComplete →+* A) (D : Derivation K A A)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (Q : IntegralComplete) :
    (⇑D)^[ℓ ^ e] (f Q) = f (hallDerivationR (R := ℤ) (ℓ ^ e * s) Q) := by
  let G := frobeniusIterate ℓ D e
  have hf : Function.Semiconj f (hallDerivationR (R := ℤ) s) D := hD
  have hX (j : ℕ+) : G (f (X j)) = f (hallDerivationR (R := ℤ) (ℓ ^ e * s) (X j)) := by
    change (frobeniusIterate ℓ D e) (f (X j)) = _
    rw [show (frobeniusIterate ℓ D e) (f (X j)) = (⇑D)^[ℓ ^ e] (f (X j))
      from congrFun (coe_frobeniusIterate ℓ D e) (f (X j)),
      ← hf.iterate_right, iterate_hallDerivationR_X, hallDerivationR_X]
  rw [← congrFun (coe_frobeniusIterate ℓ D e) (f Q)]
  change G (f Q) = _
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = (c : IntegralComplete) from map_intCast C c, map_intCast, Derivation.map_intCast,
      Derivation.map_intCast, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hX]

private theorem coeff_iterate {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (F : PowerSeries A) (r n : ℕ) :
    (((⇑(powerCoefficientDerivation D))^[r]) F).coeff n = (⇑D)^[r] (F.coeff n) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', coeff_power_deriv, ih, Function.iterate_succ_apply']

private theorem deriv_rescale {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) {τ : A} (hτ : D τ = 0) (F : PowerSeries A) :
    powerCoefficientDerivation D (PowerSeries.rescale τ F) =
      PowerSeries.rescale τ (powerCoefficientDerivation D F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_power_deriv, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    coeff_power_deriv, Derivation.leibniz, Derivation.leibniz_pow, hτ]
  simp [smul_eq_mul]

private theorem reduced_aligned {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP A ℓ] {e s k : ℕ}
    (hclock : ℓ ^ e * s = k * ω.period.toNat) (hk : 0 < k)
    (f : IntegralComplete →+* A) (D : Derivation K A A) {τ : A} (hτ : D τ = 0)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P)) :
    ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) ↑(reducedRowUnit ω f τ) =
      (PowerSeries.C (f (liftSigma ω) * f (liftZ (ooChi ω)) ^ k * τ ^ k) *
        PowerSeries.X ^ k) * (↑(reducedRowUnit ω f τ) : PowerSeries A) := by
  let F := integralRowSeries ω
  let φ := (PowerSeries.rescale τ).comp (PowerSeries.map f)
  have hrescale : Function.Semiconj (PowerSeries.rescale τ) (powerCoefficientDerivation D)
      (powerCoefficientDerivation D) := fun U => (deriv_rescale D hτ U).symm
  have halign : ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (PowerSeries.map f F) =
      PowerSeries.map f (powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat)) F) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_iterate, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_power_deriv, hall_iterate_reduction f D hD, hclock]
  change ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (PowerSeries.rescale τ (PowerSeries.map f F)) =
    (_ * _) * φ F
  rw [← hrescale.iterate_right _ (PowerSeries.map f F), halign]
  rw [show F = integralRowSeries ω from rfl, integral_modified_row_aligned hω ho hk]
  have hC (c : IntegralComplete) : φ (PowerSeries.C c) = PowerSeries.C (f c) := by
    change PowerSeries.rescale τ (PowerSeries.map f (PowerSeries.C c)) = _
    rw [PowerSeries.map_C]
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · simp [h]
    · rw [mul_zero]
  have hX : φ PowerSeries.X = PowerSeries.C τ * PowerSeries.X := by
    change PowerSeries.rescale τ (PowerSeries.map f PowerSeries.X) = _
    rw [PowerSeries.map_X, PowerSeries.rescale_X]
  change φ (PowerSeries.C (liftSigma ω * liftZ (ooChi ω) ^ k) *
    (PowerSeries.X ^ k * F)) = _ * φ F
  rw [map_mul φ, map_mul φ, map_pow φ, hC, hX, mul_pow, map_mul f, map_pow f]
  calc
    _ = (PowerSeries.C (f (liftSigma ω) * f (liftZ (ooChi ω)) ^ k) *
        PowerSeries.C τ ^ k * PowerSeries.X ^ k) * φ F := by ring
    _ = _ := by rw [← map_pow PowerSeries.C, ← map_mul PowerSeries.C]

private theorem residue_hall_action {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {p s : ℕ} (hp : 0 < p) (hs : 0 < s) (f : IntegralComplete →+* A)
    (D : Derivation K A A)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (m : ℕ) (i : Fin p) :
    D (completeResidue f m i) =
      if m * p + (i : ℕ) < s then 0
      else completeResidue f ((m * p + (i : ℕ) - s) / p)
        ⟨(m * p + (i : ℕ) - s) % p, Nat.mod_lt _ hp⟩ := by
  unfold completeResidue
  rw [← hD, hallDerivationR_hallGen hs]
  split_ifs with hh
  · rw [hallGen_of_neg (by omega), map_zero]
  · congr 1
    apply congrArg (hallGen (R := ℤ))
    have he := Nat.mod_add_div (m * p + (i : ℕ) - s) p
    change _ = (((m * p + (i : ℕ) - s) / p * p + (m * p + (i : ℕ) - s) % p : ℕ) : ℤ)
    rw [← Nat.cast_sub (Nat.le_of_not_gt hh)]
    exact congrArg (fun n : ℕ => (n : ℤ)) (he.symm.trans (by ac_rfl))

private theorem harmonic_pos {ℓ e s k p : ℕ} (hp : 0 < p)
    (hclock : ℓ ^ e * s = k * p) (hk : ¬ ℓ ∣ k) : 0 < s := by
  by_contra! hn
  have hzero : s = 0 := by omega
  rw [hzero, mul_zero] at hclock
  have hk₀ := (mul_eq_zero.mp hclock.symm).resolve_right hp.ne'
  exact hk (hk₀.symm ▸ dvd_zero ℓ)

/-- `thm:hall-tail` from a reduced fixed-coefficient presentation of the
actual modified row unit. The transfer supplies the compatibility and
nonvanishing inputs for prime-field calculation; leakage is a conclusion. -/
theorem positive_hall_tail_of_transfer {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {ℓ e s k : ℕ} [Fact ℓ.Prime]
    (he : 0 < e) (hclock : ℓ ^ e * s = k * ω.period.toNat)
    (hk : ¬ ℓ ∣ k) (j : ℕ+) (hj : k - s / ω.period.toNat + 1 ≤ (j : ℕ))
    (T : PrimeTransfer ω ℓ s) : pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  let _ : CommRing T.K := T.ringK
  let _ : Field T.A := T.fieldA
  let _ : Algebra T.K T.A := T.algebra
  let _ : CharP T.A ℓ := T.characteristic
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hs := harmonic_pos hp hclock hk
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h.symm ▸ dvd_zero ℓ))
  have hε : T.reduction (liftSigma ω) * T.reduction (liftZ (ooChi ω)) ^ k * T.scale ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (reduce_sign_ne_zero T.reduction ω)
      (pow_ne_zero _ T.covariance_ne_zero)) (pow_ne_zero _ T.scale_ne_zero)
  have hAligned := reduced_aligned hω.1 ho hclock hk₀ T.reduction T.hall
    T.scale_fixed T.hall_compatible
  have h := hall_tail_from_rational_transfer T.hall (reducedRowUnit ω T.reduction T.scale)
    (completeResidue T.reduction) T.partials T.numerator T.denominator hp he hk hε hAligned
    T.denominator_ne_zero T.presentation
    (residue_hall_action hp hs T.reduction T.hall T.hall_compatible) T.partial_on_residue hj
  rw [reduced_log_coefficient ω T.reduction T.hall T.scale_fixed T.hall_compatible] at h
  have hI : (integralHallLog ω s).coeff (j : ℕ) ≠ 0 := fun hz => h (by simp [hz])
  have hr : ratMap ((integralHallLog ω s).coeff (j : ℕ)) ≠ 0 := fun hz =>
    hI (map_intCast_injective (hz.trans (map_zero ratMap).symm))
  rw [integer_log_coeff_mul ω hω.1.readoutLegal s j]
  apply mul_ne_zero _ hr
  rw [← map_natCast (C : ℚ →+* Lambda)]
  exact C_ne_zero.mpr (by exact_mod_cast j.ne_zero)

/-- Concrete positive-width Hall leakage when all low generators are fixed
because the harmonic is at least the ordinary period. -/
theorem positive_hall_tail_of_period_le {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {ℓ e s k : ℕ} [Fact ℓ.Prime]
    (he : 0 < e) (hps : ω.period.toNat ≤ s) (hclock : ℓ ^ e * s = k * ω.period.toNat)
    (hk : ¬ ℓ ∣ k) (j : ℕ+) (hj : k - s / ω.period.toNat + 1 ≤ (j : ℕ)) :
    pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  obtain ⟨T⟩ := positive_prime_transfer_of_period_le ℓ hω ho hps
  exact positive_hall_tail_of_transfer hω ho he hclock hk j hj T

/-- Concrete positive-width Hall leakage for a positive harmonic of the
literal landed mixed chart. No width bound or fixed-field premise is added. -/
theorem positive_hall_tail_of_landed {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {q ℓ e s k : ℕ} [Fact ℓ.Prime]
    (hland : HasMixedChartAt ω.E q) (hqs : q ∣ s)
    (he : 0 < e) (hclock : ℓ ^ e * s = k * ω.period.toNat)
    (hk : ¬ ℓ ∣ k) (j : ℕ+) (hj : k - s / ω.period.toNat + 1 ≤ (j : ℕ)) :
    pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hs := harmonic_pos hp hclock hk
  obtain ⟨T⟩ := positive_prime_transfer_of_landed ℓ hω ho hland hs hqs
  exact positive_hall_tail_of_transfer hω ho he hclock hk j hj T

end
end SkewPeriodComparison.PositiveReadoutHallTail
