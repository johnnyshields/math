-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyReadoutHallTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyReadoutHallTail.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyReadoutHallTail.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryPrimeTransfer

/-!
# Hall tails for the two empty readings

For `thm:hall-tail` the horizontal and vertical readings use their own
integral row unit and signed covariance scale. Newton's identity is used
only after returning to characteristic zero, so the nonzero residue of the
integral logarithmic coefficient also applies when the prime divides the
power-sum index.
-/

namespace SkewPeriodComparison.EmptyReadoutHallTail

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed HallIntegralLift HallTail OrdinaryTransfer OrdinaryPrimeTransfer MvPolynomial

noncomputable section

private theorem readout_period_pos {ω : MarkedInner} (hw : ω.IsReadoutLegal) :
    0 < ω.period.toNat := by
  rcases hw with h | ⟨hE, he⟩
  · have := h.period_pos
    omega
  · rw [he, SkewMarkedFactor.empty_period_eq]
    have := (emptyMarkH_isLegal hE).period_pos
    omega

private theorem rat_hallGen (b : ℤ) : ratMap (hallGen (R := ℤ) b) = hh b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb, map_zero]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]
    simp [ratMap]

private theorem rat_hall (s : ℕ) (f : IntegralComplete) :
    ratMap (hallDerivationR (R := ℤ) s f) = pDeriv s (ratMap f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ratMap]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X f j ih =>
    have hX : ratMap (X j) = X j := by simp [ratMap]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, ih,
      hallDerivationR_X, rat_hallGen, pDeriv_X]

private theorem vertical_integral_row_map {E : Diagram} (hE : IsConnectedSkew E) :
    PowerSeries.map ratMap (integralRowSeries (emptyMarkV E)) = emptyRowSeries (emptyMarkV E) := by
  let I := Units.map (PowerSeries.rescale (-1 : IntegralComplete)).toMonoidHom
    (integralRowUnit (emptyMarkH E))
  let J := Units.map (PowerSeries.map ratMap).toMonoidHom I
  have hJ : (↑J : PowerSeries Lambda) = PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkH E)) := by
    change PowerSeries.map ratMap (PowerSeries.rescale (-1) (integralRowSeries (emptyMarkH E))) = _
    rw [← PowerSeries.rescale_map, map_neg, map_one, integral_row_map ⟨emptyMarkH_isLegal hE, rfl⟩]
  have h := empty_vertical_series_product hE
  rw [← hJ] at h
  have hV : emptyRowSeries (emptyMarkV E) = (↑J⁻¹ : PowerSeries Lambda) := by
    calc
      _ = (↑J⁻¹ : PowerSeries Lambda) * ((↑J : PowerSeries Lambda) *
          emptyRowSeries (emptyMarkV E)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h, mul_one]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, integralRowSeries, PowerSeries.coeff_mk, hV]
  change ratMap (liftZ ((PowerSeries.map ratMap (↑I⁻¹ : PowerSeries IntegralComplete)).coeff n)) = _
  rw [PowerSeries.coeff_map]
  change ratMap (liftZ (MvPolynomial.map (Int.castRingHom ℚ) _)) = _
  rw [liftZ_map]
  rfl

private theorem integral_row_map_of_readout {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (hW : ω.W = ∅) : PowerSeries.map ratMap (integralRowSeries ω) = emptyRowSeries ω := by
  rcases hω with h | ⟨hE, he⟩
  · exact integral_row_map ⟨h, hW⟩
  · exact he.symm ▸ vertical_integral_row_map hE

private theorem rat_covariance_scale {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) : ratMap (liftZ (ooChi ω)) = ooChi ω := by
  have hA : normalizerRow ω = 1 := by rw [normalizerRow, hW, cellSchur_empty]
  have hB : normalizerColumn ω = 1 := by
    rw [normalizerColumn, EsDiff.hatMarkFin_empty hW, cellSchur_empty]
  have hskew : IsSkew (hatMiddleFin ω) := by
    rcases hω with h | ⟨hE, he⟩
    · exact h.isSkew_hatMiddleFin
    · rw [he]
      exact (emptyMarkH_isLegal hE).isSkew_hatMiddleFin
  apply map_liftZ
  rw [ooChi, xi_factor_normalizers hω ho, hA, hB, mul_one, mul_one]
  apply integral_polynomial_mul
  · unfold ooSigma
    split
    · simpa only [pow_one] using (isPrimitiveIntegral_neg_one_pow 1).1
    · exact integral_polynomial_one
  · have he : IntegralPolynomial ((edgeSign ω 1 : ℤ) : Lambda) := by
      classical
      have hC : C (σ := ℕ+) (R := ℚ) ((edgeSign ω 1 : ℤ) : ℚ) =
          ((edgeSign ω 1 : ℤ) : Lambda) := map_intCast (C : ℚ →+* Lambda) _
      have he' : IntegralPolynomial (C (σ := ℕ+) (R := ℚ) ((edgeSign ω 1 : ℤ) : ℚ)) := by
        intro d
        by_cases hd : d = 0
        · exact ⟨edgeSign ω 1, by rw [MvPolynomial.coeff_C, ite_eq_left hd.symm]⟩
        · exact ⟨0, by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd), Int.cast_zero]⟩
      exact hC ▸ he'
    exact integral_polynomial_mul he (integral_polynomial_cell_schur hskew)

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

private def liftSigma (ω : MarkedInner) : IntegralComplete := if ω.case = .b then -1 else 1

private theorem rat_liftSigma (ω : MarkedInner) : ratMap (liftSigma ω) = ooSigma ω := by
  unfold liftSigma ooSigma
  split_ifs <;> simp

private theorem map_liftSigma_ne_zero {A : Type*} [CommRing A] [Nontrivial A]
    (f : IntegralComplete →+* A) (ω : MarkedInner) : f (liftSigma ω) ≠ 0 := by
  unfold liftSigma
  split_ifs <;> simp

private theorem integral_aligned_of_readout {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) {k : ℕ} (hk : 0 < k) :
    powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat))
        (integralRowSeries ω) =
      PowerSeries.C (liftSigma ω * liftZ (ooChi ω) ^ k) *
        (PowerSeries.X ^ k * integralRowSeries ω) := by
  apply PowerSeries.map_injective ratMap map_intCast_injective
  rw [rat_power_deriv, integral_row_map_of_readout hω hW]
  simp only [map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    integral_row_map_of_readout hω hW, rat_liftSigma, rat_covariance_scale hω ho hW]
  simpa only [map_mul PowerSeries.C, map_pow PowerSeries.C] using
    empty_readout_series_hall hω ho hW hk

private theorem map_series_derivative {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : PowerSeries R) :
    PowerSeries.map f (PowerSeries.derivative F) =
      PowerSeries.derivative (PowerSeries.map f F) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add,
    map_natCast, map_one]

/-- The integral logarithmic coefficient is the actual Hall derivative of the
modified power sum divided by its index in characteristic zero. -/
theorem integer_log_coeff_mul_of_readout {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (hW : ω.W = ∅) (s : ℕ) (j : ℕ+) :
    pDeriv s (compositionMap ω (pPoly j)) =
      (j : ℕ) * ratMap ((integralHallLog ω s).coeff (j : ℕ)) := by
  let F := emptyRowSeries ω
  let Z := Units.map (PowerSeries.map ratMap).toMonoidHom (integralRowUnit ω)
  let N := PowerSeries.map (compositionMap ω).toRingHom newtonSeries
  let E := coeffDeriv (pDeriv s)
  let G := PowerSeries.map ratMap (integralHallLog ω s)
  have hZ : (↑Z : PowerSeries Lambda) = F := integral_row_map_of_readout hω hW
  have hG : G * F = E F := by
    have hg : G = E F * (↑Z⁻¹ : PowerSeries Lambda) := by
      unfold G integralHallLog
      rw [map_mul, rat_power_deriv, integral_row_map_of_readout hω hW]
      rfl
    have hinv : (↑Z⁻¹ : PowerSeries Lambda) * F = 1 := by rw [← hZ, Units.inv_mul]
    rw [hg, mul_assoc, hinv, mul_one]
  have hN : N * F = PowerSeries.X * PowerSeries.derivative F := by
    have h := congrArg (PowerSeries.map (compositionMap ω).toRingHom) newtonSeries_mul_hSeries
    simpa only [map_mul, PowerSeries.map_X, map_series_derivative, emptyRowSeries, F, N] using h
  have hNE := congrArg E hN
  change coeffDeriv (pDeriv s) (N * F) =
    coeffDeriv (pDeriv s) (PowerSeries.X * PowerSeries.derivative F) at hNE
  rw [coeffDeriv_mul, coeffDeriv_mul, coeffDeriv_X, mul_zero, add_zero,
    coeffDeriv_derivative] at hNE
  change N * E F + F * E N = PowerSeries.X * PowerSeries.derivative (E F) at hNE
  have hd := congrArg PowerSeries.derivative hG
  rw [Derivation.leibniz] at hd
  simp only [smul_eq_mul] at hd
  have hNG : N * (G * F) = N * E F := congrArg (N * ·) hG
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

private theorem leakage_of_readout_reduction {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {ω : MarkedInner} (hω : ω.IsReadoutLegal) (hW : ω.W = ∅)
    (f : IntegralComplete →+* A) (D : Derivation K A A) {s : ℕ} {τ : A}
    (hτ : D τ = 0)
    (hHall : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P)) (j : ℕ+)
    (h : (powerCoefficientDerivation D ↑(reducedRowUnit ω f τ) *
      (↑(reducedRowUnit ω f τ)⁻¹ : PowerSeries A)).coeff (j : ℕ) ≠ 0) :
    pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  rw [reduced_log_coefficient ω f D hτ hHall] at h
  have hf : (integralHallLog ω s).coeff (j : ℕ) ≠ 0 := fun hz => h (by simp [hz])
  have hr : ratMap ((integralHallLog ω s).coeff (j : ℕ)) ≠ 0 := fun hz =>
    hf (map_intCast_injective (hz.trans (map_zero ratMap).symm))
  rw [integer_log_coeff_mul_of_readout hω hW s j]
  apply mul_ne_zero _ hr
  rw [← map_natCast (C : ℚ →+* Lambda)]
  exact C_ne_zero.mpr (by exact_mod_cast j.ne_zero)

private theorem map_hallGen_int {A : Type*} [CommRing A] (b : ℤ) :
    MvPolynomial.map (Int.castRingHom A) (hallGen (R := ℤ) b) = hallGen (R := A) b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hallGen_of_neg hb, map_zero]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hallGen_coe, map_X]

private theorem hall_iterate_reduction {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP A ℓ] {s e : ℕ}
    (f : IntegralComplete →+* A) (D : Derivation K A A)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (Q : IntegralComplete) :
    (⇑D)^[ℓ ^ e] (f Q) = f (hallDerivationR (R := ℤ) (ℓ ^ e * s) Q) := by
  let g := MvPolynomial.map (Int.castRingHom A) (σ := ℕ+)
  have hg (t : ℕ) : Function.Semiconj g (hallDerivationR (R := ℤ) t) (hallDerivationR (R := A) t) := by
    intro P
    change MvPolynomial.map (Int.castRingHom A) (hallDerivationR t P) =
      hallDerivationR t (MvPolynomial.map (Int.castRingHom A) P)
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_X, ha,
        hallDerivationR_X, map_hallGen_int]
  let E := MvPolynomial.eval (fun j => f (X j))
  have hE (P : IntegralComplete) : E (g P) = f P := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      change MvPolynomial.eval _ (MvPolynomial.map (Int.castRingHom A) (C a)) = _
      rw [map_C, eval_C]
      change (a : A) = f (C a)
      rw [show C a = (a : IntegralComplete) from map_intCast C a, map_intCast]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha => simp only [E, g, map_mul, map_X, eval_X] at ha ⊢; rw [ha]
  have hf : Function.Semiconj f (hallDerivationR (R := ℤ) s) D := hD
  calc
    _ = f ((⇑(hallDerivationR (R := ℤ) s))^[ℓ ^ e] Q) :=
      (hf.iterate_right _ Q).symm
    _ = E (((⇑(hallDerivationR (R := A) s))^[ℓ ^ e]) (g Q)) := by
      rw [← (hg s).iterate_right _ Q, hE]
    _ = _ := by
      rw [iterate_hallDerivationR ℓ s e, ← hg (ℓ ^ e * s) Q, hE]

private theorem coeff_iterate {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (F : PowerSeries A) (r n : ℕ) :
    (((⇑(powerCoefficientDerivation D))^[r]) F).coeff n = (⇑D)^[r] (F.coeff n) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', coeff_power_deriv, ih, Function.iterate_succ_apply']

private theorem power_deriv_rescale {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) {τ : A} (hτ : D τ = 0) (F : PowerSeries A) :
    powerCoefficientDerivation D (PowerSeries.rescale τ F) =
      PowerSeries.rescale τ (powerCoefficientDerivation D F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_power_deriv, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    coeff_power_deriv, Derivation.leibniz, Derivation.leibniz_pow, hτ]
  simp [smul_eq_mul]

private theorem reduced_aligned_of_readout {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary) (hW : ω.W = ∅)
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
      (powerCoefficientDerivation D) := fun U => (power_deriv_rescale D hτ U).symm
  have halign : ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (PowerSeries.map f F) =
      PowerSeries.map f (powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat)) F) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_iterate, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_power_deriv, hall_iterate_reduction f D hD, hclock]
  change ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (PowerSeries.rescale τ (PowerSeries.map f F)) =
    (_ * _) * φ F
  rw [← hrescale.iterate_right _ (PowerSeries.map f F), halign]
  rw [show F = integralRowSeries ω from rfl, integral_aligned_of_readout hω ho hW hk]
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
  split_ifs with h
  · rw [hallGen_of_neg (by omega), map_zero]
  · congr 1
    apply congrArg (hallGen (R := ℤ))
    have he := Nat.mod_add_div (m * p + (i : ℕ) - s) p
    change _ = (((m * p + (i : ℕ) - s) / p * p +
      (m * p + (i : ℕ) - s) % p : ℕ) : ℤ)
    rw [← Nat.cast_sub (Nat.le_of_not_gt h)]
    exact congrArg (fun n : ℕ => (n : ℤ)) (by
      calc
        _ = _ := he.symm
        _ = _ := by ac_rfl)

/-- The integral logarithmic lift for either supplied empty reading, given
the actual reduced prime transfer at the chosen harmonic. -/
theorem empty_readout_hall_tail_of_transfer {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) {ℓ e s k : ℕ} [Fact ℓ.Prime]
    (he : 0 < e) (hs : 0 < s) (hclock : ℓ ^ e * s = k * ω.period.toNat)
    (hk : ¬ ℓ ∣ k) (j : ℕ+) (hj : k - s / ω.period.toNat + 1 ≤ (j : ℕ))
    (T : PrimeTransfer ω ℓ s) : pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  let _ : CommRing T.K := T.ringK
  let _ : Field T.A := T.fieldA
  let _ : Algebra T.K T.A := T.algebra
  let _ : CharP T.A ℓ := T.characteristic
  have hp := readout_period_pos hω
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h.symm ▸ dvd_zero ℓ))
  have hε : T.reduction (liftSigma ω) * T.reduction (liftZ (ooChi ω)) ^ k * T.scale ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (map_liftSigma_ne_zero T.reduction ω)
      (pow_ne_zero _ T.covariance_ne_zero)) (pow_ne_zero _ T.scale_ne_zero)
  have hAligned := reduced_aligned_of_readout hω ho hW hclock hk₀ T.reduction T.hall
    T.scale_fixed T.hall_compatible
  have h := hall_tail_from_rational_transfer T.hall (reducedRowUnit ω T.reduction T.scale)
    (completeResidue T.reduction) T.partials T.numerator T.denominator hp
    he hk hε hAligned T.denominator_ne_zero T.presentation
    (residue_hall_action hp hs T.reduction T.hall T.hall_compatible) T.partial_on_residue hj
  exact leakage_of_readout_reduction hω hW T.reduction T.hall T.scale_fixed T.hall_compatible j h

/-- The actual Hall-tail conclusion for either supplied legal empty reading.
The vertical branch is read through `IsReadoutLegal`, not through gluing legality. -/
theorem empty_readout_hall_tail {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) (q : ℕ) : EmptyTransferHallTail ω q := by
  intro hland ℓ e s k hℓ he hs hqs hclock hk j hj
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨T⟩ := empty_readout_prime_transfer ℓ hω hW hland hs hqs
  exact empty_readout_hall_tail_of_transfer hω ho hW he hs hclock hk j hj T

end
end SkewPeriodComparison.EmptyReadoutHallTail
