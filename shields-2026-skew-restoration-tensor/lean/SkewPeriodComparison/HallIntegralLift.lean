-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/HallIntegralLift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/HallIntegralLift.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/HallIntegralLift.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptySourceMixed
import SkewPeriodComparison.HallTail
import SkewRibbonPeriod.Aligned.FreshPrimitive
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Integral lift of the Hall-tail coefficients

The logarithmic derivative is formed in the complete-variable ring over the integers.
Newton's identity multiplies its coefficient by the index after embedding in `ℚ`;
reduction of the coefficient does not divide by the index in prime characteristic.
-/

namespace SkewPeriodComparison.HallIntegralLift

open MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed HallTail

noncomputable section

/-- The integral complete-variable ring. -/
abbrev IntegralComplete := MvPolynomial ℕ+ ℤ

/-- The coefficient embedding from integral complete polynomials into `Λ`. -/
def ratMap : IntegralComplete →+* Lambda := MvPolynomial.map (Int.castRingHom ℚ)

private theorem map_hallGen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℤ) :
    MvPolynomial.map f (hallGen (R := R) j) = hallGen (R := S) j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [hallGen_of_neg h, hallGen_of_neg h, map_zero]
  · simp [hallGen]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have hn : 0 < n := by omega
    let a : ℕ+ := ⟨n, hn⟩
    exact (show MvPolynomial.map f (hallGen (R := R) ((a : ℕ) : ℤ)) =
      hallGen (R := S) ((a : ℕ) : ℤ) by rw [hallGen_coe, hallGen_coe, map_X])

private theorem map_hallDerivation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ) (F : MvPolynomial ℕ+ R) :
    MvPolynomial.map f (hallDerivationR s F) = hallDerivationR s (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j ih =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_X, ih,
      hallDerivationR_X, map_hallGen]

private theorem hh_eq_hallGen (j : ℤ) : SkewGluing.hh j = hallGen (R := ℚ) j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [SkewGluing.hh_of_neg h, hallGen_of_neg h]
  · simp [hallGen]
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : (k : ℤ) = j := by change (j.toNat : ℤ) = j; omega
    rw [← hk, SkewGluing.hh_pnat, hallGen_coe]

private theorem hallDerivation_rat (s : ℕ) : hallDerivationR (R := ℚ) s = pDeriv s := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [hallDerivationR_X, pDeriv_X, hh_eq_hallGen]

private theorem map_integer_hall (s : ℕ) (F : IntegralComplete) :
    ratMap (hallDerivationR s F) = pDeriv s (ratMap F) := by
  change MvPolynomial.map (Int.castRingHom ℚ) (hallDerivationR s F) = _
  rw [map_hallDerivation, hallDerivation_rat, ratMap]

/-- Every empty row-power coefficient is integral, including the genuine degree-zero term. -/
theorem empty_row_integral {ω : MarkedInner} (hω : ω.IsLegalEmpty) (n : ℕ) :
    IntegralPolynomial ((emptyRowSeries ω).coeff n) := by
  by_cases hn : n = 0
  · rw [hn, empty_row_series_constant]
    exact integral_polynomial_one
  · let j : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    change IntegralPolynomial ((emptyRowSeries ω).coeff (j : ℕ))
    rw [empty_row_series_coeff hω j]
    exact integral_polynomial_cell_schur (rowComposite_connected hω.1 j).1.1

/-- The integral coefficient realization of the original empty row series. -/
def integralRowSeries (ω : MarkedInner) : PowerSeries IntegralComplete :=
  PowerSeries.mk fun n => liftZ ((emptyRowSeries ω).coeff n)

theorem integral_row_map {ω : MarkedInner} (hω : ω.IsLegalEmpty) :
    PowerSeries.map ratMap (integralRowSeries ω) = emptyRowSeries ω := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, integralRowSeries, PowerSeries.coeff_mk]
  exact map_liftZ (empty_row_integral hω n)

private theorem integral_row_constant (ω : MarkedInner) :
    PowerSeries.constantCoeff (integralRowSeries ω) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, integralRowSeries, PowerSeries.coeff_mk,
    empty_row_series_constant]
  exact map_intCast_injective (by rw [map_liftZ integral_polynomial_one, map_one])

/-- The empty row series is already a unit in the integral ring, with no localization. -/
def integralRowUnit (ω : MarkedInner) : (PowerSeries IntegralComplete)ˣ where
  val := integralRowSeries ω
  inv := PowerSeries.invOfUnit (integralRowSeries ω) 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (integral_row_constant ω)
  inv_val := PowerSeries.invOfUnit_mul _ _ (integral_row_constant ω)

/-- The integral logarithmic derivative `δₛF / F`. -/
def integralHallLog (ω : MarkedInner) (s : ℕ) : PowerSeries IntegralComplete :=
  powerCoefficientDerivation (hallDerivationR (R := ℤ) s) (integralRowSeries ω) *
    (↑(integralRowUnit ω)⁻¹ : PowerSeries IntegralComplete)

private theorem coeff_power_derivation {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (F : PowerSeries A) (n : ℕ) :
    (powerCoefficientDerivation D F).coeff n = D (F.coeff n) := by
  change (PowerSeries.mk fun m => D (F.coeff m)).coeff n = _
  exact PowerSeries.coeff_mk _ _

private theorem map_powerCoefficientDerivation {K L A B : Type*}
    [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    (f : A →+* B) (D : Derivation K A A) (E : Derivation L B B)
    (h : ∀ a : A, f (D a) = E (f a)) (F : PowerSeries A) :
    PowerSeries.map f (powerCoefficientDerivation D F) =
      powerCoefficientDerivation E (PowerSeries.map f F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_power_derivation, coeff_power_derivation, PowerSeries.coeff_map]
  exact h _

/-- The reduced unit in the `t` coordinate, with `z = τ t`. -/
def reducedRowUnit {A : Type*} [CommRing A] (ω : MarkedInner)
    (f : IntegralComplete →+* A) (τ : A) : (PowerSeries A)ˣ :=
  Units.map (((PowerSeries.rescale τ).comp (PowerSeries.map f)).toMonoidHom) (integralRowUnit ω)

private theorem powerCoefficientDerivation_rescale {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    {τ : A} (hτ : D τ = 0) (F : PowerSeries A) :
    powerCoefficientDerivation D (PowerSeries.rescale τ F) =
      PowerSeries.rescale τ (powerCoefficientDerivation D F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_power_derivation]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
  rw [coeff_power_derivation]
  rw [Derivation.leibniz, Derivation.leibniz_pow, hτ]
  simp [smul_eq_mul]

/-- Reduction and the fixed rescaling commute with the integral logarithmic derivative.
The coefficient on the right is reduced directly; no prime-field division by `j` occurs. -/
theorem reduced_log_coefficient {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (ω : MarkedInner) (f : IntegralComplete →+* A) (D : Derivation K A A)
    {s : ℕ} {τ : A} (hτ : D τ = 0)
    (hHall : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (j : ℕ) :
    (powerCoefficientDerivation D ↑(reducedRowUnit ω f τ) *
        (↑(reducedRowUnit ω f τ)⁻¹ : PowerSeries A)).coeff j =
      τ ^ j * f ((integralHallLog ω s).coeff j) := by
  have h : PowerSeries.rescale τ (PowerSeries.map f (integralHallLog ω s)) =
      powerCoefficientDerivation D ↑(reducedRowUnit ω f τ) *
        (↑(reducedRowUnit ω f τ)⁻¹ : PowerSeries A) := by
    unfold integralHallLog
    rw [map_mul, map_powerCoefficientDerivation f _ D hHall, map_mul,
      ← powerCoefficientDerivation_rescale D hτ]
    rfl
  rw [← h, PowerSeries.coeff_rescale, PowerSeries.coeff_map]


private theorem map_series_derivative {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : PowerSeries R) :
    PowerSeries.map f (PowerSeries.derivative F) =
      PowerSeries.derivative (PowerSeries.map f F) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add,
    map_natCast, map_one]

private theorem mapped_newton (ω : MarkedInner) :
    PowerSeries.map (compositionMap ω).toRingHom newtonSeries * emptyRowSeries ω =
      PowerSeries.X * PowerSeries.derivative (emptyRowSeries ω) := by
  have h := congrArg (PowerSeries.map (compositionMap ω).toRingHom) newtonSeries_mul_hSeries
  simpa only [map_mul, PowerSeries.map_X, map_series_derivative, emptyRowSeries] using h

private theorem powerCoefficientDerivation_rat (s : ℕ) (F : PowerSeries Lambda) :
    powerCoefficientDerivation (pDeriv s) F = coeffDeriv (pDeriv s) F := by
  ext n
  rw [coeff_power_derivation, coeff_coeffDeriv]

private theorem integer_log_rat {ω : MarkedInner} (hω : ω.IsLegalEmpty) (s : ℕ) :
    PowerSeries.map ratMap (integralHallLog ω s) =
      coeffDeriv (pDeriv s) (emptyRowSeries ω) *
        (↑(Units.map (PowerSeries.map ratMap).toMonoidHom (integralRowUnit ω))⁻¹ :
          PowerSeries Lambda) := by
  unfold integralHallLog
  rw [map_mul, map_powerCoefficientDerivation ratMap _ (pDeriv s) (map_integer_hall s),
    integral_row_map hω, powerCoefficientDerivation_rat]
  rfl

/-- Newton's identity at the original parameter `z`. In characteristic zero the `j`th
coefficient of the integral log derivative, multiplied by `j`, is the actual Hall
derivative of the `j`th modified power sum. -/
theorem integer_log_coeff_mul {ω : MarkedInner} (hω : ω.IsLegalEmpty)
    (s : ℕ) (j : ℕ+) :
    pDeriv s (compositionMap ω (pPoly j)) =
      (j : ℕ) * ratMap ((integralHallLog ω s).coeff (j : ℕ)) := by
  let F := emptyRowSeries ω
  let Z := Units.map (PowerSeries.map ratMap).toMonoidHom (integralRowUnit ω)
  let N := PowerSeries.map (compositionMap ω).toRingHom newtonSeries
  let E := coeffDeriv (pDeriv s)
  let G := PowerSeries.map ratMap (integralHallLog ω s)
  have hZ : (↑Z : PowerSeries Lambda) = F := integral_row_map hω
  have hG : G * F = E F := by
    have hg : G = E F * (↑Z⁻¹ : PowerSeries Lambda) := integer_log_rat hω s
    have hinv : (↑Z⁻¹ : PowerSeries Lambda) * F = 1 := by rw [← hZ, Units.inv_mul]
    rw [hg, mul_assoc, hinv, mul_one]
  have hN : N * F = PowerSeries.X * PowerSeries.derivative F := mapped_newton ω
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
    have hh := congrArg (fun U : PowerSeries Lambda => U * (↑Z⁻¹ : PowerSeries Lambda))
      hcancel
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
    rw [hn, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    rw [Nat.cast_succ]
  rw [hXD] at hcoeff
  change pDeriv s (compositionMap ω (pPoly j)) =
    ((PowerSeries.map ratMap (integralHallLog ω s)).coeff (j : ℕ)) *
      ((j : ℕ) : Lambda) at hcoeff
  rw [PowerSeries.coeff_map] at hcoeff
  simpa only [mul_comm] using hcoeff

/-- The integral lift of `δₛ Φ(pⱼ)/j`, with division only in characteristic zero. -/
theorem integer_log_coeff {ω : MarkedInner} (hω : ω.IsLegalEmpty) (s : ℕ) (j : ℕ+) :
    ratMap ((integralHallLog ω s).coeff (j : ℕ)) =
      C (((j : ℕ) : ℚ)⁻¹) * pDeriv s (compositionMap ω (pPoly j)) := by
  have hj : ((j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast j.ne_zero
  rw [integer_log_coeff_mul hω s j, ← mul_assoc, ← map_natCast (C : ℚ →+* Lambda),
    ← C_mul, inv_mul_cancel₀ hj, C_1, one_mul]

/-- Nonvanishing of the reduced logarithmic coefficient implies the characteristic-zero
Hall leakage, even when the prime divides the power-sum index. -/
theorem leakage_of_reduced_coefficient {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {ω : MarkedInner} (hω : ω.IsLegalEmpty) (f : IntegralComplete →+* A)
    (D : Derivation K A A) {s : ℕ} {τ : A} (hτ : D τ = 0)
    (hHall : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (j : ℕ+)
    (h : (powerCoefficientDerivation D ↑(reducedRowUnit ω f τ) *
      (↑(reducedRowUnit ω f τ)⁻¹ : PowerSeries A)).coeff (j : ℕ) ≠ 0) :
    pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  rw [reduced_log_coefficient ω f D hτ hHall] at h
  have hf : (integralHallLog ω s).coeff (j : ℕ) ≠ 0 := by
    intro hz
    exact h (by simp [hz])
  have hr : ratMap ((integralHallLog ω s).coeff (j : ℕ)) ≠ 0 := by
    intro hz
    exact hf (map_intCast_injective (hz.trans (map_zero ratMap).symm))
  rw [integer_log_coeff_mul hω s j]
  apply mul_ne_zero _ hr
  rw [← map_natCast (C : ℚ →+* Lambda)]
  exact C_ne_zero.mpr (by exact_mod_cast j.ne_zero)

/-- The residue variables of the reduced complete-variable ring, including its degree-zero
term. These are the same generators on which the Hall derivative shifts the complete index. -/
def completeResidue {A : Type*} [CommRing A] {p : ℕ}
    (f : IntegralComplete →+* A) (m : ℕ) (i : Fin p) : A :=
  f (hallGen (R := ℤ) ((m * p + (i : ℕ) : ℕ) : ℤ))

private theorem complete_residue_hall {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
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

private theorem reduced_hall_iterate {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP A ℓ] (f : IntegralComplete →+* A)
    (D : Derivation K A A) (s e : ℕ)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P))
    (P : IntegralComplete) :
    (⇑D)^[ℓ ^ e] (f P) = f (hallDerivationR (R := ℤ) (ℓ ^ e * s) P) := by
  let g := Int.castRingHom A
  let y (i : ℕ+) := f (X i)
  have heval (Q : IntegralComplete) : eval y (MvPolynomial.map g Q) = f Q := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [map_C, eval_C]
      change (c : A) = f (C c)
      have hC := map_intCast (C : ℤ →+* IntegralComplete) c
      change C c = (c : IntegralComplete) at hC
      rw [hC, map_intCast]
    | add Q R hQ hR => simp only [map_add, hQ, hR]
    | mul_X Q i hQ => simp only [map_mul, map_X, eval_X, hQ, y]
  have hf : Function.Semiconj f (hallDerivationR (R := ℤ) s) D := hD
  have hg : Function.Semiconj (MvPolynomial.map g) (hallDerivationR (R := ℤ) s)
      (hallDerivationR (R := A) s) := map_hallDerivation g s
  calc
    _ = f ((⇑(hallDerivationR (R := ℤ) s))^[ℓ ^ e] P) :=
      (hf.iterate_right _ P).symm
    _ = eval y (((⇑(hallDerivationR (R := A) s))^[ℓ ^ e]) (MvPolynomial.map g P)) := by
      rw [← hg.iterate_right _ P, heval]
    _ = _ := by rw [iterate_hallDerivationR ℓ s e, ← map_hallDerivation, heval]

private theorem coeff_iterate_power_derivation {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (F : PowerSeries A) (r n : ℕ) :
    (((⇑(powerCoefficientDerivation D))^[r]) F).coeff n = (⇑D)^[r] (F.coeff n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_power_derivation, ih, Function.iterate_succ_apply']

private def integralSigma (ω : MarkedInner) : IntegralComplete :=
  if ω.case = .b then -1 else 1

private theorem map_integralSigma (ω : MarkedInner) :
    ratMap (integralSigma ω) = ooSigma ω := by
  unfold integralSigma ooSigma
  split_ifs <;> simp

private theorem map_integralSigma_ne_zero {A : Type*} [CommRing A] [Nontrivial A]
    (f : IntegralComplete →+* A) (ω : MarkedInner) : f (integralSigma ω) ≠ 0 := by
  unfold integralSigma
  split_ifs <;> simp

private theorem empty_chi_integral {ω : MarkedInner} (hω : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary) : IntegralPolynomial (ooChi ω) := by
  have hA : normalizerRow ω = 1 := by rw [normalizerRow, hω.2, cellSchur_empty]
  have hB : normalizerColumn ω = 1 := by
    rw [normalizerColumn, EsDiff.hatMarkFin_empty hω.2, cellSchur_empty]
  rw [ooChi_eq hω.1 ho, hA, hB, one_mul, one_mul]
  exact integral_polynomial_mul (isPrimitiveIntegral_neg_one_pow _).1
    (integral_polynomial_cell_schur hω.1.isSkew_hatMiddleFin)

private theorem integral_aligned {ω : MarkedInner} (hω : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary) {k : ℕ} (hk : 0 < k) :
    powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat))
        (integralRowSeries ω) =
      PowerSeries.C (integralSigma ω * liftZ (ooChi ω) ^ k) *
        (PowerSeries.X ^ k * integralRowSeries ω) := by
  apply PowerSeries.map_injective ratMap map_intCast_injective
  have hχ : ratMap (liftZ (ooChi ω)) = ooChi ω := map_liftZ (empty_chi_integral hω ho)
  rw [map_powerCoefficientDerivation ratMap _ _ (map_integer_hall _),
    integral_row_map hω, powerCoefficientDerivation_rat]
  simp only [map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, integral_row_map hω,
    map_integralSigma, hχ]
  simpa only [map_mul, map_pow] using empty_row_series_hall hω ho hk

private theorem rescale_C {A : Type*} [CommRing A] (τ c : A) :
    PowerSeries.rescale τ (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · rw [mul_zero]

/-- Bell iteration and the actual empty ordinary covariance give the aligned parameter
monomial. The transfer need only provide the nonzero reduced covariance scale. -/
theorem reduced_aligned {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {ω : MarkedInner} (hω : ω.IsLegalEmpty) (ho : ω.IsOrdinary)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP A ℓ] {e s k : ℕ}
    (hclock : ℓ ^ e * s = k * ω.period.toNat) (hk : 0 < k)
    (f : IntegralComplete →+* A) (D : Derivation K A A)
    {τ : A} (hτ : D τ = 0)
    (hD : ∀ P : IntegralComplete, f (hallDerivationR (R := ℤ) s P) = D (f P)) :
    ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) ↑(reducedRowUnit ω f τ) =
      (PowerSeries.C (f (integralSigma ω) * f (liftZ (ooChi ω)) ^ k * τ ^ k) *
        PowerSeries.X ^ k) * (↑(reducedRowUnit ω f τ) : PowerSeries A) := by
  let F := integralRowSeries ω
  let f₀ := PowerSeries.map f
  let rescale := PowerSeries.rescale τ
  have hrescale : Function.Semiconj rescale (powerCoefficientDerivation D)
      (powerCoefficientDerivation D) :=
    fun S => (powerCoefficientDerivation_rescale D hτ S).symm
  have halign : ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (f₀ F) =
      f₀ (powerCoefficientDerivation (hallDerivationR (R := ℤ) (k * ω.period.toNat)) F) := by
    apply PowerSeries.ext
    intro n
    change (((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (PowerSeries.map f F)).coeff n =
      (PowerSeries.map f (powerCoefficientDerivation
        (hallDerivationR (R := ℤ) (k * ω.period.toNat)) F)).coeff n
    rw [coeff_iterate_power_derivation, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_power_derivation, reduced_hall_iterate f D s e hD, hclock]
  change ((⇑(powerCoefficientDerivation D))^[ℓ ^ e]) (rescale (f₀ F)) =
    (_ * _) * rescale (f₀ F)
  rw [← hrescale.iterate_right _ (f₀ F), halign]
  rw [show F = integralRowSeries ω from rfl, integral_aligned hω ho hk]
  let φ := rescale.comp f₀
  have hC (c : IntegralComplete) : φ (PowerSeries.C c) = PowerSeries.C (f c) := by
    change PowerSeries.rescale τ (PowerSeries.map f (PowerSeries.C c)) = _
    rw [PowerSeries.map_C, rescale_C]
  have hX : φ PowerSeries.X = PowerSeries.C τ * PowerSeries.X := by
    change PowerSeries.rescale τ (PowerSeries.map f PowerSeries.X) = _
    rw [PowerSeries.map_X, PowerSeries.rescale_X]
  change φ (PowerSeries.C (integralSigma ω * liftZ (ooChi ω) ^ k) *
    (PowerSeries.X ^ k * F)) = _ * φ F
  rw [map_mul φ, map_mul φ, map_pow φ, hC, hX, mul_pow, map_mul f, map_pow f]
  calc
    _ = (PowerSeries.C (f (integralSigma ω) * f (liftZ (ooChi ω)) ^ k) *
        PowerSeries.C τ ^ k * PowerSeries.X ^ k) * φ F := by ring
    _ = _ := by rw [← map_pow PowerSeries.C, ← map_mul PowerSeries.C]

/-- Prime-field transfer data for the actual reduced row series. The coefficient
derivations are over the fixed coefficient ring of the presentation. -/
structure PrimeTransfer (ω : MarkedInner) (ℓ s : ℕ) where
  K : Type
  A : Type
  [ringK : CommRing K]
  [fieldA : Field A]
  [algebra : Algebra K A]
  [characteristic : CharP A ℓ]
  reduction : IntegralComplete →+* A
  hall : Derivation K A A
  scale : A
  scale_ne_zero : scale ≠ 0
  covariance_ne_zero : reduction (liftZ (ooChi ω)) ≠ 0
  scale_fixed : hall scale = 0
  hall_compatible : ∀ P : IntegralComplete,
    reduction (hallDerivationR (R := ℤ) s P) = hall (reduction P)
  partials : ℕ → Fin ω.period.toNat → Derivation K A A
  partial_on_residue : ∀ n i m l, 0 < n →
    partials n i (completeResidue reduction m l) = if m = n ∧ l = i then 1 else 0
  numerator : MvPolynomial (Option (Fin ω.period.toNat)) K
  denominator : MvPolynomial (Option (Fin ω.period.toNat)) K
  denominator_ne_zero :
    aeval (residueEvaluation (residueSeries (completeResidue reduction))) denominator ≠ 0
  presentation :
    HahnSeries.ofPowerSeries ℤ A (↑(reducedRowUnit ω reduction scale) : PowerSeries A) =
      aeval (residueEvaluation (residueSeries (completeResidue reduction))) numerator /
        aeval (residueEvaluation (residueSeries (completeResidue reduction))) denominator

/-- The rational prime-field transfer at each actual harmonic suffices for the mixed
contradiction. The leakage statement is derived, not a field of the transfer data. -/
theorem empty_transfer_hall_tail {ω : MarkedInner} {q : ℕ} (hω : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary)
    (htransfer : HasMixedChartAt ω.E q →
      ∀ {ℓ e s k : ℕ}, ℓ.Prime → 1 ≤ e → 0 < s → q ∣ s →
        ℓ ^ e * s = k * ω.period.toNat → ¬ ℓ ∣ k → Nonempty (PrimeTransfer ω ℓ s)) :
    EmptyTransferHallTail ω q := by
  intro hland ℓ e s k hℓ he hs hqs hclock hk j hj
  obtain ⟨T⟩ := htransfer hland hℓ he hs hqs hclock hk
  let _ : CommRing T.K := T.ringK
  let _ : Field T.A := T.fieldA
  let _ : Algebra T.K T.A := T.algebra
  let _ : CharP T.A ℓ := T.characteristic
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h.symm ▸ dvd_zero ℓ))
  have hε : T.reduction (integralSigma ω) * T.reduction (liftZ (ooChi ω)) ^ k *
      T.scale ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (map_integralSigma_ne_zero T.reduction ω)
      (pow_ne_zero _ T.covariance_ne_zero)) (pow_ne_zero _ T.scale_ne_zero)
  have hAligned := reduced_aligned hω ho hclock hk₀ T.reduction T.hall
    T.scale_fixed T.hall_compatible
  have h := hall_tail_from_rational_transfer T.hall (reducedRowUnit ω T.reduction T.scale)
    (completeResidue T.reduction) T.partials T.numerator T.denominator hp
    (by omega : 0 < e) hk hε hAligned T.denominator_ne_zero
    T.presentation (complete_residue_hall hp hs T.reduction T.hall T.hall_compatible) T.partial_on_residue hj
  exact leakage_of_reduced_coefficient hω T.reduction T.hall T.scale_fixed
    T.hall_compatible j h

end
end SkewPeriodComparison.HallIntegralLift
