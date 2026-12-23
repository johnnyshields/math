-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/HallTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/HallTail.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/HallTail.lean (dependency closure of the cell admission)
import SkewPeriodComparison.Bell
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Laurent Jacobian step for the Hall tail

The fresh variable in one residue series extracts a nonzero Jacobian coefficient.
The algebraic tail starts from a rational presentation with fixed coefficients; it does
not assert the geometric private-cut transfer presentation.
-/

namespace SkewPeriodComparison.HallTail

open Finset MvPolynomial
open scoped Pointwise

noncomputable section

/-- Coefficient versions of the valuation bound suffice to find a nonzero small Jacobian.
The order of the zero series is not used. -/
theorem jacobian_order_of_nonzero_coeff {A ι : Type*} [CommRing A] [Fintype ι]
    (J V : ι → LaurentSeries A) {a u : ℤ}
    (hV : ∀ i n, n < u → (V i).coeff n = 0)
    (h : (∑ i, J i * V i).coeff a ≠ 0) :
    ∃ i, J i ≠ 0 ∧ (J i).order ≤ a - u := by
  rw [HahnSeries.coeff_sum] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).mpr hi)
  obtain ⟨v, hv, n, hn, hsum⟩ := Set.mem_add.mp hm
  have hv' := (HahnSeries.mem_support _ _).mp hv
  have hn' := (HahnSeries.mem_support _ _).mp hn
  have hlu : u ≤ n := le_of_not_gt fun hl => hn' (hV i n hl)
  have hJ := HahnSeries.order_le_of_coeff_ne_zero hv'
  exact ⟨i, HahnSeries.ne_zero_of_coeff_ne_zero hv', by omega⟩

/-- A differential that acts on just one residue series, replacing it by a monomial, reads
exactly one shifted coefficient of the corresponding Jacobian. -/
theorem fresh_coefficient {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [Fintype ι] (δ : Derivation K A A) (H J : ι → LaurentSeries A)
    (G : LaurentSeries A) (i : ι) (n j : ℤ)
    (hchain : G.map δ.toLinearMap = ∑ k, J k * (H k).map δ.toLinearMap)
    (hi : (H i).map δ.toLinearMap = HahnSeries.single n 1)
    (hrest : ∀ k, k ≠ i → (H k).map δ.toLinearMap = 0) :
    δ (G.coeff j) = (J i).coeff (j - n) := by
  classical
  have h := congrArg (fun F : LaurentSeries A => F.coeff j) hchain
  change δ (G.coeff j) = (∑ k, J k * (H k).map δ.toLinearMap).coeff j at h
  rw [sum_eq_single i (fun k _ hk => by rw [hrest k hk, mul_zero])
    (fun hi => (hi (mem_univ _)).elim), hi, HahnSeries.coeff_mul_single, mul_one] at h
  exact h

/-- In the tail, `n = j - ord Jᵢ` is at least one. Differentiating the coefficient in that
fresh variable yields the leading coefficient of `Jᵢ`, so the coefficient cannot vanish. -/
theorem fresh_tail_of_chain_rule {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [Fintype ι] (D : Derivation K A A) (H J : ι → LaurentSeries A)
    (G : LaurentSeries A) {a u j : ℤ}
    (hchain : ∀ δ : Derivation K A A,
      G.map δ.toLinearMap = ∑ k, J k * (H k).map δ.toLinearMap)
    (hD : ∀ i n, n < u → ((H i).map D.toLinearMap).coeff n = 0)
    (hNZ : D (G.coeff a) ≠ 0)
    (fresh : ∀ i : ι, ∀ n : ℤ, 1 ≤ n →
      ∃ δ : Derivation K A A, (H i).map δ.toLinearMap = HahnSeries.single n 1 ∧
        (∀ k, k ≠ i → (H k).map δ.toLinearMap = 0))
    (hj : a - u + 1 ≤ j) : G.coeff j ≠ 0 := by
  have h : (∑ k, J k * (H k).map D.toLinearMap).coeff a ≠ 0 := by
    rw [← hchain D]
    exact hNZ
  obtain ⟨i, hi, hle⟩ := jacobian_order_of_nonzero_coeff J (fun k => (H k).map D.toLinearMap) hD h
  let n := j - (J i).order
  have hn : 1 ≤ n := by dsimp [n]; omega
  obtain ⟨δ, hδ, hrest⟩ := fresh i n hn
  have he := fresh_coefficient δ H J G i n j (hchain δ) hδ hrest
  have hz : j - n = (J i).order := by dsimp [n]; omega
  rw [hz] at he
  intro hnz
  rw [hnz, map_zero] at he
  exact hi ((HahnSeries.coeff_order_eq_zero).mp he.symm)

attribute [local instance high] Algebra.toModule Ring.toIntAlgebra

/-- A derivation on Laurent coefficients fixes the series parameter and acts coefficientwise. -/
def coefficientDerivation {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    (δ : Derivation K A A) : Derivation K (LaurentSeries A) (LaurentSeries A) where
  toLinearMap :=
    { toFun := fun F => F.map δ.toLinearMap
      map_add' := by
        intro F G
        exact HahnSeries.ext (by
          funext n
          change δ (F.coeff n + G.coeff n) = δ (F.coeff n) + δ (G.coeff n)
          exact map_add δ _ _)
      map_smul' := by
        intro c F
        exact HahnSeries.ext (by
          funext n
          rw [HahnSeries.map_coeff, RingHom.id_apply, Algebra.smul_def,
            HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
            HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.map_coeff]
          change δ ((algebraMap K A c) * F.coeff n) =
            algebraMap K A c * δ (F.coeff n)
          have h := δ.toLinearMap.map_smul c (F.coeff n)
          change δ (c • F.coeff n) = c • δ (F.coeff n) at h
          simpa only [Algebra.smul_def] using h) }
  map_one_eq_zero' := by
    apply HahnSeries.ext
    funext n
    change δ ((1 : LaurentSeries A).coeff n) = _
    simp only [HahnSeries.coeff_one, HahnSeries.coeff_zero]
    split <;> simp
  leibniz' F G := by
    apply HahnSeries.ext
    funext n
    change δ ((F * G).coeff n) =
      (F * G.map δ.toLinearMap + G * F.map δ.toLinearMap).coeff n
    let f : ZeroHom A A := ⟨δ, map_zero δ⟩
    have hfF : (F.map δ.toLinearMap).support ⊆ F.support :=
      HahnSeries.support_map_subset F f
    have hfG : (G.map δ.toLinearMap).support ⊆ G.support :=
      HahnSeries.support_map_subset G f
    have hFG : (F * G.map δ.toLinearMap).coeff n =
        ∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support n,
          F.coeff ij.1 * (G.map δ.toLinearMap).coeff ij.2 :=
      HahnSeries.coeff_mul_right' G.isPWO_support hfG
    have hGF : (F.map δ.toLinearMap * G).coeff n =
        ∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support n,
          (F.map δ.toLinearMap).coeff ij.1 * G.coeff ij.2 :=
      HahnSeries.coeff_mul_left' F.isPWO_support hfF
    rw [HahnSeries.coeff_add, mul_comm G, hFG, hGF,
      HahnSeries.coeff_mul, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij _ => ?_
    simp only [HahnSeries.map_coeff, Derivation.leibniz, smul_eq_mul, mul_comm]
    rfl

@[simp]
theorem coefficientDerivation_coeff {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    (δ : Derivation K A A) (F : LaurentSeries A) (n : ℤ) :
    (coefficientDerivation δ F).coeff n = δ (F.coeff n) := rfl

private theorem coefficientDerivation_single_one {K A : Type*}
    [CommRing K] [Field A] [Algebra K A] (δ : Derivation K A A) (n : ℤ) :
    coefficientDerivation δ (HahnSeries.single n 1) = 0 := by
  apply HahnSeries.ext
  funext k
  simp only [coefficientDerivation_coeff, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split <;> simp

section Rational

variable {K B ι : Type*} [CommRing K] [CommRing B] [Algebra K B] [Fintype ι]

/-- Polynomial chain rule with the evaluation map held explicit. -/
theorem polynomial_chain (δ : Derivation K B B) (H : ι → B) (P : MvPolynomial ι K) :
    δ (aeval H P) = ∑ i, aeval H (pderiv i P) * δ (H i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [map_add, add_mul, sum_add_distrib, hP, hQ]
  | mul_X P i ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, map_add,
      add_mul, sum_add_distrib, mul_assoc, ← mul_sum, pderiv_X]
    simp [Pi.single_apply, mul_comm]

/-- The actual quotient-rule Jacobian, after evaluating the numerator and denominator. -/
def quotientJacobian [Inv B] (H : ι → B) (P Q : MvPolynomial ι K) (i : ι) : B :=
  (aeval H Q)⁻¹ ^ 2 *
    (aeval H Q * aeval H (pderiv i P) - aeval H P * aeval H (pderiv i Q))

/-- Rational chain rule. The evaluated denominator is nonzero; the Jacobian is the
derivative of the rational presentation, not a supplied chain-rule identity. -/
theorem rational_chain {K B ι : Type*} [CommRing K] [Field B] [Algebra K B] [Fintype ι]
    (δ : Derivation K B B) (H : ι → B) (P Q : MvPolynomial ι K)
    (_hQ : aeval H Q ≠ 0) :
    δ (aeval H P / aeval H Q) = ∑ i, quotientJacobian H P Q i * δ (H i) := by
  classical
  rw [Derivation.leibniz_div, polynomial_chain, polynomial_chain]
  simp only [quotientJacobian, smul_eq_mul, mul_sub, sub_mul, sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]

end Rational

/-- Evaluates the extra variable `none` at the Laurent parameter and the other variables
at the corresponding residue series. -/
def residueEvaluation {A ι : Type*} [CommRing A] (H : ι → LaurentSeries A) :
    Option ι → LaurentSeries A
  | none => HahnSeries.single 1 1
  | some i => H i

/-- The rational-presentation form of the Laurent tail argument. One extra polynomial
variable represents `t`, so rational coefficients in `t` are allowed after clearing.
The chain rule for the primed variables and the parameter is derived from the quotient. -/
theorem rational_fresh_tail {K A ι : Type*} [CommRing K] [Field A] [Algebra K A]
    [Fintype ι] (D : Derivation K A A) (H : ι → LaurentSeries A)
    (P Q : MvPolynomial (Option ι) K) {a u j : ℤ}
    (hQ : aeval (residueEvaluation H) Q ≠ 0)
    (hD : ∀ i n, n < u → ((H i).map D.toLinearMap).coeff n = 0)
    (hNZ : D ((aeval (residueEvaluation H) P /
      aeval (residueEvaluation H) Q).coeff a) ≠ 0)
    (fresh : ∀ i : ι, ∀ n : ℤ, 1 ≤ n →
      ∃ δ : Derivation K A A, (H i).map δ.toLinearMap = HahnSeries.single n 1 ∧
        (∀ k, k ≠ i → (H k).map δ.toLinearMap = 0))
    (hj : a - u + 1 ≤ j) :
    (aeval (residueEvaluation H) P / aeval (residueEvaluation H) Q).coeff j ≠ 0 := by
  classical
  let H' := residueEvaluation H
  let J (i : ι) := quotientJacobian H' P Q (some i)
  let G := aeval H' P / aeval H' Q
  apply fresh_tail_of_chain_rule D H J G _ hD hNZ fresh hj
  intro δ
  have hr := rational_chain (coefficientDerivation δ) H' P Q hQ
  rw [Fintype.sum_option] at hr
  change _ = quotientJacobian H' P Q none *
    coefficientDerivation δ (HahnSeries.single (1 : ℤ) 1) + _ at hr
  rw [coefficientDerivation_single_one, mul_zero, zero_add] at hr
  exact hr

/-- Coefficientwise derivation on the power-series ring, on which the Bell identity is applied. -/
def powerCoefficientDerivation {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (δ : Derivation K A A) : Derivation K (PowerSeries A) (PowerSeries A) where
  toLinearMap :=
    { toFun := fun F => PowerSeries.mk fun n => δ (F.coeff n)
      map_add' := by
        intro F G
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_mk, map_add]
      map_smul' := by
        intro c F
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, RingHom.id_apply]
        exact δ.toLinearMap.map_smul c _ }
  map_one_eq_zero' := by
    apply PowerSeries.ext
    intro n
    change (PowerSeries.mk fun n => δ ((1 : PowerSeries A).coeff n)).coeff n = _
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split <;> simp
  leibniz' F G := by
    apply PowerSeries.ext
    intro n
    change (PowerSeries.mk fun n => δ ((F * G).coeff n)).coeff n =
      (F * (PowerSeries.mk fun n => δ (G.coeff n)) +
        G * (PowerSeries.mk fun n => δ (F.coeff n))).coeff n
    rw [mul_comm G, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij _ => ?_
    simp only [PowerSeries.coeff_mk, Derivation.leibniz, smul_eq_mul, mul_comm]

@[simp]
private theorem powerCoefficientDerivation_coeff {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (δ : Derivation K A A)
    (F : PowerSeries A) (n : ℕ) :
    (powerCoefficientDerivation δ F).coeff n = δ (F.coeff n) := by
  change (PowerSeries.mk fun n => δ (F.coeff n)).coeff n = _
  exact PowerSeries.coeff_mk _ _

private theorem power_iterate_coeff {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (δ : Derivation K A A)
    (F : PowerSeries A) (r n : ℕ) :
    (((⇑(powerCoefficientDerivation δ))^[r]) F).coeff n = (⇑δ)^[r] (F.coeff n) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', powerCoefficientDerivation_coeff,
      ih, Function.iterate_succ_apply']

private theorem pow_coeff_zero {A : Type*} [CommRing A] {ℓ a : ℕ}
    [Fact ℓ.Prime] [CharP A ℓ] (S : PowerSeries A) {r : ℕ} (hr : 0 < r) (ha : ¬ ℓ ∣ a) :
    (S ^ (ℓ ^ r)).coeff a = 0 := by
  have hp : ℓ.Prime := Fact.out
  let : ExpChar A ℓ := ExpChar.prime hp
  rw [← PowerSeries.map_iterateFrobenius_expand ℓ hp.ne_zero S r, PowerSeries.coeff_map,
    PowerSeries.coeff_expand_of_not_dvd]
  · exact map_zero _
  · exact fun h => ha ((dvd_pow_self ℓ hr.ne').trans h)

/-- Extract the non-Frobenius coefficient in the Bell identity. This derives the
nonvanishing coefficient of the first derivative used by the Jacobian argument. -/
theorem bell_witness {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {ℓ e a : ℕ} [Fact ℓ.Prime] [CharP A ℓ]
    (δ : Derivation K A A) (F : (PowerSeries A)ˣ) (he : 0 < e) (ha : ¬ ℓ ∣ a)
    (hF : (((⇑(powerCoefficientDerivation δ))^[ℓ ^ e]) ↑F * ↑F⁻¹).coeff a ≠ 0) :
    δ ((powerCoefficientDerivation δ ↑F * ↑F⁻¹).coeff a) ≠ 0 := by
  let G := powerCoefficientDerivation δ ↑F * ↑F⁻¹
  let : CharP (PowerSeries A) ℓ :=
    charP_of_injective_ringHom (f := (PowerSeries.C : A →+* PowerSeries A))
      PowerSeries.C_injective ℓ
  let Δ := (powerCoefficientDerivation δ).restrictScalars ℤ
  have h := congrArg (PowerSeries.coeff a) (iterate_pow_char_div Δ ℓ F e)
  change ((⇑(powerCoefficientDerivation δ))^[ℓ ^ e] ↑F * ↑F⁻¹).coeff a =
    PowerSeries.coeff a (∑ i ∈ range (e + 1),
      ((⇑(powerCoefficientDerivation δ))^[ℓ ^ i - 1] G) ^ (ℓ ^ (e - i))) at h
  rw [map_sum, sum_range_succ, Nat.sub_self, pow_zero, pow_one] at h
  have hzero : ∑ i ∈ range e,
      (((⇑(powerCoefficientDerivation δ))^[ℓ ^ i - 1]) G ^ (ℓ ^ (e - i))).coeff a = 0 := by
    apply sum_eq_zero
    intro i hi
    exact pow_coeff_zero _ (Nat.sub_pos_of_lt (mem_range.mp hi)) ha
  change _ = (∑ i ∈ range e,
      (((⇑(powerCoefficientDerivation δ))^[ℓ ^ i - 1]) G ^ (ℓ ^ (e - i))).coeff a) +
      (((⇑(powerCoefficientDerivation δ))^[ℓ ^ e - 1]) G).coeff a at h
  rw [hzero, zero_add, power_iterate_coeff] at h
  have hp : ℓ.Prime := Fact.out
  have hL := Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  rw [pow_one] at hL
  have he' : ℓ ^ e - 1 = (ℓ ^ e - 2) + 1 := by have := hp.two_le; omega
  intro hz
  change δ (G.coeff a) = 0 at hz
  rw [he', Function.iterate_succ_apply, hz, Function.iterate_fixed (map_zero δ)] at h
  exact hF h

/-- Descend from the rational presentation to all coefficients above the stated cutoff.
The nonzero Bell coefficient of the actual logarithmic derivative is derived rather than
included as a fresh-variable hypothesis. -/
theorem rational_bell_tail {K A ι : Type*} [CommRing K] [Field A] [Algebra K A] [Fintype ι]
    {ℓ e a j : ℕ} [Fact ℓ.Prime] [CharP A ℓ] {u : ℤ}
    (δ : Derivation K A A) (F : (PowerSeries A)ˣ) (H : ι → LaurentSeries A)
    (P Q : MvPolynomial (Option ι) K) (he : 0 < e) (ha : ¬ ℓ ∣ a)
    (hF : (((⇑(powerCoefficientDerivation δ))^[ℓ ^ e]) ↑F * ↑F⁻¹).coeff a ≠ 0)
    (hQ : aeval (residueEvaluation H) Q ≠ 0)
    (hG : HahnSeries.ofPowerSeries ℤ A (powerCoefficientDerivation δ ↑F * ↑F⁻¹) =
      aeval (residueEvaluation H) P / aeval (residueEvaluation H) Q)
    (hD : ∀ i n, n < u → ((H i).map δ.toLinearMap).coeff n = 0)
    (fresh : ∀ i : ι, ∀ n : ℤ, 1 ≤ n →
      ∃ D' : Derivation K A A, (H i).map D'.toLinearMap = HahnSeries.single n 1 ∧
        (∀ k, k ≠ i → (H k).map D'.toLinearMap = 0))
    (hj : (a : ℤ) - u + 1 ≤ j) :
    (powerCoefficientDerivation δ ↑F * ↑F⁻¹).coeff j ≠ 0 := by
  have h := rational_fresh_tail δ H P Q hQ hD (a := (a : ℤ)) (j := (j : ℤ))
    (by rw [← hG, HahnSeries.ofPowerSeries_apply_coeff]; exact bell_witness δ F he ha hF)
    fresh hj
  rwa [← hG, HahnSeries.ofPowerSeries_apply_coeff] at h

/-- Laurent embedding of the residue series, written as an array of its actual coefficients. -/
def residueSeries {A : Type*} [CommRing A] {p : ℕ}
    (x : ℕ → Fin p → A) (i : Fin p) : LaurentSeries A :=
  HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => x n i)

private theorem residue_coeff_neg {A : Type*} [CommRing A] {p : ℕ}
    (x : ℕ → Fin p → A) (i : Fin p) {n : ℤ} (hn : n < 0) :
    (residueSeries x i).coeff n = 0 := by
  rw [residueSeries, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨m, _, hm⟩
  change (m : ℤ) = n at hm
  omega

@[simp]
theorem residue_coeff_nat {A : Type*} [CommRing A] {p : ℕ}
    (x : ℕ → Fin p → A) (i : Fin p) (n : ℕ) :
    (residueSeries x i).coeff (n : ℤ) = x n i := by
  rw [residueSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- All degrees strictly below `⌊s/p⌋` in the shifted residue series are killed. The
hypothesis is exactly Hall vanishing at negative complete indices. -/
theorem hall_residue_lower_bound {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {p s : ℕ} (δ : Derivation K A A) (x : ℕ → Fin p → A)
    (hHall : ∀ (m : ℕ) (i : Fin p), m * p + (i : ℕ) < s → δ (x m i) = 0) :
    ∀ (i : Fin p) (n : ℤ), n < ((s / p : ℕ) : ℤ) →
      ((residueSeries x i).map δ.toLinearMap).coeff n = 0 := by
  intro i n hn
  change δ ((residueSeries x i).coeff n) = 0
  rcases lt_or_ge n 0 with hneg | hpos
  · rw [residue_coeff_neg x i hneg, map_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    rw [residue_coeff_nat]
    apply hHall
    have hm : m + 1 ≤ s / p := by omega
    have hmul := Nat.mul_le_mul_right p hm
    have hdiv := Nat.mul_div_le s p
    have h := i.isLt
    rw [Nat.add_mul, one_mul] at hmul
    rw [Nat.mul_comm p] at hdiv
    omega

/-- The actual partial in one positive-degree complete variable gives the fresh direction
in its sole residue channel. The base algebra must consist of coefficients fixed by all
these partials, not the entire field of low generators for the Hall derivative. -/
theorem residue_fresh {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {p : ℕ}
    (x : ℕ → Fin p → A) (partials : ℕ → Fin p → Derivation K A A)
    (hPartial : ∀ n i m k, 0 < n → partials n i (x m k) = if m = n ∧ k = i then 1 else 0) :
    ∀ i : Fin p, ∀ n : ℤ, 1 ≤ n →
      ∃ D' : Derivation K A A,
        (residueSeries x i).map D'.toLinearMap = HahnSeries.single n 1 ∧
        (∀ k, k ≠ i → (residueSeries x k).map D'.toLinearMap = 0) := by
  classical
  intro i n hn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  have hm : 0 < m := by omega
  refine ⟨partials m i, ?_, ?_⟩
  · apply HahnSeries.ext
    funext j
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single]
    rcases lt_or_ge j 0 with hj | hj
    · rw [residue_coeff_neg x i hj, LinearMap.map_zero, ite_eq_right (by omega)]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [residue_coeff_nat]
      change partials m i (x k i) = _
      rw [hPartial m i k i hm]
      simp
  · intro k hk
    apply HahnSeries.ext
    funext j
    rw [HahnSeries.map_coeff, HahnSeries.coeff_zero]
    rcases lt_or_ge j 0 with hj | hj
    · rw [residue_coeff_neg x k hj, LinearMap.map_zero]
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [residue_coeff_nat]
      change partials m i (x l k) = 0
      simp [hPartial m i l k hm, hk]

/-- The reduced series producer for the common Hall tail. The hypotheses are the rational
presentation of the logarithmic derivative, the aligned Hall identity in the prime field,
and the actual actions on residue coefficients. No leakage or nonzero Jacobian is assumed. -/
theorem reduced_series_hall_tail {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {ℓ e p s a j : ℕ} [Fact ℓ.Prime] [CharP A ℓ]
    (δ : Derivation K A A) (F : (PowerSeries A)ˣ)
    (x : ℕ → Fin p → A) (partials : ℕ → Fin p → Derivation K A A)
    (P Q : MvPolynomial (Option (Fin p)) K) {ε : A}
    (he : 0 < e) (ha : ¬ ℓ ∣ a) (hε : ε ≠ 0)
    (hAligned : ((⇑(powerCoefficientDerivation δ))^[ℓ ^ e]) ↑F =
      (PowerSeries.C ε * PowerSeries.X ^ a) * (↑F : PowerSeries A))
    (hQ : aeval (residueEvaluation (residueSeries x)) Q ≠ 0)
    (hG : HahnSeries.ofPowerSeries ℤ A (powerCoefficientDerivation δ ↑F * ↑F⁻¹) =
      aeval (residueEvaluation (residueSeries x)) P /
        aeval (residueEvaluation (residueSeries x)) Q)
    (hHall : ∀ (m : ℕ) (i : Fin p), m * p + (i : ℕ) < s → δ (x m i) = 0)
    (hPartial : ∀ n i m k, 0 < n → partials n i (x m k) = if m = n ∧ k = i then 1 else 0)
    (hj : a - s / p + 1 ≤ j) :
    (powerCoefficientDerivation δ ↑F * ↑F⁻¹).coeff j ≠ 0 := by
  have hnz : (((⇑(powerCoefficientDerivation δ))^[ℓ ^ e]) ↑F * ↑F⁻¹).coeff a ≠ 0 := by
    rw [hAligned, mul_assoc, Units.mul_inv, mul_one, PowerSeries.coeff_C_mul_X_pow]
    simpa using hε
  have hj' : (a : ℤ) - ((s / p : ℕ) : ℤ) + 1 ≤ (j : ℤ) := by omega
  exact rational_bell_tail δ F (residueSeries x) P Q he ha hnz hQ hG
    (hall_residue_lower_bound δ x hHall) (residue_fresh x partials hPartial) hj'

private theorem coefficientDerivation_embed {K A : Type*} [CommRing K] [Field A]
    [Algebra K A] (δ : Derivation K A A) (F : PowerSeries A) :
    coefficientDerivation δ (HahnSeries.ofPowerSeries ℤ A F) =
      HahnSeries.ofPowerSeries ℤ A (powerCoefficientDerivation δ F) := by
  apply HahnSeries.ext
  funext n
  simp only [coefficientDerivation_coeff]
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split <;> simp

/-- The logarithmic derivative is rational if the transfer presentation of `F` is rational
and each Hall shift of a residue series has a polynomial presentation in the same variables.
The latter condition allows the boundary constants and the powers of `t` from the Hall shift. -/
theorem logarithmic_rational_presentation {K A ι : Type*}
    [CommRing K] [Field A] [Algebra K A] [Fintype ι]
    (δ : Derivation K A A) (F : (PowerSeries A)ˣ) (H : ι → LaurentSeries A)
    (P Q : MvPolynomial (Option ι) K) (M : Option ι → MvPolynomial (Option ι) K)
    (hP : aeval (residueEvaluation H) P ≠ 0)
    (hQ : aeval (residueEvaluation H) Q ≠ 0)
    (hF : HahnSeries.ofPowerSeries ℤ A (↑F : PowerSeries A) =
      aeval (residueEvaluation H) P / aeval (residueEvaluation H) Q)
    (hM : ∀ i, coefficientDerivation δ (residueEvaluation H i) =
      aeval (residueEvaluation H) (M i)) :
    ∃ P' Q' : MvPolynomial (Option ι) K,
      aeval (residueEvaluation H) Q' ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A (powerCoefficientDerivation δ ↑F * ↑F⁻¹) =
        aeval (residueEvaluation H) P' / aeval (residueEvaluation H) Q' := by
  classical
  let f := residueEvaluation H
  let E : MvPolynomial (Option ι) K →ₐ[K] LaurentSeries A := aeval f
  let D := coefficientDerivation δ
  let lift := HahnSeries.ofPowerSeries ℤ A
  let dP := ∑ i, pderiv i P * M i
  let dQ := ∑ i, pderiv i Q * M i
  have chain (U : MvPolynomial (Option ι) K) :
      D (E U) = E (∑ i, pderiv i U * M i) := by
    change coefficientDerivation δ (aeval f U) = _
    rw [polynomial_chain, map_sum]
    exact sum_congr rfl fun i _ => by rw [hM i, map_mul]
  have hinv : lift (↑F⁻¹ : PowerSeries A) = (lift (↑F : PowerSeries A))⁻¹ := by
    have hm : lift (↑F⁻¹ : PowerSeries A) * lift (↑F : PowerSeries A) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hn : lift (↑F : PowerSeries A) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      exact zero_ne_one hm
    exact (eq_div_iff hn).2 hm |>.trans (one_div _)
  have hD : lift (powerCoefficientDerivation δ ↑F) = D (lift (↑F : PowerSeries A)) :=
    (coefficientDerivation_embed δ ↑F).symm
  change E P ≠ 0 at hP
  change E Q ≠ 0 at hQ
  change lift (↑F : PowerSeries A) = E P / E Q at hF
  refine ⟨Q * dP - P * dQ, P * Q, by rw [map_mul]; exact mul_ne_zero hP hQ, ?_⟩
  rw [map_mul, hD, hinv, hF, Derivation.leibniz_div, chain P, chain Q, map_sub,
    map_mul, map_mul, map_mul]
  simp only [smul_eq_mul]
  change (E Q)⁻¹ ^ 2 * (E Q * E dP - E P * E dQ) * (E P / E Q)⁻¹ =
    (E Q * E dP - E P * E dQ) / (E P * E Q)
  field_simp [hP, hQ]

private theorem shifted_residue_index {p s : ℕ} (hp : 0 < p) (i : Fin p) :
    ∃ r : ℕ, ∃ k : Fin p, r * p + (i : ℕ) = s + (k : ℕ) := by
  have hv := Nat.mod_lt s hp
  have hi := i.isLt
  have hs : s / p * p + s % p = s := by
    simpa only [mul_comm, add_comm] using Nat.mod_add_div s p
  by_cases h : s % p ≤ (i : ℕ)
  · refine ⟨s / p, ⟨(i : ℕ) - s % p, by omega⟩, ?_⟩
    change s / p * p + (i : ℕ) = s + ((i : ℕ) - s % p)
    omega
  · refine ⟨s / p + 1, ⟨p + (i : ℕ) - s % p, by omega⟩, ?_⟩
    simp only [Nat.add_mul, one_mul]
    omega

/-- The complete-index Hall shift writes each differentiated residue series as a monomial
in `t` times a single residue series. This gives the polynomial input for the log derivative. -/
theorem hall_residue_polynomial {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {p s : ℕ} (hp : 0 < p) (δ : Derivation K A A) (x : ℕ → Fin p → A)
    (hIndex : ∀ (m : ℕ) (i : Fin p), δ (x m i) =
      if m * p + (i : ℕ) < s then 0
      else x ((m * p + (i : ℕ) - s) / p)
        ⟨(m * p + (i : ℕ) - s) % p, Nat.mod_lt _ hp⟩) :
    ∃ M : Option (Fin p) → MvPolynomial (Option (Fin p)) K,
      ∀ i, coefficientDerivation δ (residueEvaluation (residueSeries x) i) =
        aeval (residueEvaluation (residueSeries x)) (M i) := by
  classical
  choose r k hk using (fun i => shifted_residue_index (s := s) hp i)
  refine ⟨(fun | none => 0 | some i => X none ^ r i * X (some (k i))), ?_⟩
  intro z
  cases z with
  | none =>
    change coefficientDerivation δ (HahnSeries.single 1 1) = _
    rw [coefficientDerivation_single_one, map_zero]
  | some i =>
    simp only [map_mul, map_pow, aeval_X, residueEvaluation]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : A)) ^ r i = HahnSeries.single (r i : ℤ) 1 := by
      rw [← HahnSeries.ofPowerSeries_X, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
    rw [hpow]
    apply HahnSeries.ext
    funext n
    rw [coefficientDerivation_coeff, HahnSeries.coeff_single_mul, one_mul]
    rcases lt_or_ge n 0 with hneg | hnonneg
    · rw [residue_coeff_neg x i hneg, residue_coeff_neg x (k i) (by omega), map_zero]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [residue_coeff_nat]
    by_cases hm : m < r i
    · have hmul := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hm)
      change (m + 1) * p ≤ r i * p at hmul
      rw [Nat.add_mul, one_mul] at hmul
      have hki := (k i).isLt
      rw [hIndex, ite_eq_left (show m * p + (i : ℕ) < s by have := hk i; omega)]
      rw [residue_coeff_neg x (k i) (by omega)]
    · have hle : r i ≤ m := Nat.le_of_not_gt hm
      have he : m * p + (i : ℕ) = s + ((m - r i) * p + (k i : ℕ)) := by
        calc
          _ = (r i + (m - r i)) * p + (i : ℕ) := by rw [Nat.add_sub_of_le hle]
          _ = (r i * p + (i : ℕ)) + (m - r i) * p := by ring
          _ = _ := by rw [hk i]; ring
      have he' : m * p + (i : ℕ) - s = (m - r i) * p + (k i : ℕ) := by
        rw [he, Nat.add_sub_cancel_left]
      have hd : (m * p + (i : ℕ) - s) / p = m - r i := by
        rw [he', Nat.mul_comm (m - r i), Nat.mul_add_div hp,
          Nat.div_eq_of_lt (k i).isLt, add_zero]
      have hmod :
          (⟨(m * p + (i : ℕ) - s) % p, Nat.mod_lt _ hp⟩ : Fin p) = k i := by
        apply Fin.ext
        change (m * p + (i : ℕ) - s) % p = (k i : ℕ)
        rw [he', Nat.mul_add_mod_of_lt (k i).isLt]
      rw [hIndex, ite_eq_right (show ¬ m * p + (i : ℕ) < s by omega), hd, hmod]
      rw [show (m : ℤ) - (r i : ℤ) = ((m - r i : ℕ) : ℤ) by omega,
        residue_coeff_nat]

/-- Common Hall-tail producer from the rational presentation of `F` itself. The
Jacobian, the first nonzero coefficient, and the logarithmic rational presentation are
deduced. This is the prime-field half, prior to lifting the integral coefficient. -/
theorem hall_tail_from_rational_transfer {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    {ℓ e p s a j : ℕ} [Fact ℓ.Prime] [CharP A ℓ]
    (δ : Derivation K A A) (F : (PowerSeries A)ˣ)
    (x : ℕ → Fin p → A) (partials : ℕ → Fin p → Derivation K A A)
    (P Q : MvPolynomial (Option (Fin p)) K) {ε : A}
    (hp : 0 < p) (he : 0 < e) (ha : ¬ ℓ ∣ a) (hε : ε ≠ 0)
    (hAligned : ((⇑(powerCoefficientDerivation δ))^[ℓ ^ e]) ↑F =
      (PowerSeries.C ε * PowerSeries.X ^ a) * (↑F : PowerSeries A))
    (hQ : aeval (residueEvaluation (residueSeries x)) Q ≠ 0)
    (hF : HahnSeries.ofPowerSeries ℤ A (↑F : PowerSeries A) =
      aeval (residueEvaluation (residueSeries x)) P /
        aeval (residueEvaluation (residueSeries x)) Q)
    (hIndex : ∀ (m : ℕ) (i : Fin p), δ (x m i) =
      if m * p + (i : ℕ) < s then 0
      else x ((m * p + (i : ℕ) - s) / p)
        ⟨(m * p + (i : ℕ) - s) % p, Nat.mod_lt _ hp⟩)
    (hPartial : ∀ n i m k, 0 < n → partials n i (x m k) = if m = n ∧ k = i then 1 else 0)
    (hj : a - s / p + 1 ≤ j) :
    (powerCoefficientDerivation δ ↑F * ↑F⁻¹).coeff j ≠ 0 := by
  obtain ⟨M, hM⟩ := hall_residue_polynomial hp δ x hIndex
  have hP : aeval (residueEvaluation (residueSeries x)) P ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hF
    have hF₀ : (↑F : PowerSeries A) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A)
      rw [hF, map_zero]
    exact F.ne_zero hF₀
  obtain ⟨P', Q', hQ', hG⟩ :=
    logarithmic_rational_presentation δ F (residueSeries x) P Q M hP hQ hF hM
  exact reduced_series_hall_tail δ F x partials P' Q' he ha hε hAligned hQ' hG
    (fun m i h => by rw [hIndex, ite_eq_left h]) hPartial hj

end
end SkewPeriodComparison.HallTail
