-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderAlgebra.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderAlgebra.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingFirstOrdFull
import SkewRibbonRecognition.Comparison.OrdinaryBorderCompiler
import SkewRibbonRecognition.Comparison.SplRowRecord
import SkewRibbonRecognition.Comparison.SplSkew

/-!
# Algebra of the ordinary returned column

Formalizes `ph:P-borders` in `shields-2026-skew-ribbon-recognition.tex`.
Uses shifted power series to retain the integer-indexed native response, and cancels the two skew contractions.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

/-- Shifting an already nonnegative column response multiplies it by `u`. The returned
column is instead read directly at its shifted position. -/
theorem thetaSeries_period_shift {K : Type*} [CommRing K] {k : ℕ}
    (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ) (s d : ℤ)
    (B D : Fin k → ℤ) (hs : s < r) (hB : ∀ b, B b < r) (hd : 0 ≤ d) :
    thetaSeries h r s B D (r + d) = PowerSeries.X * thetaSeries h r s B D d := by
  have hresp (x : ℤ) (hx : x < r) :
      respSeries h r (x - ((r : ℤ) + d)) = PowerSeries.X * respSeries h r (x - d) := by
    rw [show x - ((r : ℤ) + d) = x - d - r by ring]
    exact respSeries_sub_period h r (x - d) (hneg _ (by omega))
  unfold thetaSeries
  rw [hresp s hs, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [hresp _ (hB b)]; ring

/-- The zeroth coefficient of the column residual, before any change of normalization. -/
theorem coeff_zero_thetaSeries {K : Type*} [CommRing K] {k : ℕ}
    (h : ℤ → K) (r : ℕ) (s d : ℤ) (B D : Fin k → ℤ) :
    PowerSeries.coeff 0 (thetaSeries h r s B D d) =
      h (s - d) - ∑ b, PowerSeries.coeff 0 (leftRecord h r s B D b) * h (B b - d) := by
  simp [thetaSeries, respSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]

section Skew

variable {I K : Type*} [Fintype I] [Field K] [CharZero K]

omit [CharZero K] in
private theorem skew_contraction (A : I → I → K) (hA : ∀ i j, A i j = -A j i)
    (x y : I → K) :
    (∑ i, x i * ∑ j, A i j * y j) = -(∑ i, y i * ∑ j, A i j * x j) := by
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i]
  ring

private theorem skew_self (A : I → I → K) (hA : ∀ i j, A i j = -A j i)
    (x : I → K) : (∑ i, x i * ∑ j, A i j * x j) = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  exact skew_quadratic_zero A hA x
/-- Apply the two affine responses to the complete outside and low-mate contractions.
The returned row terms are already evaluated and are kept separately at each order. -/
theorem ordinary_border_low_orders (A : I → I → K) (hA : ∀ i j, A i j = -A j i)
    (x l e d₀ d₁ f₀ f₁ : I → K) (R θ₀ θ₁ : K)
    (hf₀ : ∀ i, f₀ i = (∑ j, A i j * l j) - e i + R * d₀ i)
    (hf₁ : ∀ i, f₁ i = (∑ j, A i j * x j) + R * d₁ i)
    (hc₀ : θ₀ + (∑ i, l i * f₀ i) - R * (∑ i, l i * d₀ i) = 0)
    (hc₁ : θ₁ + (∑ i, (x i * f₀ i + l i * f₁ i)) -
      R * ((∑ i, x i * d₀ i) + ∑ i, l i * d₁ i) = 0) :
    θ₀ = (∑ i, l i * e i) ∧ θ₁ = (∑ i, x i * e i) := by
  have hsum (w d : I → K) : (∑ i, w i * (R * d i)) = R * ∑ i, w i * d i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hf₀, hf₁, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum] at hc₀ hc₁
  rw [skew_self A hA l] at hc₀
  rw [skew_contraction A hA x l] at hc₁
  exact ⟨by linear_combination hc₀, by linear_combination hc₁⟩

end Skew

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

/-- Weight every genuine monomial of a polynomial by its corresponding response. -/
noncomputable def borderWeight {K : Type*} [CommRing K] (w : ℕ → PowerSeries K) :
    K[X] →+ PowerSeries K where
  toFun P := P.sum fun i a => PowerSeries.C a * w i
  map_zero' := Polynomial.sum_zero_index _
  map_add' P Q := Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul])

@[simp] theorem borderWeight_monomial {K : Type*} [CommRing K] (w : ℕ → PowerSeries K)
    (i : ℕ) (c : K) :
    borderWeight w (Polynomial.monomial i c) = PowerSeries.C c * w i := by
  change (Polynomial.monomial i c).sum (fun j a => PowerSeries.C a * w j) = _
  exact Polynomial.sum_monomial_index c _ (by simp)

private theorem respSeries_poly_add {K : Type*} [CommRing K] (P Q : K[X]) (r : ℕ) (d : ℤ) :
    respSeries (alphabet ((P + Q : K[X]) : PowerSeries K)) r d =
      respSeries (alphabet (P : PowerSeries K)) r d + respSeries (alphabet (Q : PowerSeries K)) r d := by
  ext n
  simp only [respSeries, map_add, PowerSeries.coeff_mk]
  unfold alphabet
  split_ifs <;> simp

private theorem respSeries_poly_monomial {K : Type*} [CommRing K] (r : ℕ) (hr : 0 < r)
    (i : ℕ) (c : K) (a b : ℤ) (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b < r) :
    respSeries (alphabet ((Polynomial.monomial i c : K[X]) : PowerSeries K)) r (b - a) =
      if b = ((i : ℤ) + a) % (r : ℤ) then
        PowerSeries.C c * PowerSeries.X ^ (((i : ℤ) + a) / (r : ℤ)).toNat else 0 := by
  let d : ℤ := i + a
  let q : ℤ := d / (r : ℤ)
  let z : ℤ := d % (r : ℤ)
  have hr' : (0 : ℤ) < r := by omega
  have hq : 0 ≤ q := Int.ediv_nonneg (by dsimp [d]; omega) hr'.le
  have hqz : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  have hz₀ : 0 ≤ z := Int.emod_nonneg _ hr'.ne'
  have hz₁ : z < r := Int.emod_lt_of_pos _ hr'
  have he : z + q * r = d := by simpa [z, q, mul_comm] using Int.emod_add_ediv_mul d (r : ℤ)
  ext n
  change PowerSeries.coeff n (respSeries _ r (b - a)) =
    PowerSeries.coeff n (if b = z then PowerSeries.C c * PowerSeries.X ^ q.toNat else 0)
  have hk : (n : ℤ) * r + (b - a) = i ↔ b = z ∧ n = q.toNat := by
    constructor
    · intro hn
      have h := (Int.ediv_emod_unique (a := d) (b := (r : ℤ)) (q := (n : ℤ)) (r := b) hr').2
        ⟨by rw [mul_comm (r : ℤ) (n : ℤ)]; dsimp [d]; omega, hb₀, hb⟩
      refine ⟨h.2.symm, ?_⟩
      exact_mod_cast (show (n : ℤ) = (q.toNat : ℤ) by rw [hqz]; exact h.1.symm)
    · rintro ⟨rfl, rfl⟩
      rw [hqz]
      dsimp [d] at he
      omega
  simp only [respSeries, PowerSeries.coeff_mk]
  have hf : alphabet ((Polynomial.monomial i c : K[X]) : PowerSeries K) ((n : ℤ) * r + (b - a)) =
      if (n : ℤ) * r + (b - a) = i then c else 0 := by
    let m := (n : ℤ) * r + (b - a)
    change alphabet _ m = if m = i then c else 0
    unfold alphabet
    by_cases hmi : m = (i : ℤ)
    · rw [hmi, ite_eq_left rfl, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
        Polynomial.coeff_coe, Polynomial.coeff_monomial, ite_eq_left rfl]
    · rw [ite_eq_right hmi]
      by_cases hm : 0 ≤ m
      · rw [ite_eq_left hm, Polynomial.coeff_coe, Polynomial.coeff_monomial, ite_eq_right]
        intro h
        exact hmi ((Int.toNat_of_nonneg hm).symm.trans (congrArg (Nat.cast : ℕ → ℤ) h.symm))
      · rw [ite_eq_right hm]
  rw [hf]
  by_cases hbz : b = z
  · by_cases hn : n = q.toNat
    · rw [ite_eq_left (hk.mpr ⟨hbz, hn⟩), ite_eq_left hbz, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, ite_eq_left hn, mul_one]
    · rw [ite_eq_right (fun he => hn (hk.mp he).2), ite_eq_left hbz, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun he => hbz (hk.mp he).1), ite_eq_right hbz, map_zero]

/-- Gather the complete numerator into the extended row records at the shifted indices. -/
theorem borderWeight_lambda {K : Type*} [Field K] {k : ℕ} (P : K[X]) (h : ℤ → K)
    (r : ℕ) (hr : 0 < r) (s a : ℤ) (B D : Fin k → ℤ) (ha : 0 ≤ a)
    (hs₀ : 0 ≤ s) (hs : s < r) (hB₀ : ∀ b, 0 ≤ B b) (hB : ∀ b, B b < r)
    (hi : Function.Injective B) (hsB : ∀ b, B b ≠ s) :
    borderWeight (fun i => lambdaSeries h r s B D (i + a)) P =
      (∑ b, leftRecord h r s B D b * respSeries (alphabet (P : PowerSeries K)) r (B b - a)) -
        respSeries (alphabet (P : PowerSeries K)) r (s - a) := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add, hp, hq]
    simp only [respSeries_poly_add, mul_add, Finset.sum_add_distrib]
    ring
  | monomial i c =>
    rw [borderWeight_monomial]
    let d : ℤ := i + a
    let q : ℤ := d / (r : ℤ)
    let z : ℤ := d % (r : ℤ)
    have hd : 0 ≤ d := by dsimp [d]; omega
    have hR (b : ℤ) (hb₀ : 0 ≤ b) (hb : b < r) :
        respSeries (alphabet ((Polynomial.monomial i c : K[X]) : PowerSeries K)) r (b - a) =
          if b = z then PowerSeries.C c * PowerSeries.X ^ q.toNat else 0 :=
      respSeries_poly_monomial r hr i c a b ha hb₀ hb
    rw [hR s hs₀ hs, Finset.sum_congr rfl (fun b _ => by rw [hR _ (hB₀ b) (hB b)])]
    unfold lambdaSeries
    change PowerSeries.C c * (if d < 0 then 0 else
      PowerSeries.X ^ q.toNat * lambdaBase h r s B D z) = _
    rw [ite_eq_right (by omega : ¬ d < 0)]
    by_cases hz : z = s
    · rw [hz, lambdaBase_of_contact, ite_eq_left rfl]
      rw [Finset.sum_eq_zero (fun b _ => by rw [ite_eq_right (hsB b), mul_zero])]
      ring
    · rw [ite_eq_right (Ne.symm hz)]
      by_cases hzB : ∃ b, B b = z
      · obtain ⟨b, hb⟩ := hzB
        rw [lambdaBase_of_row h r s B D hz hb hi, Finset.sum_eq_single b, ite_eq_left hb, sub_zero]
        · ring
        · intro b' _ hb'
          rw [ite_eq_right (fun e => hb' (hi (e.trans hb.symm))), mul_zero]
        · simp
      · push Not at hzB
        rw [lambdaBase_of_absent h r s B D hz hzB,
          Finset.sum_eq_zero (fun b _ => by rw [ite_eq_right (hzB b), mul_zero])]
        ring

/-- The two weighted compiler sums cancel. The offset is on both full native records,
not on a truncated projection of either record. -/
theorem border_weighted_compiler {ι : Type*} {k : ℕ} (P G : (CoordField ι)[X])
    (hG : G.coeff 0 ≠ 0) (r : ℕ) (hr : 0 < r) (s a : ℤ) (B D : Fin k → ℤ) (ha : 0 ≤ a)
    (hs₀ : 0 ≤ s) (hs : s < r) (hB₀ : ∀ b, 0 ≤ B b) (hB : ∀ b, B b < r)
    (hi : Function.Injective B) (hsB : ∀ b, B b ≠ s) :
    let h := chartAlphabet P G
    borderWeight (fun i => thetaSeries h r s B D (i + a)) G +
      borderWeight (fun i => lambdaSeries h r s B D (i + a)) P = 0 := by
  intro h
  rw [borderWeight_lambda P h r hr s a B D ha hs₀ hs hB₀ hB hi hsB]
  have he := ordinary_border_compiler_at P G hG r s a B D
  change borderWeight (fun i => thetaSeries h r s B D (i + a)) G = _ at he
  rw [he]
  ring

/-- A nonnegative row index shifted one period. -/
theorem lambdaSeries_period_shift {K : Type*} [CommRing K] {k : ℕ} (h : ℤ → K) (r : ℕ)
    (hr : 0 < r) (s d : ℤ) (B D : Fin k → ℤ) (hd : 0 ≤ d) :
    lambdaSeries h r s B D (r + d) = PowerSeries.X * lambdaSeries h r s B D d := by
  have hq : 0 ≤ d / (r : ℤ) := Int.ediv_nonneg hd (by omega)
  have e : (r : ℤ) + d = d + 1 * (r : ℤ) := by ring
  unfold lambdaSeries
  rw [e, ite_eq_right (by omega), ite_eq_right (by omega),
    Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right,
    Int.toNat_add hq (by omega), Int.toNat_one, pow_succ]
  ring

end SkewRibbonRecognition.Comparison
