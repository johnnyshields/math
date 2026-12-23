-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/KillingStep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/KillingStep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/KillingStep.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Lie
import SkewRibbonRecognition.Comparison.RationalField
import SkewRibbonRecognition.Endpoints.FirstGradeStatement

/-!
# The Killing step of the finite block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:killing`, `ph:one`, `ph:two`).

The setting is a `ℚ`-algebra `K` without zero divisors carrying commuting derivations `∂_i` and
coordinates `x_j` with `∂_i x_j = [i = j]`, the outside coordinates of the returned chart.  The
response coefficients are `F n i`, the coefficient of `u^n` at the outside input `i`.

* `affine_of_killing`: the Killing equation `∂_j F_i = -∂_i F_j` forces `F = A x + b` with `A`
  skew and `A`, `b` annihilated by every `∂_k`.
* `finite_block_of_waves`: from the one-wave equation `ph:one` at `(a_0, d)` and the two-wave
  equations `ph:two` at distance `d`, with `C_{1,d} = C_{a_0,d} ≠ 0` and `C_{a,d} = 0` for
  `a > a_0`, the conclusions `ph:killing`: `F_M = 0`, outside constancy of `F_n` for `2 ≤ n < M`,
  and `F_1 = A x + b` with `A^T = -A`.
* `finite_block_of_firstGrade`: the same with the prefix sums `C_{a,D}` of the first nonzero grade
  of the complete coarse array, through an injective map of the coarse coordinate ring, using the
  conclusion of `ph:first-grade`.
* `partialField_comm`: the partial derivations of the rational coordinate field commute, so
  `partialField` and `coordElt` are an instance of the setting.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

section Commute

variable {σ : Type*}

/-- The partial derivatives of a polynomial ring over `ℚ` commute. -/
theorem pderiv_comm (i j : σ) (p : MvPolynomial σ ℚ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have h : ⁅pderiv (R := ℚ) (σ := σ) i, pderiv (R := ℚ) (σ := σ) j⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    classical
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have := congrArg (fun D => D p) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

/-- The commutator of two derivations satisfies the Leibniz rule. -/
theorem comm_leibniz {F : Type*} [CommRing F] [Algebra ℚ F] (D₁ D₂ : Derivation ℚ F F)
    (x y : F) :
    D₁ (D₂ (x * y)) - D₂ (D₁ (x * y))
      = x * (D₁ (D₂ y) - D₂ (D₁ y)) + y * (D₁ (D₂ x) - D₂ (D₁ x)) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-- Two derivations of a fraction field commuting on the ring commute. -/
theorem fracDer_comm_of_algebraMap {S : Type*} [CommRing S] [IsDomain S] [Algebra ℚ S]
    (D₁ D₂ : Derivation ℚ (FractionRing S) (FractionRing S))
    (h : ∀ a : S, D₁ (D₂ (algebraMap S (FractionRing S) a))
      = D₂ (D₁ (algebraMap S (FractionRing S) a))) (x : FractionRing S) :
    D₁ (D₂ x) = D₂ (D₁ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb' : algebraMap S (FractionRing S) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr
      (nonZeroDivisors.ne_zero hb)
  have e := comm_leibniz D₁ D₂ (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b)
    (algebraMap S (FractionRing S) b)
  rw [div_mul_cancel₀ _ hb', h a, h b, sub_self, sub_self, mul_zero, zero_add] at e
  have := (mul_eq_zero.mp e.symm).resolve_left hb'
  exact sub_eq_zero.mp this

/-- The partial derivations of the rational coordinate field commute. -/
theorem partialField_comm (i j : σ) (x : CoordField σ) :
    partialField i (partialField j x) = partialField j (partialField i x) :=
  fracDer_comm_of_algebraMap _ _ (fun a => by
    rw [partialField_algebraMap, partialField_algebraMap, partialField_algebraMap,
      partialField_algebraMap, pderiv_comm]) x

end Commute

variable {K : Type*} [CommRing K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Killing equation is affine.**  If `∂_j F_i = -∂_i F_j` for all outside coordinates, then
`F_i = ∑_j A_{ij} x_j + b_i` with `A_{ij} = ∂_j F_i` skew and `A`, `b` outside constants. -/
theorem affine_of_killing (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f)) (F : ι → K)
    (hkill : ∀ i j, der j (F i) = -der i (F j)) :
    (∀ i j, der j (F i) = -der i (F j)) ∧ (∀ i j k, der k (der j (F i)) = 0) ∧
      (∀ i k, der k (F i - ∑ j, der j (F i) * x j) = 0) ∧
      ∀ i, F i = ∑ j, der j (F i) * x j + (F i - ∑ j, der j (F i) * x j) := by
  have hsecond : ∀ i j k, der k (der j (F i)) = 0 := by
    intro i j k
    have e1 : der k (der j (F i)) = -der k (der i (F j)) := by rw [hkill i j, map_neg]
    have e2 : der k (der i (F j)) = -der i (der j (F k)) := by
      rw [hcomm k i, hkill j k, map_neg]
    have e3 : der i (der j (F k)) = -der j (der k (F i)) := by
      rw [hcomm i j, hkill k i, map_neg]
    have e4 : der j (der k (F i)) = der k (der j (F i)) := hcomm j k _
    have h2 : (2 : ℚ) • der k (der j (F i)) = 0 := by
      rw [two_smul]; linear_combination e1 - e2 + e3 - e4
    have : (2 : ℚ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left this
  refine ⟨hkill, hsecond, fun i k => ?_, fun i => by ring⟩
  rw [map_sub, map_sum]
  have : ∀ j, der k (der j (F i) * x j) = if k = j then der j (F i) else 0 := by
    intro j
    rw [Derivation.leibniz, hsecond, hx, smul_eq_mul, smul_eq_mul]
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

/-- **`ph:killing` from the wave equations.**  At distance `d` with `a_0 = M - d ≤ d`, `1 ≤ a_0`,
and prefix sums with `C_{1,d} = C_{a_0,d} ≠ 0` and `C_{a,d} = 0` for `a > a_0`, the one-wave
equation `ph:one` at `(a_0, d)` and the two-wave equations `ph:two` at distance `d` give
`F_M = 0`, `∂_x F_n = 0` for `2 ≤ n < M`, and the Killing equation for `F_1`, hence
`F_1 = A x + b` with `A` skew and outside constant. -/
theorem finite_block_of_waves [IsDomain K] (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    (M d : ℤ) (hd : M - d ≤ d) (ha₀ : 1 ≤ M - d) (C : ℤ → ℤ → K)
    (hC1 : C 1 d = C (M - d) d) (hC0 : C (M - d) d ≠ 0)
    (hCvan : ∀ a, M - d < a → C a d = 0) (F : ℤ → ι → K)
    (hone : ∀ i, C (M - d) d * F M i = 0)
    (htwo : ∀ a b n, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → n = d + a + b - M →
      ∀ i j, C a d * der j (F n i) + C b d * der i (F n j) = 0) :
    (∀ i, F M i = 0) ∧ (∀ n, 2 ≤ n → n < M → ∀ i j, der j (F n i) = 0) ∧
      (∀ i j, der j (F 1 i) = -der i (F 1 j)) ∧ (∀ i j k, der k (der j (F 1 i)) = 0) ∧
      (∀ i k, der k (F 1 i - ∑ j, der j (F 1 i) * x j) = 0) ∧
      ∀ i, F 1 i = ∑ j, der j (F 1 i) * x j + (F 1 i - ∑ j, der j (F 1 i) * x j) := by
  refine ⟨fun i => (mul_eq_zero.mp (hone i)).resolve_left hC0, ?_, ?_⟩
  · intro n hn2 hnM i j
    by_cases hnd : n ≤ d
    · -- `(a, b) = (a_0 + n - 1, 1)`: the first coefficient vanishes.
      have e := htwo (M - d + n - 1) 1 n (by omega) (by omega) le_rfl (by omega) (by omega) j i
      rw [hCvan _ (by omega), zero_mul, zero_add, hC1] at e
      exact (mul_eq_zero.mp e).resolve_left hC0
    · -- `(a, b) = (n, a_0)`.
      have e := htwo n (M - d) n (by omega) (by omega) ha₀ (by omega) (by omega) j i
      rw [hCvan _ (by omega), zero_mul, zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left hC0
  · have hkill : ∀ i j, der j (F 1 i) = -der i (F 1 j) := by
      intro i j
      have e := htwo (M - d) 1 1 ha₀ (by omega) le_rfl (by omega) (by omega) i j
      rw [hC1, ← mul_add] at e
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left hC0)
    exact affine_of_killing der x hx hcomm (F 1) hkill

open Endpoints SkewGluing in
/-- **`ph:finite-block`, from the first grade.**  With the prefix sums `C_{a,D}` of the first
nonzero grade `μ` of the complete coarse array, mapped into `K` by an injective ring map `φ`, the
conclusion of `ph:first-grade` supplies the distance `d` for which the one-wave and two-wave
equations at distance `d` give `ph:killing`. -/
theorem finite_block_of_firstGrade [IsDomain K] (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') (hfg : FirstGradeConclusion μ V V')
    (φ : CoordRing →+* K) (hφ : Function.Injective φ) (F : ℤ → ι → K)
    (hone : ∀ a D i, φ (prefixSum μ V V' (V.xi 0) a D) * F (D + a) i = 0)
    (htwo : ∀ a b D n, 1 ≤ a → a ≤ V.xi 0 → 1 ≤ b → b ≤ V.xi 0 → n = D + a + b - V.xi 0 →
      ∀ i j, φ (prefixSum μ V V' (V.xi 0) a D) * der j (F n i)
        + φ (prefixSum μ V V' (V.xi 0) b D) * der i (F n j) = 0) :
    (∀ i, F (V.xi 0) i = 0) ∧ (∀ m, 2 ≤ m → m < V.xi 0 → ∀ i j, der j (F m i) = 0) ∧
      (∀ i j, der j (F 1 i) = -der i (F 1 j)) ∧ (∀ i j k, der k (der j (F 1 i)) = 0) ∧
      (∀ i k, der k (F 1 i - ∑ j, der j (F 1 i) * x j) = 0) ∧
      ∀ i, F 1 i = ∑ j, der j (F 1 i) * x j + (F 1 i - ∑ j, der j (F 1 i) * x j) := by
  obtain ⟨d, hd1, hd2, ha1, _, _, _, _, hC1, hC0, hCvan⟩ := hfg
  have hC0' : φ (prefixSum μ V V' (V.xi 0) (V.xi 0 - d) d) ≠ 0 := by
    rw [← hC1]; exact (map_ne_zero_iff φ hφ).mpr hC0
  refine finite_block_of_waves der x hx hcomm (V.xi 0) d (by omega) ha1
    (fun a D => φ (prefixSum μ V V' (V.xi 0) a D)) (congrArg φ hC1) hC0'
    (fun a ha => by rw [hCvan a ha, map_zero]) F (fun i => ?_)
    (fun a b m h1 h2 h3 h4 h5 i j => htwo a b d m h1 h2 h3 h4 h5 i j)
  have e := hone (V.xi 0 - d) d i
  rwa [show d + (V.xi 0 - d) = V.xi 0 by ring] at e

omit [Fintype ι] in
/-- The rational coordinate field with its partial derivations and coordinates satisfies the
hypotheses of the Killing step. -/
theorem coordField_killing_setting :
    (∀ i j : ι, partialField i (coordElt (ι := ι) j) = if i = j then 1 else 0) ∧
      ∀ (i j : ι) (f : CoordField ι), partialField i (partialField j f)
        = partialField j (partialField i f) :=
  ⟨partialField_coordElt, partialField_comm⟩

end SkewRibbonRecognition.Comparison
