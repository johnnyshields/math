-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/WaveSeparation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/WaveSeparation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/WaveSeparation.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import SkewRibbonRecognition.Comparison.KillingStep

/-!
# Separating genuine coarse weights

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, the passage from the one- and two-wave
currents to `ph:one` and `ph:two`).

The coarse letters `x_ℓ` of weight `w ℓ` are algebraically independent over the fine field `L`.
A sum of terms, each a coarse polynomial with coefficients in `L` that is weighted homogeneous of
its own weight, vanishes only if every term does (`aeval_eq_zero_of_sum`).  In the finite block
the prefix sum `C_{a,D}` of the coarse array at distance `D` is weighted homogeneous of a weight
determined by `D`, and the responses lie in the fine field, so

* `one_wave_separate`: the one-wave current `∑_D C_{a,D} F_{D+a,i} = 0` gives
  `C_{a,D} F_{D+a,i} = 0` for each `D` (`ph:one`);
* `two_wave_separate`: the two-wave current
  `∑_D (C_{a,D} ∂_j F_{n_D,i} + C_{b,D} ∂_i F_{n_D,j}) = 0` gives each summand (`ph:two`).
* `finite_block_of_currents`: `ph:killing` from the unseparated one- and two-wave currents and
  the first-grade prefix conditions, with the responses in the fine field and the prefix sums
  coarse polynomials over it.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {σ L K M : Type*} [Field L] [CommRing K] [Algebra L K] [AddCommMonoid M]
  [DecidableEq M]

/-- **Separating genuine coarse weights.**  If the coarse letters `x` are algebraically
independent over `L`, and each `P_D`, `D ∈ T`, is weighted homogeneous of weight `e D` with `e`
injective on `T`, then `∑_D P_D(x) = 0` forces every `P_D(x) = 0`. -/
theorem aeval_eq_zero_of_sum {x : σ → K} (hind : AlgebraicIndependent L x) (w : σ → M)
    {ι : Type*} (T : Finset ι) (e : ι → M) (he : Set.InjOn e T) (P : ι → MvPolynomial σ L)
    (hP : ∀ D ∈ T, IsWeightedHomogeneous w (P D) (e D))
    (hsum : ∑ D ∈ T, aeval x (P D) = 0) : ∀ D ∈ T, aeval x (P D) = 0 := by
  have h0 : ∑ D ∈ T, P D = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [map_sum, hsum]
  intro D hD
  have h1 := congrArg (weightedHomogeneousComponent w (e D)) h0
  rw [map_sum, map_zero, Finset.sum_eq_single D] at h1
  · rw [(hP D hD).weightedHomogeneousComponent_same] at h1
    rw [h1, map_zero]
  · intro D' hD' hne
    exact (hP D' hD').weightedHomogeneousComponent_ne _ fun h => hne (he hD' hD h.symm)
  · intro h; exact absurd hD h

/-- **`ph:one` from the one-wave current.**  With prefix sums `C D` weighted homogeneous of
weight `e D`, `e` injective, and fine responses `F D`, the one-wave current
`∑_D C_D(x) F_D = 0` gives `C_D(x) F_D = 0` for each distance `D`. -/
theorem one_wave_separate {x : σ → K} (hind : AlgebraicIndependent L x) (w : σ → M)
    {ι : Type*} (T : Finset ι) (e : ι → M) (he : Set.InjOn e T) (C : ι → MvPolynomial σ L)
    (hC : ∀ D ∈ T, IsWeightedHomogeneous w (C D) (e D)) (F : ι → L)
    (hsum : ∑ D ∈ T, aeval x (C D) * algebraMap L K (F D) = 0) :
    ∀ D ∈ T, aeval x (C D) * algebraMap L K (F D) = 0 := by
  have key := aeval_eq_zero_of_sum hind w T e he (fun D => MvPolynomial.C (F D) * C D)
    (fun D hD => (hC D hD).C_mul _) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [map_mul, aeval_C, mul_comm])
  intro D hD
  have := key D hD
  rwa [map_mul, aeval_C, mul_comm] at this

/-- **`ph:two` from the two-wave current.**  With both prefix sums at distance `D` weighted
homogeneous of weight `e D`, the two-wave current gives each distance separately. -/
theorem two_wave_separate {x : σ → K} (hind : AlgebraicIndependent L x) (w : σ → M)
    {ι : Type*} (T : Finset ι) (e : ι → M) (he : Set.InjOn e T)
    (Ca Cb : ι → MvPolynomial σ L)
    (hCa : ∀ D ∈ T, IsWeightedHomogeneous w (Ca D) (e D))
    (hCb : ∀ D ∈ T, IsWeightedHomogeneous w (Cb D) (e D)) (f g : ι → L)
    (hsum : ∑ D ∈ T, (aeval x (Ca D) * algebraMap L K (f D)
      + aeval x (Cb D) * algebraMap L K (g D)) = 0) :
    ∀ D ∈ T, aeval x (Ca D) * algebraMap L K (f D) + aeval x (Cb D) * algebraMap L K (g D) = 0 := by
  have key := aeval_eq_zero_of_sum hind w T e he
    (fun D => MvPolynomial.C (f D) * Ca D + MvPolynomial.C (g D) * Cb D)
    (fun D hD => ((hCa D hD).C_mul _).add ((hCb D hD).C_mul _)) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [map_add, map_mul, map_mul, aeval_C, aeval_C, mul_comm, mul_comm (algebraMap L K (g D))])
  intro D hD
  have := key D hD
  rwa [map_add, map_mul, map_mul, aeval_C, aeval_C, mul_comm,
    mul_comm (algebraMap L K (g D))] at this

/-- **`ph:killing` from the one- and two-wave currents.**  The responses `F n i` lie in the fine
field `L` carrying commuting derivations `∂_i` with coordinates `x_j`; the prefix sums
`C a D` are coarse polynomials over `L`, weighted homogeneous of weight `e D` with `e` injective,
evaluated at coarse letters algebraically independent over `L` in a domain `K`.  At the distance
`d` of `ph:first-grade` (`C_{1,d} = C_{a_0,d}` nonzero, `C_{a,d} = 0` for `a > a_0 = M - d`), the
unseparated one-wave current at `a_0` and the two-wave currents give `F_M = 0`, outside
constancy of `F_n` for `2 ≤ n < M`, and `F_1 = A x + b` with `A` skew and outside constant. -/
theorem finite_block_of_currents [IsDomain K] [Algebra ℚ L] {ιo : Type*} [Fintype ιo]
    [DecidableEq ιo] (der : ιo → Derivation ℚ L L) (xo : ιo → L)
    (hx : ∀ i j, der i (xo j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    {x : σ → K} (hind : AlgebraicIndependent L x) (w : σ → M) (T : Finset ℤ) (e : ℤ → M)
    (he : Set.InjOn e T) (C : ℤ → ℤ → MvPolynomial σ L)
    (hC : ∀ a, ∀ D ∈ T, IsWeightedHomogeneous w (C a D) (e D))
    (N d : ℤ) (hdT : d ∈ T) (hd : N - d ≤ d) (ha₀ : 1 ≤ N - d)
    (hC1 : C 1 d = C (N - d) d) (hC0 : aeval x (C (N - d) d) ≠ 0)
    (hCvan : ∀ a, N - d < a → C a d = 0) (F : ℤ → ιo → L)
    (hone : ∀ i, ∑ D ∈ T, aeval x (C (N - d) D) * algebraMap L K (F (D + (N - d)) i) = 0)
    (htwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i j,
      ∑ D ∈ T, (aeval x (C a D) * algebraMap L K (der j (F (D + a + b - N) i))
        + aeval x (C b D) * algebraMap L K (der i (F (D + a + b - N) j))) = 0) :
    (∀ i, F N i = 0) ∧ (∀ n, 2 ≤ n → n < N → ∀ i j, der j (F n i) = 0) ∧
      (∀ i j, der j (F 1 i) = -der i (F 1 j)) ∧ (∀ i j k, der k (der j (F 1 i)) = 0) ∧
      (∀ i k, der k (F 1 i - ∑ j, der j (F 1 i) * xo j) = 0) ∧
      ∀ i, F 1 i = ∑ j, der j (F 1 i) * xo j + (F 1 i - ∑ j, der j (F 1 i) * xo j) := by
  have hinj : Function.Injective (algebraMap L K) := (algebraMap L K).injective
  -- the separated equations at distance `d`
  have sone : ∀ i, F N i = 0 := by
    intro i
    have := one_wave_separate hind w T e he (C (N - d)) (fun D hD => hC _ D hD) (fun D => F (D + (N - d)) i)
      (hone i) d hdT
    rw [show d + (N - d) = N by ring] at this
    have h := (mul_eq_zero.mp this).resolve_left hC0
    exact hinj (by rw [h, map_zero])
  have stwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i j,
      aeval x (C a d) * algebraMap L K (der j (F (d + a + b - N) i))
        + aeval x (C b d) * algebraMap L K (der i (F (d + a + b - N) j)) = 0 :=
    fun a b h1 h2 h3 h4 i j => two_wave_separate hind w T e he (C a) (C b) (fun D hD => hC a D hD)
      (fun D hD => hC b D hD) _ _ (htwo a b h1 h2 h3 h4 i j) d hdT
  have kill0 : ∀ y : L, aeval x (C (N - d) d) * algebraMap L K y = 0 → y = 0 := fun y h =>
    hinj (by rw [(mul_eq_zero.mp h).resolve_left hC0, map_zero])
  refine ⟨sone, ?_, ?_⟩
  · intro n hn2 hnN i j
    by_cases hnd : n ≤ d
    · have e := stwo (N - d + n - 1) 1 (by omega) (by omega) le_rfl (by omega) j i
      rw [hCvan _ (by omega), map_zero, zero_mul, zero_add, hC1,
        show d + (N - d + n - 1) + 1 - N = n by ring] at e
      exact kill0 _ e
    · have e := stwo n (N - d) (by omega) (by omega) ha₀ (by omega) j i
      rw [hCvan _ (by omega), map_zero, zero_mul, zero_add,
        show d + n + (N - d) - N = n by ring] at e
      exact kill0 _ e
  · have hkill : ∀ i j, der j (F 1 i) = -der i (F 1 j) := by
      intro i j
      have e := stwo (N - d) 1 ha₀ (by omega) le_rfl (by omega) i j
      rw [hC1, show d + (N - d) + 1 - N = 1 by ring, ← mul_add, ← map_add] at e
      exact eq_neg_of_add_eq_zero_left (kill0 _ e)
    exact affine_of_killing der xo hx hcomm (F 1) hkill

end SkewRibbonRecognition.Comparison
