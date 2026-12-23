/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.KillingStep
import SkewRibbonRecognition.Endpoints.FirstGrade

/-!
# The finite block at the first grade of the complete coarse array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`), with `ph:first-grade` discharged.

`finite_block_of_firstGrade_actual`: `finite_block_of_firstGrade` with its `FirstGradeConclusion`
input supplied by `Endpoints.firstGradeStatement`, for two distinct connected coequal profiles of
span `M ≥ 3` at the first nonzero grade `μ` of their adjugate difference.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Endpoints SkewGluing

variable {K : Type*} [CommRing K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`ph:finite-block` at the first grade.** -/
theorem finite_block_of_firstGrade_actual [IsDomain K] (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    {n n' : ℕ} (V : Profile n) (V' : Profile n') (hM : V.xi 0 = V'.xi 0) (h3 : 3 ≤ V.xi 0)
    (hs : V.schur = V'.schur) (hne : ∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ V V' j k ≠ 0) (hfirst : ∀ g < μ, ∀ j k, gradeDiff g V V' j k = 0)
    (φ : CoordRing →+* K) (hφ : Function.Injective φ) (F : ℤ → ι → K)
    (hone : ∀ a D i, φ (prefixSum μ V V' (V.xi 0) a D) * F (D + a) i = 0)
    (htwo : ∀ a b D n, 1 ≤ a → a ≤ V.xi 0 → 1 ≤ b → b ≤ V.xi 0 → n = D + a + b - V.xi 0 →
      ∀ i j, φ (prefixSum μ V V' (V.xi 0) a D) * der j (F n i)
        + φ (prefixSum μ V V' (V.xi 0) b D) * der i (F n j) = 0) :
    (∀ i, F (V.xi 0) i = 0) ∧ (∀ m, 2 ≤ m → m < V.xi 0 → ∀ i j, der j (F m i) = 0) ∧
      (∀ i j, der j (F 1 i) = -der i (F 1 j)) ∧ (∀ i j k, der k (der j (F 1 i)) = 0) ∧
      (∀ i k, der k (F 1 i - ∑ j, der j (F 1 i) * x j) = 0) ∧
      ∀ i, F 1 i = ∑ j, der j (F 1 i) * x j + (F 1 i - ∑ j, der j (F 1 i) * x j) :=
  finite_block_of_firstGrade der x hx hcomm μ V V'
    (firstGradeStatement V V' hM h3 hs hne μ hμ hfirst) φ hφ F hone htwo

end SkewRibbonRecognition.Comparison
