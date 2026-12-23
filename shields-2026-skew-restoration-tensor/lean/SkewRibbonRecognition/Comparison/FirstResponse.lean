-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/FirstResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/FirstResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/FirstResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.KillingStep

/-!
# The ordinary first response is a constant pure `PG` skew matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, ordinary half).

The outside coordinates split into numerator coordinates `P` and denominator coordinates `G`.
`first_response_pure_PG` assembles the ordinary assertion of `ph:first-response` from the
Killing step and the curl equations of its proof: the first matrix `A_{ij} = ∂_j F_{1,i}` is
skew and outside constant (`ph:killing`), and the curl equations `H_a C_{PP} = 0`,
`J_a C_{GG} = 0` with some `H_a ≠ 0` and some `J_a ≠ 0` (`ph:gradient`) make its `PP` and `GG`
blocks vanish, so it is a constant pure `PG` skew matrix and `F_1 = A x + b` with `b` outside
constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {ιP ιG : Type*} [Fintype ιP]
  [Fintype ιG] [DecidableEq ιP] [DecidableEq ιG]

/-- **`ph:first-response`, ordinary half.**  Given the Killing equation for the first response
on the outside coordinates `P ⊕ G` and the curl equations `H C_{PP} = 0`, `J C_{GG} = 0` with
`H, J ≠ 0`, the first matrix `A_{ij} = ∂_j F_{1,i}` is skew, outside constant, and pure `PG`,
and `F_1 = A x + b` with `b` outside constant. -/
theorem first_response_pure_PG (der : ιP ⊕ ιG → Derivation ℚ K K) (x : ιP ⊕ ιG → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f)) (F₁ : ιP ⊕ ιG → K)
    (hkill : ∀ i j, der j (F₁ i) = -der i (F₁ j)) (H J : K) (hH : H ≠ 0) (hJ : J ≠ 0)
    (hPP : ∀ p p' : ιP, H * der (.inl p') (F₁ (.inl p)) = 0)
    (hGG : ∀ g g' : ιG, J * der (.inr g') (F₁ (.inr g)) = 0) :
    (∀ i j, der j (F₁ i) = -der i (F₁ j)) ∧ (∀ i j k, der k (der j (F₁ i)) = 0) ∧
      (∀ p p' : ιP, der (.inl p') (F₁ (.inl p)) = 0) ∧
      (∀ g g' : ιG, der (.inr g') (F₁ (.inr g)) = 0) ∧
      (∀ i k, der k (F₁ i - ∑ j, der j (F₁ i) * x j) = 0) ∧
      ∀ i, F₁ i = ∑ j, der j (F₁ i) * x j + (F₁ i - ∑ j, der j (F₁ i) * x j) := by
  obtain ⟨-, h2, h3, h4⟩ := affine_of_killing der x hx hcomm F₁ hkill
  exact ⟨hkill, h2, fun p p' => (mul_eq_zero.mp (hPP p p')).resolve_left hH,
    fun g g' => (mul_eq_zero.mp (hGG g g')).resolve_left hJ, h3, h4⟩

end SkewRibbonRecognition.Comparison
