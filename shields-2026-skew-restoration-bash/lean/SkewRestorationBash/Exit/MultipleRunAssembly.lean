/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCompensatedEnergy
import SkewRestorationBash.Exit.MultipleOtherFieldReal

/-!
# A run between two literal ends returns its band, in the residue

Along a run of windows with the reference constant, the paired node sums, the paired edge
equations and the paired same-index equations at every shift `q < d` (each with the Toeplitz series
`τ q` of its tested derivation: nothing below the lag `q`, a unit at `q`), together with the
reference at both ends, give every node on and above the diagonal equal to the reference.  This
is `residue_run_energy_const` at each shift, summed by the greatest-offset descent of
`run_upper_zero_compensated` in the formally real residue field.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

section Assembly

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX) {d : ℕ}

/-- **The run returns its band.** -/
theorem gap_run_returns (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top))
    (F₁ F₂ : Matrix (Fin d) (Fin d) (OtherField c.top)) (s L : ℕ)
    (τ : ℕ → ℕ → OtherField c.top)
    (hτ0 : ∀ q < d, ∀ r < q, τ q r = 0) (hτq : ∀ q < d, τ q q = 1)
    (W₁ W₂ V₁ V₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top))
    (hW₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₁ q))
    (hW₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₂ q))
    (hV₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₁ q))
    (hV₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₂ q))
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ + F₂)
    (hEdge : ∀ q < d, ∀ i < L,
      pathEdge (Shields.toeplitzLower (τ q) d) (W₁ q) (A₁ (s + i)) (A₁ (s + i + 1)) +
        pathEdge (Shields.toeplitzLower (τ q) d) (W₂ q) (A₂ (s + i)) (A₂ (s + i + 1)) =
      pathEdge (Shields.toeplitzLower (τ q) d) (V₁ q) F₁ F₁ +
        pathEdge (Shields.toeplitzLower (τ q) d) (V₂ q) F₂ F₂)
    (hSelf : ∀ q < d, ∀ i ≤ L,
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₁ (s + i)) (A₁ (s + i)) +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₂ (s + i)) (A₂ (s + i)) =
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₁ F₁ +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₂ F₂)
    (h₀ : A₁ s = F₁) (h₁ : A₁ (s + L) = F₁) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A₁ (s + i) - F₁) a b = 0 := by
  haveI := otherField_isFormallyReal c.top
  have hTwo : Function.Injective fun x : OtherField c.top => 2 * x := by
    intro x y hxy
    have h2 : (2 : OtherField c.top) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2 hxy
  refine run_upper_zero_compensated A₁ F₁ s L h₀ τ hτ0 hτq ?_
  intro q hq _
  exact residue_run_energy_const _ (W₁ q) (W₂ q) (V₁ q) (V₂ q) F₁ F₂ A₁ A₂ s L (hW₁ q hq) (hW₂ q hq) (hV₁ q hq)
    (hV₂ q hq) hTwo hNode (hEdge q hq) (hSelf q hq) h₀ h₁

end Assembly

end SkewRestorationBash
