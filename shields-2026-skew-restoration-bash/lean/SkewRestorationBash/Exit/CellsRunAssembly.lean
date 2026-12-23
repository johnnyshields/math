/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRunOffsets
import SkewRestorationBash.Exit.CellsExitAlgebra

/-!
# The boundary equations of a run, and the run theorem from its ingredients

With the exterior values `X_0 = X_{r+1} = 0`, the adjacent Riccati equation at the first edge is the
entering equation `X_1 K = 0` and at the last edge the exit equation `K' X_r = 0`.  Only the interior
edges `1 ≤ j < r` are genuine paired equations.  `run_upper_zero_of_ingredients` is the descending
offset induction from the entering, exit and interior-edge equations, the same-index equations, and
the zero corners.  The entering and exit equations at the shift `d` are required only under the
ceiling `d`, which is what the terminal-block case `d < L` provides.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Assembly

variable {w : ℕ}

theorem riccati_edges_of_boundary {R : Type*} [CommRing R] {m : ℕ}
    (X : ℕ → Matrix (Fin m) (Fin m) R) (r : ℕ) (K K' T : Matrix (Fin m) (Fin m) R)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hent : 1 ≤ r → X 1 * K = 0) (hexit : 1 ≤ r → K' * X r = 0)
    (hint : ∀ j, 1 ≤ j → j < r → pairedRiccati K K' T (X (j + 1)) (X j) = 0) :
    ∀ j ≤ r, pairedRiccati K K' T (X (j + 1)) (X j) = 0 := by
  intro j hj
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have : j = 0 := by omega
    subst this
    simp [pairedRiccati, hr, h0]
  · by_cases hj0 : j = 0
    · subst hj0
      simp [pairedRiccati, h0, hent hr1]
    · by_cases hjr : j = r
      · subst hjr
        simp [pairedRiccati, hr, hexit hr1]
      · exact hint j (by omega) (by omega)

/-- **The run theorem from its ingredients.**  The entering equation, the exit equation, the interior
adjacent equations and the same-index equations at every tangent, with zero exterior values and zero
corner entries, give zero entries on and above the diagonal of every node. -/
theorem run_upper_zero_of_ingredients (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (r : ℕ) (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hent : ∀ d < w, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → X 1 * Kd d = 0)
    (hexit : ∀ d < w, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → K'd d * X r = 0)
    (hint : ∀ d < w, ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d < w, ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a ≤ b → X j a b = 0 :=
  run_upper_zero_of_equations X r ρ Kd K'd h0 hr
    (fun d hd hc => riccati_edges_of_boundary X r _ _ _ h0 hr (hent d hd hc) (hexit d hd hc) (hint d hd))
    hsame hcorner

/-- **The run theorem from its ingredients, down to the offset `L`.**  The same ingredients, required
only at the shifts `d ≥ L`, give zero entries of every node at offset at least `L`: the terminal
block of width `L` is what remains. -/
theorem run_offsets_zero_of_ingredients (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (L r : ℕ) (hLw : L ≤ w) (ρ : ℕ → CohField)
    (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hent : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → X 1 * Kd d = 0)
    (hexit : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → K'd d * X r = 0)
    (hint : ∀ d, L ≤ d → d < w → ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d, L ≤ d → d < w → ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + L ≤ b.val → X j a b = 0 :=
  run_offsets_zero_from X L r hLw ρ Kd K'd h0 hr
    (fun d hLd hd hc => riccati_edges_of_boundary X r _ _ _ h0 hr (hent d hLd hd hc)
      (hexit d hLd hd hc) (hint d hLd hd))
    hsame hcorner

end Assembly

end SkewRestorationBash
