/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralLaurentLift

/-!
# Pointwise original reads give the closed-path energy

Each adjacent projected derivative is compared in the regular residue.
The self comparison is taken at every real node, with its endpoint
multiplicity in the sum. The return lifts to the actual omitted raw field.
-/

open scoped BigOperators Matrix

namespace SkewRestorationClock

/-- The complete pointwise R2 and R4 observations give the closed paired
central energy. The two directed connections stay separate. -/
theorem central_closed_pointwise_paths_energy {d : ℕ} (S : ℕ)
    (T F₁ F₂ : Matrix (Fin d) (Fin d) (centralOtherRaws S))
    (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) (centralOtherRaws S)) (L : ℕ)
    (W₁ W₂ V₁ V₂ : Matrix (Fin d) (Fin d) (IsLocalRing.ResidueField (centralInfinity S).valuationSubring))
    (hEnd : A₁ L = A₁ 0) (hNode : ∀ i ≤ L, A₁ i + A₂ i = F₁ + F₂)
    (hSelf : ∀ i ≤ L, tracePair T T (A₁ i) (A₁ i) + tracePair T T (A₂ i) (A₂ i) =
      tracePair T T F₁ F₁ + tracePair T T F₂ F₂) :
    let ρ := centralOmittedResidue S
    let t := ρ.mapMatrix T
    let A₁' := fun i => ρ.mapMatrix (A₁ i)
    let A₂' := fun i => ρ.mapMatrix (A₂ i)
    let B₁ := ρ.mapMatrix F₁
    let B₂ := ρ.mapMatrix F₂
    Commute t W₁ → Commute t W₂ → Commute t V₁ → Commute t V₂ →
    (∀ i < L, pathEdge t W₁ (A₁' i) (A₁' (i + 1)) +
        pathEdge t W₂ (A₂' i) (A₂' (i + 1)) =
      pathEdge t V₁ B₁ B₁ + pathEdge t V₂ B₂ B₂) →
    (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i)) = 0 := by
  intro ρ t A₁' A₂' B₁ B₂ hW₁ hW₂ hV₁ hV₂ hEdge
  have hES : pathEdgeTrace t W₁ A₁' L + pathEdgeTrace t W₂ A₂' L =
      pathEdgeTrace t V₁ (fun _ => B₁) L + pathEdgeTrace t V₂ (fun _ => B₂) L := by
    unfold pathEdgeTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [← Matrix.trace_add, ← Matrix.mul_add, hEdge i (Finset.mem_range.mp hi)]
  have hSelf' (i : ℕ) (hi : i ≤ L) :
      tracePair t t (A₁' i) (A₁' i) + tracePair t t (A₂' i) (A₂' i) =
        tracePair t t B₁ B₁ + tracePair t t B₂ B₂ := by
    have h := congrArg ρ (hSelf i hi)
    simp only [map_add, central_map_tracePair] at h
    exact h
  have hSS : pathSelfTrace t A₁' L + pathSelfTrace t A₂' L =
      pathSelfTrace t (fun _ => B₁) L + pathSelfTrace t (fun _ => B₂) L := by
    unfold pathSelfTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := Finset.mem_range.mp hi
    have h₀ := hSelf' i he.le
    have h₁ := hSelf' (i + 1) (Nat.succ_le_of_lt he)
    linear_combination h₀ + h₁
  exact central_closed_path_energy_lifts S T F₁ F₂ A₁ A₂ L W₁ W₂ V₁ V₂
    hEnd hNode hW₁ hW₂ hV₁ hV₂ hES hSS

end SkewRestorationClock
