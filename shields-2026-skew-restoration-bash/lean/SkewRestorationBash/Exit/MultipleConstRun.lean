/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleResidueRun
import SkewRestorationBash.Exit.MultipleOffsetEnergy

/-!
# The run energy against a constant native reference

Along a maximal low--low run the reference is the pair of native central inverses `L_0, R_0`, the
same at every node of the run: `L_j = L_0 + X_j`, `R_j = R_0 - X_j`.  The source increments then
vanish, so the cross term and the connection traces of the general run energy are zero without any
support hypothesis: this is the paper's "subtract the adjacent equations from the same-index
equations and sum over the run", and it leaves the energy of the differences alone.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Const

variable {K : Type*} [CommRing K] {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) K

/-- **The run energy against a constant reference.**  The reference `F₁, F₂` is the same at every
node.  The pointwise paired edge and self equations, the node sums, and zero values at the two ends
give zero total energy, with no support hypothesis. -/
theorem residue_run_energy_const (T W₁ W₂ V₁ V₂ F₁ F₂ : Mat) (A₁ A₂ : ℕ → Mat) (s L : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : K => 2 * x)
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ + F₂)
    (hEdge : ∀ i < L,
      pathEdge T W₁ (A₁ (s + i)) (A₁ (s + i + 1)) + pathEdge T W₂ (A₂ (s + i)) (A₂ (s + i + 1)) =
        pathEdge T V₁ F₁ F₁ + pathEdge T V₂ F₂ F₂)
    (hSelf : ∀ i ≤ L,
      tracePair T T (A₁ (s + i)) (A₁ (s + i)) + tracePair T T (A₂ (s + i)) (A₂ (s + i)) =
        tracePair T T F₁ F₁ + tracePair T T F₂ F₂)
    (h₀ : A₁ s = F₁) (h₁ : A₁ (s + L) = F₁) :
    (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (s + i + 1) - F₁) - (A₁ (s + i) - F₁))
        ((A₁ (s + i + 1) - F₁) - (A₁ (s + i) - F₁))) = 0 := by
  refine run_paired_path_energy T W₁ W₂ V₁ V₂ A₁ A₂ (fun _ => F₁) (fun _ => F₂) s L hW₁ hW₂ hV₁ hV₂
    hTwo hNode ?_ ?_ ?_ ?_ h₀ h₁
  · unfold pathEdgeTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add]
    exact congrArg (fun M => Matrix.trace (T * M)) (hEdge i (Finset.mem_range.mp hi))
  · unfold pathSelfTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hSelf i (Finset.mem_range.mp hi).le
    have h2 := hSelf (i + 1) (Finset.mem_range.mp hi)
    linear_combination h1 + h2
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp [tracePair]
  · simp

end Const

section Descent

variable {K : Type*} [Field K] [IsFormallyReal K] {d : ℕ}

/-- **A constant-reference run returns every entry on and above the diagonal.**  If at every shift
`q < d` the increments having nothing above offset `q` forces the run energy at shift `q` to vanish
(the content of `residue_run_energy_const` at that shift), then every node of the run equals the
reference on and above the diagonal. -/
theorem run_upper_zero_const (A : ℕ → Matrix (Fin d) (Fin d) K) (F : Matrix (Fin d) (Fin d) K)
    (s L : ℕ) (h₀ : A s = F)
    (hE : ∀ q < d, (∀ i ∈ Finset.range L, ∀ a b : Fin d, a.val + q < b.val →
        ((A (s + i + 1) - F) - (A (s + i) - F)) a b = 0) →
      ∑ i ∈ Finset.range L, tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q)
        ((A (s + i + 1) - F) - (A (s + i) - F)) ((A (s + i + 1) - F) - (A (s + i) - F)) = 0) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A (s + i) - F) a b = 0 := by
  have hinc := upper_zero_of_energies (Finset.range L)
    (fun i => (A (s + i + 1) - F) - (A (s + i) - F)) hE
  intro i
  induction i with
  | zero =>
    intro _ a b _
    simp [h₀]
  | succ i ih =>
    intro hi a b hab
    have h1 := ih (by omega) a b hab
    have h2 := hinc i (Finset.mem_range.mpr (by omega)) a b hab
    have : (A (s + (i + 1)) - F) a b = (A (s + i) - F) a b +
        ((A (s + i + 1) - F) - (A (s + i) - F)) a b := by
      simp only [Matrix.sub_apply]; ring
    rw [this, h1, h2, add_zero]

end Descent


end SkewRestorationBash
