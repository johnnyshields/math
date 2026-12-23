/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBoundaryPolarization

/-!
# The energy of a run with zero boundary values

A run is a segment `s, ..., s + L` of the path of central windows of the two readings against the
source path (the source windows vary: constant at grids free in both reads, a child's inner window
elsewhere).  If the mate's first reading agrees with the source's at both ends of the segment, the
quadratic form of the difference increments has total zero, the two end terms being zero.  This is
`boundary_paired_path_polarization` at a shifted segment; the paper's `rs:packed-intervals`
energy over a maximal low-low run is its instance, the remaining inputs being the two cross
terms and the edge and self traces.
-/

open scoped BigOperators

namespace SkewRestorationBash

section Run

variable {ι R : Type*} [Fintype ι] [CommRing R]

local notation "Mat" => Matrix ι ι R

/-- **Run energy.**  On a segment of two readings and two source paths with equal node sums, edge
traces, self traces, vanishing cross and connection terms, and the first reading equal to the first
source at both ends, the difference increments have zero total energy. -/
theorem run_paired_path_energy (T W₁ W₂ V₁ V₂ : Mat) (A₁ A₂ F₁ F₂ : ℕ → Mat) (s L : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : R => 2 * x)
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ (s + i) + F₂ (s + i))
    (hEdge : pathEdgeTrace T W₁ (fun i => A₁ (s + i)) L +
        pathEdgeTrace T W₂ (fun i => A₂ (s + i)) L =
      pathEdgeTrace T V₁ (fun i => F₁ (s + i)) L + pathEdgeTrace T V₂ (fun i => F₂ (s + i)) L)
    (hSelf : pathSelfTrace T (fun i => A₁ (s + i)) L + pathSelfTrace T (fun i => A₂ (s + i)) L =
      pathSelfTrace T (fun i => F₁ (s + i)) L + pathSelfTrace T (fun i => F₂ (s + i)) L)
    (hcross : ∑ i ∈ Finset.range L, tracePair T T
      ((F₁ (s + i + 1) - F₁ (s + i)) - (F₂ (s + i + 1) - F₂ (s + i)))
      ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i))) = 0)
    (hconn : Matrix.trace (T * (F₁ (s + L) - F₁ s) * (W₁ - V₁)) +
      Matrix.trace (T * (F₂ (s + L) - F₂ s) * (W₂ - V₂)) = 0)
    (h₀ : A₁ s = F₁ s) (h₁ : A₁ (s + L) = F₁ (s + L)) :
    (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i)))
        ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i)))) = 0 := by
  have h := boundary_paired_path_polarization T W₁ W₂ V₁ V₂ (fun i => A₁ (s + i))
    (fun i => A₂ (s + i)) (fun i => F₁ (s + i)) (fun i => F₂ (s + i)) L hW₁ hW₂ hV₁ hV₂ hTwo
    hNode hEdge hSelf hcross hconn
  simp only [Nat.add_zero] at h
  rw [h₀, h₁, sub_self, sub_self, sub_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.trace_zero] at h
  exact h

/-- The one-site run, as a shape check: with zero boundary values on both sides of a single
window, the energy of that window's difference with the source vanishes. -/
theorem run_paired_energy_one_site (T W₁ W₂ V₁ V₂ : Mat) (A₁ A₂ F₁ F₂ : ℕ → Mat) (s : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : R => 2 * x)
    (hNode : ∀ i ≤ 2, A₁ (s + i) + A₂ (s + i) = F₁ (s + i) + F₂ (s + i))
    (hEdge : pathEdgeTrace T W₁ (fun i => A₁ (s + i)) 2 +
        pathEdgeTrace T W₂ (fun i => A₂ (s + i)) 2 =
      pathEdgeTrace T V₁ (fun i => F₁ (s + i)) 2 + pathEdgeTrace T V₂ (fun i => F₂ (s + i)) 2)
    (hSelf : pathSelfTrace T (fun i => A₁ (s + i)) 2 + pathSelfTrace T (fun i => A₂ (s + i)) 2 =
      pathSelfTrace T (fun i => F₁ (s + i)) 2 + pathSelfTrace T (fun i => F₂ (s + i)) 2)
    (hcross : ∑ i ∈ Finset.range 2, tracePair T T
      ((F₁ (s + i + 1) - F₁ (s + i)) - (F₂ (s + i + 1) - F₂ (s + i)))
      ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i))) = 0)
    (hconn : Matrix.trace (T * (F₁ (s + 2) - F₁ s) * (W₁ - V₁)) +
      Matrix.trace (T * (F₂ (s + 2) - F₂ s) * (W₂ - V₂)) = 0)
    (h₀ : A₁ s = F₁ s) (h₁ : A₁ (s + 2) = F₁ (s + 2)) :
    tracePair T T (A₁ (s + 1) - F₁ (s + 1)) (A₁ (s + 1) - F₁ (s + 1)) = 0 := by
  have h := run_paired_path_energy T W₁ W₂ V₁ V₂ A₁ A₂ F₁ F₂ s 2 hW₁ hW₂ hV₁ hV₂ hTwo hNode hEdge
    hSelf hcross hconn h₀ h₁
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have e₀ : A₁ (s + 0) - F₁ (s + 0) = 0 := by rw [Nat.add_zero, h₀, sub_self]
  have e₂ : A₁ (s + 1 + 1) - F₁ (s + 1 + 1) = 0 := by
    change A₁ (s + 2) - F₁ (s + 2) = 0
    rw [h₁, sub_self]
  simp only [Nat.add_zero, h₀, sub_self] at h
  rw [e₂] at h
  apply hTwo
  simp only [tracePair, sub_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg] at h ⊢
  linear_combination h

end Run

end SkewRestorationBash
