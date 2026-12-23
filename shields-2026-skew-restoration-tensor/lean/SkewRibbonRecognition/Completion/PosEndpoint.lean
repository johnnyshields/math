-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosEndpoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosEndpoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosEndpoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyGlue

/-!
# The endpoint product from the antidiagonal sums

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`: once the antidiagonal sums
`A_K = ∑_{i+j=K} (a_i b_j - a'_i b'_j)` of the coarse coefficients vanish after `ψ : h_n ↦ φ_n` for
every `K ≤ 2 M - 2`, the whole endpoint product agrees (`endpointProductEq_of_psi`).  This is the
last step of the empty case (`selfEmpty_core`), stated against the images of the sums so that
the positive case can feed it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

theorem endpointProductEq_of_psi {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') (hspan : span V = span V') (φ : ℕ → FractionRing Lambda)
    (hindM : AlgebraicIndependent ℚ (fun k : Fin (span V) => chartPhi φ ((k : ℕ) + 1)))
    (hext : ∀ K : ℕ, K + 2 ≤ 2 * span V →
      psiOf (chartPhi φ) (∑ i ∈ range (span V), ∑ j ∈ range (span V), if i + j = K then
        diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j -
          diagramAdj V' ((span V : ℤ) - i) 0 * diagramAdj V' (span V) j else 0) = 0) :
    EndpointProductEq V V' := by
  set M := span V with hM
  have hΦ0 : chartPhi φ 0 = 1 := by simp [chartPhi]
  have hmemV : ∀ i j : ℕ, (diagramAdj V ((M : ℤ) - i) 0 * diagramAdj V M j -
      diagramAdj V' ((M : ℤ) - i) 0 * diagramAdj V' M j) ∈ lowLetters M := by
    intro i j
    have h1 := diagramAdj_mem hV ((M : ℤ) - i) 0
    have h2 := diagramAdj_mem hV (M : ℤ) j
    have h3 := diagramAdj_mem hV' ((M : ℤ) - i) 0
    have h4 := diagramAdj_mem hV' (M : ℤ) j
    rw [← hspan] at h3 h4
    exact (lowLetters M).sub_mem ((lowLetters M).mul_mem h1 h2) ((lowLetters M).mul_mem h3 h4)
  refine endpointProductEq_of_sums hV hV' hspan (fun K => ?_)
  by_cases hK : K + 2 ≤ 2 * M
  · have hmemS : (∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then
        diagramAdj V ((M : ℤ) - i) 0 * diagramAdj V M j -
          diagramAdj V' ((M : ℤ) - i) 0 * diagramAdj V' M j else 0)) ∈ lowLetters M :=
      (lowLetters M).sum_mem fun i _ => (lowLetters M).sum_mem fun j _ => by
        split_ifs
        · exact hmemV i j
        · exact Subalgebra.zero_mem _
    exact psi_injOn (chartPhi φ) hΦ0 hindM hmemS (Subalgebra.zero_mem _)
      (by rw [hext K hK, map_zero])
  · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega

end SkewRibbonRecognition
