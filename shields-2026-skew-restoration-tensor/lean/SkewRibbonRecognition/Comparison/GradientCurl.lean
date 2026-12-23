-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/GradientCurl.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/GradientCurl.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/GradientCurl.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.FirstResponseChart

/-!
# The curl of the ordinary gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Whole currents and the first
complete grade" (`app:physical`, `ph:gradient`, the step from `ph:ordinary-gradient` to the curl
equations `H_a C_{PP} = J_a C_{GG} = 0`).

On a ring with commuting derivations `∂_i` and coordinates `x_j`, `∂_i x_j = [i = j]`, an equation
`N x + Φ + ∇S = 0` with `N` and `Φ` outside constant has a symmetric matrix `N`: its antisymmetric
Jacobian is the curl of a gradient (`symm_of_gradient`).  In `ph:gradient` the matrix is
`diag(H_a C_{PP}, J_a C_{GG})` with `C` skew, so both blocks vanish (`curl_of_gradient`); with
`H_a, J_a ≠ 0` on a domain these are the hypotheses `hPP`, `hGG` of `first_response_of_keyed`
(`first_response_of_gradient`, which takes the gradient equation itself in place of `hPP`, `hGG`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The curl of a gradient equation.**  If `∑_j N_{ij} x_j + Φ_i + ∂_i S = 0` for every `i`,
with `N` and `Φ` annihilated by every `∂_k`, then `N` is symmetric. -/
theorem symm_of_gradient (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    (N : ι → ι → K) (Φ : ι → K) (S : K) (hN : ∀ k i j, der k (N i j) = 0)
    (hΦ : ∀ k i, der k (Φ i) = 0) (heq : ∀ i, ∑ j, N i j * x j + Φ i + der i S = 0) (i j : ι) :
    N i j = N j i := by
  have hd : ∀ i j, der j (∑ k, N i k * x k + Φ i + der i S) = N i j + der j (der i S) := by
    intro i j
    rw [map_add, map_add, map_sum, hΦ, add_zero]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [Derivation.leibniz, hN, hx, ite_eq_left rfl, smul_zero, add_zero, smul_eq_mul, mul_one]
    · intro k _ hk
      rw [Derivation.leibniz, hN, hx, ite_eq_right (Ne.symm hk), smul_zero, smul_zero, add_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have e1 := hd i j
  have e2 := hd j i
  rw [heq, map_zero] at e1 e2
  rw [hcomm j i] at e1
  linear_combination e2 - e1

/-- **`ph:gradient`, the curl equations.**  With the first matrix `C` skew on the numerator and
denominator coordinates and `diag(H C_{PP}, J C_{GG}) x + Φ + ∇S = 0`, the two products vanish:
`H C_{PP} = 0` and `J C_{GG} = 0`. -/
theorem curl_of_gradient {ιP ιG : Type*} [Fintype ιP] [Fintype ιG] [DecidableEq ιP]
    [DecidableEq ιG]
    (der : ιP ⊕ ιG → Derivation ℚ K K) (x : ιP ⊕ ιG → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (hC : ∀ i j, C i j = -C j i) (H J : K)
    (hCc : ∀ k i j, der k (C i j) = 0) (hH : ∀ k, der k H = 0) (hJ : ∀ k, der k J = 0)
    (Φ : ιP ⊕ ιG → K) (S : K) (hΦ : ∀ k i, der k (Φ i) = 0)
    (heq : ∀ i, ∑ j, (Sum.elim (fun p => Sum.elim (fun p' => H * C (.inl p) (.inl p'))
        (fun _ => 0)) (fun g => Sum.elim (fun _ => 0) (fun g' => J * C (.inr g) (.inr g'))) i j)
        * x j + Φ i + der i S = 0) :
    (∀ p p' : ιP, H * C (.inl p) (.inl p') = 0) ∧ ∀ g g' : ιG, J * C (.inr g) (.inr g') = 0 := by
  have hN : ∀ k i j, der k (Sum.elim (fun p => Sum.elim (fun p' => H * C (.inl p) (.inl p'))
      (fun _ => 0)) (fun g => Sum.elim (fun _ => 0) (fun g' => J * C (.inr g) (.inr g'))) i j)
      = 0 := by
    intro k i j
    rcases i with p | g <;> rcases j with p' | g' <;>
      simp [Derivation.leibniz, hCc, hH, hJ]
  have hs := symm_of_gradient der x hx hcomm _ Φ S hN hΦ heq
  have hhalf : ∀ a : K, a = -a → a = 0 := by
    intro a ha
    have : (2 : ℚ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [ha]; ring
    have := congrArg (fun y => (1 / 2 : ℚ) • y) this
    simpa [smul_smul] using this
  refine ⟨fun p p' => hhalf _ ?_, fun g g' => hhalf _ ?_⟩
  · have := hs (.inl p) (.inl p')
    simp only [Sum.elim_inl] at this
    linear_combination this + H * hC (.inl p') (.inl p)
  · have := hs (.inr g) (.inr g')
    simp only [Sum.elim_inr] at this
    linear_combination this + J * hC (.inr g') (.inr g)

section Keyed

open MvPolynomial

variable {ι : Type*} {ιP ιG : Type*} [Fintype ιP] [Fintype ιG]
  {σ K' W : Type*} [CommRing K'] [IsDomain K'] [AddCommMonoid W] [Algebra (CoordField ι) K']

/-- **`ph:first-response`, ordinary half, from the keyed crossings and the gradient equation.**
The hypotheses `hPP`, `hGG` of `first_response_of_keyed` are replaced by the gradient equation
`diag(H C_{PP}, J C_{GG}) x + Φ + ∇S = 0` of `ph:gradient` (`ph:ordinary-gradient` after the
finite theorem), with `H, J ≠ 0` outside constant and `Φ` outside independent: its curl gives
`H C_{PP} = J C_{GG} = 0` (`curl_of_gradient`) on the skew, outside-constant first matrix
`C` of `killing_of_keyed`. -/
theorem first_response_of_gradient {pC : ιP → ι} {gC : ιG → ι}
    (hinj : Function.Injective (Sum.elim pC gC))
    {x : σ → K'} (hind : AlgebraicIndependent (CoordField ι) x) (w : σ → W) (e : ℤ → W) (N : ℤ)
    (he : Set.InjOn e (boxDist N)) (A : ℤ → ℤ → MvPolynomial σ (CoordField ι))
    (hA : ∀ j k, IsWeightedHomogeneous w (A j k) (e (j - k)))
    (hA0 : ∀ j k, j < 0 → A j k = 0) (hAN : ∀ j k, N < k → A j k = 0)
    (d : ℤ) (hdT : d ∈ boxDist N) (hd : N - d ≤ d) (ha₀ : 1 ≤ N - d)
    (hC1 : keyedPrefix A N 1 d = keyedPrefix A N (N - d) d)
    (hC0 : aeval x (keyedPrefix A N (N - d) d) ≠ 0)
    (hCvan : ∀ a, N - d < a → keyedPrefix A N a d = 0) (F : ℤ → ιP ⊕ ιG → CoordField ι)
    (hone : ∀ i, ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
      (if N - d ≤ k then algebraMap _ K' (F (j - k + (N - d)) i) else 0) = 0)
    (htwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i i',
      ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
        ((if a ≤ k then algebraMap _ K' (outsideDer pC gC i' (F (j - k + a + b - N) i)) else 0)
          + (if b ≤ k then algebraMap _ K' (outsideDer pC gC i (F (j - k + a + b - N) i'))
            else 0)) = 0)
    (H J : CoordField ι) (hH : H ≠ 0) (hJ : J ≠ 0) (hHc : ∀ k, outsideDer pC gC k H = 0)
    (hJc : ∀ k, outsideDer pC gC k J = 0) (Φ : ιP ⊕ ιG → CoordField ι) (S : CoordField ι)
    (hΦ : ∀ k i, outsideDer pC gC k (Φ i) = 0)
    (heq : ∀ i, ∑ j, (Sum.elim (fun p => Sum.elim
        (fun p' => H * firstMatrix pC gC (F 1) (.inl p) (.inl p')) (fun _ => 0))
        (fun g => Sum.elim (fun _ => 0)
          (fun g' => J * firstMatrix pC gC (F 1) (.inr g) (.inr g'))) i j)
        * outsideCoord pC gC j + Φ i + outsideDer pC gC i S = 0) :
    (∀ p p' : ιP, firstMatrix pC gC (F 1) (.inl p) (.inl p') = 0) ∧
      (∀ g g' : ιG, firstMatrix pC gC (F 1) (.inr g) (.inr g') = 0) ∧
      (∀ i j, firstMatrix pC gC (F 1) i j = -firstMatrix pC gC (F 1) j i) ∧
      ∀ i j k, outsideDer pC gC k (firstMatrix pC gC (F 1) i j) = 0 := by
  classical
  let : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  obtain ⟨-, -, hk, hc, -⟩ := killing_of_keyed hinj hind w e N he A hA hA0 hAN d hdT hd ha₀ hC1
    hC0 hCvan F hone htwo
  obtain ⟨hPP, hGG⟩ := curl_of_gradient (outsideDer pC gC) (outsideCoord pC gC)
    (outsideDer_coord hinj) (fun i j f => outsideDer_comm i j f) (firstMatrix pC gC (F 1)) hk H J
    (fun k i j => hc i j k) hHc hJc Φ S hΦ heq
  refine first_response_of_keyed hinj hind w e N he A hA hA0 hAN d hdT hd ha₀ hC1 hC0 hCvan F hone
    htwo H J hH hJ (fun p p' => ?_) (fun g g' => ?_)
  · have := hPP p p'
    rwa [firstMatrix] at this
  · have := hGG g g'
    rwa [firstMatrix] at this

end Keyed

end SkewRibbonRecognition.Comparison
