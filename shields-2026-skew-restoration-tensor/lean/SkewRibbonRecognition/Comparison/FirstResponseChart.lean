-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/FirstResponseChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/FirstResponseChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/FirstResponseChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Crossing
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The first response on the returned chart, from the keyed crossings

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:first-response`).

On the rational coordinate field of the returned chart, with the outside derivations and
coordinates of `first_response_chart`, the keyed one- and two-wave crossings of
`finite_block_of_keyed` supply the Killing equation of the first response.

* `killing_of_keyed`: `F_M = 0`, outside constancy of `F_n` for `2 ≤ n < M`, the Killing equation
  `∂_j F_{1,i} = -∂_i F_{1,j}`, and the first matrix and the intercept outside constant.
* `first_response_of_keyed`: the ordinary half of `ph:first-response` (a constant pure `PG` skew
  matrix) from the keyed crossings and the curl equations of `ph:gradient`.
  The same conclusions of `killing_of_keyed` give the mixed assertion that the first matrix is
  skew and outside constant, with an outside-constant intercept.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι : Type*} {ιP ιG : Type*} [Fintype ιP] [Fintype ιG] {σ K W : Type*} [CommRing K]
  [IsDomain K] [AddCommMonoid W] [Algebra (CoordField ι) K]

/-- **The Killing equation of the first response, from the keyed crossings.** -/
theorem killing_of_keyed {pC : ιP → ι} {gC : ιG → ι}
    (hinj : Function.Injective (Sum.elim pC gC))
    {x : σ → K} (hind : AlgebraicIndependent (CoordField ι) x) (w : σ → W) (e : ℤ → W) (N : ℤ)
    (he : Set.InjOn e (boxDist N)) (A : ℤ → ℤ → MvPolynomial σ (CoordField ι))
    (hA : ∀ j k, IsWeightedHomogeneous w (A j k) (e (j - k)))
    (hA0 : ∀ j k, j < 0 → A j k = 0) (hAN : ∀ j k, N < k → A j k = 0)
    (d : ℤ) (hdT : d ∈ boxDist N) (hd : N - d ≤ d) (ha₀ : 1 ≤ N - d)
    (hC1 : keyedPrefix A N 1 d = keyedPrefix A N (N - d) d)
    (hC0 : aeval x (keyedPrefix A N (N - d) d) ≠ 0)
    (hCvan : ∀ a, N - d < a → keyedPrefix A N a d = 0) (F : ℤ → ιP ⊕ ιG → CoordField ι)
    (hone : ∀ i, ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
      (if N - d ≤ k then algebraMap _ K (F (j - k + (N - d)) i) else 0) = 0)
    (htwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i i',
      ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
        ((if a ≤ k then algebraMap _ K (outsideDer pC gC i' (F (j - k + a + b - N) i)) else 0)
          + (if b ≤ k then algebraMap _ K (outsideDer pC gC i (F (j - k + a + b - N) i'))
            else 0)) = 0) :
    (∀ i, F N i = 0) ∧ (∀ n, 2 ≤ n → n < N → ∀ i j, outsideDer pC gC j (F n i) = 0) ∧
      (∀ i j, firstMatrix pC gC (F 1) i j = -firstMatrix pC gC (F 1) j i) ∧
      (∀ i j k, outsideDer pC gC k (firstMatrix pC gC (F 1) i j) = 0) ∧
      ∀ i k, outsideDer pC gC k
        (F 1 i - ∑ j, firstMatrix pC gC (F 1) i j * outsideCoord pC gC j) = 0 := by
  classical
  let : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := finite_block_of_keyed (outsideDer pC gC)
    (outsideCoord pC gC) (outsideDer_coord hinj) (fun i j f => outsideDer_comm i j f) hind w e N
    he A hA hA0 hAN d hdT hd ha₀ hC1 hC0 hCvan F hone htwo
  exact ⟨h1, h2, fun i j => h3 i j, fun i j k => h4 i j k, h5⟩

/-- **`ph:first-response`, ordinary half, from the keyed crossings.**  With the curl equations
`H C_{PP} = 0`, `J C_{GG} = 0` of `ph:gradient`, `H, J ≠ 0`, the first matrix is a constant pure
`PG` skew matrix. -/
theorem first_response_of_keyed {pC : ιP → ι} {gC : ιG → ι}
    (hinj : Function.Injective (Sum.elim pC gC))
    {x : σ → K} (hind : AlgebraicIndependent (CoordField ι) x) (w : σ → W) (e : ℤ → W) (N : ℤ)
    (he : Set.InjOn e (boxDist N)) (A : ℤ → ℤ → MvPolynomial σ (CoordField ι))
    (hA : ∀ j k, IsWeightedHomogeneous w (A j k) (e (j - k)))
    (hA0 : ∀ j k, j < 0 → A j k = 0) (hAN : ∀ j k, N < k → A j k = 0)
    (d : ℤ) (hdT : d ∈ boxDist N) (hd : N - d ≤ d) (ha₀ : 1 ≤ N - d)
    (hC1 : keyedPrefix A N 1 d = keyedPrefix A N (N - d) d)
    (hC0 : aeval x (keyedPrefix A N (N - d) d) ≠ 0)
    (hCvan : ∀ a, N - d < a → keyedPrefix A N a d = 0) (F : ℤ → ιP ⊕ ιG → CoordField ι)
    (hone : ∀ i, ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
      (if N - d ≤ k then algebraMap _ K (F (j - k + (N - d)) i) else 0) = 0)
    (htwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i i',
      ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
        ((if a ≤ k then algebraMap _ K (outsideDer pC gC i' (F (j - k + a + b - N) i)) else 0)
          + (if b ≤ k then algebraMap _ K (outsideDer pC gC i (F (j - k + a + b - N) i'))
            else 0)) = 0)
    (H J : CoordField ι) (hH : H ≠ 0) (hJ : J ≠ 0)
    (hPP : ∀ p p' : ιP, H * outsideDer pC gC (.inl p') (F 1 (.inl p)) = 0)
    (hGG : ∀ g g' : ιG, J * outsideDer pC gC (.inr g') (F 1 (.inr g)) = 0) :
    (∀ p p' : ιP, firstMatrix pC gC (F 1) (.inl p) (.inl p') = 0) ∧
      (∀ g g' : ιG, firstMatrix pC gC (F 1) (.inr g) (.inr g') = 0) ∧
      (∀ i j, firstMatrix pC gC (F 1) i j = -firstMatrix pC gC (F 1) j i) ∧
      ∀ i j k, outsideDer pC gC k (firstMatrix pC gC (F 1) i j) = 0 := by
  classical
  obtain ⟨-, -, hk, hc, -⟩ := killing_of_keyed hinj hind w e N he A hA hA0 hAN d hdT hd ha₀ hC1
    hC0 hCvan F hone htwo
  obtain ⟨h1, h2, h3⟩ := first_response_chart hinj (F 1) (fun i j => hk i j) H J hH hJ hPP hGG
  exact ⟨h1, h2, h3, hc⟩

end SkewRibbonRecognition.Comparison
