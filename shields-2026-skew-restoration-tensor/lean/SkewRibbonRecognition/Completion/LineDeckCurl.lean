-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckCurl.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckCurl.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckCurl.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.GradientCurl
import SkewRibbonRecognition.Comparison.LandingWholeAssembly

/-!
# The curl of the three-weight gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "Taking the whole curl gives
`H_a C_PP = 0`, `J_a C_GG = 0`, `K_a C_PG = 0`."  The first response `F_1 = A x + b` enters the
cutoff equation at the order `n = 1` with the weight `K_a` on the constant mixed blocks, while
the orders `n ≥ 2` and the order-one diagonal blocks enter with `H_a` and `J_a`.

* `WeightedMatrix C H J K`: the matrix with the entries `H C_ij` on the numerator block, `J C_ij`
  on the denominator block and `K C_ij` on the two mixed blocks.
* `curl_of_weighted_gradient`: if `C` is skew with outside-constant entries and
  `∑_j (w C)_{ij} x_j + Φ_i + ∂_i S = 0`, every entry `w_{ij} C_{ij}` vanishes.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The matrix with the entries `H C_ij` (numerator block), `J C_ij` (denominator block) and
`K C_ij` (both mixed blocks). -/
def WeightedMatrix {ιP ιG : Type*} (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (H J Km : K) :
    ιP ⊕ ιG → ιP ⊕ ιG → K :=
  Sum.elim (fun p => Sum.elim (fun p' => H * C (.inl p) (.inl p'))
      (fun g' => Km * C (.inl p) (.inr g')))
    (fun g => Sum.elim (fun p' => Km * C (.inr g) (.inl p'))
      (fun g' => J * C (.inr g) (.inr g')))

/-- **The curl of the weighted gradient equation.** -/
theorem curl_of_weighted_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (der : ι → Derivation ℚ K K) (x : ι → K)
    (hx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    (w : ι → ι → K) (hw : ∀ i j, w i j = w j i) (hwc : ∀ k i j, der k (w i j) = 0)
    (C : ι → ι → K) (hC : ∀ i j, C i j = -C j i) (hCc : ∀ k i j, der k (C i j) = 0)
    (Φ : ι → K) (S : K) (hΦ : ∀ k i, der k (Φ i) = 0)
    (heq : ∀ i, ∑ j, (w i j * C i j) * x j + Φ i + der i S = 0) (i j : ι) :
    w i j * C i j = 0 := by
  have hs := symm_of_gradient der x hx hcomm (fun i j => w i j * C i j) Φ S
    (fun k i j => by simp [Derivation.leibniz, hwc, hCc]) hΦ heq i j
  have hhalf : ∀ a : K, a = -a → a = 0 := by
    intro a ha
    have : (2 : ℚ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [ha]; ring
    have := congrArg (fun y => (1 / 2 : ℚ) • y) this
    simpa [smul_smul] using this
  apply hhalf
  rw [hw j i, hC j i] at hs
  linear_combination hs

end SkewRibbonRecognition.Comparison
