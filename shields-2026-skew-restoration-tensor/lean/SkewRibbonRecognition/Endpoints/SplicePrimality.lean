-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SplicePrimality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SplicePrimality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SplicePrimality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SpliceWeight
import SkewRibbonRecognition.Endpoints.Primality

/-!
# The splices have associated Schur functions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

From `κ_B s_S = κ_D s_T` in `Λ`, with `S = D ◁ J` and `T = J ◁ B` splices of connected normalized
diagrams and caps of the same positive span, `s_S` and `s_T` are associates: both are irreducible
(connected diagrams), and neither divides the corner on the other side because the corner has
strictly smaller weight.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison

variable {j d c : ℕ}

theorem splice_not_dvd_corner_left (K : BetaDiagram (d + 1)) (B : BetaDiagram (j + 1))
    (hK : IsNorm K) (hB : IsNorm B) (hKc : K.Connected) :
    ¬ schurOf lambdaLetters (splice K B hK hB) ∣ cornerOf lambdaLetters K := by
  apply not_dvd_of_weight_lt (isWeightedHomogeneous_schurOf _)
    (isWeightedHomogeneous_cornerOf K hK hKc) (cornerOf_lambda_ne_zero hKc)
  rw [betaWeight_splice]
  have h1 := betaWeight_nonneg K
  have h2 := betaWeight_nonneg B
  have h3 : 0 < K.row 0 := top_pos K hK
  have h4 : 0 < betaWeight B := by
    unfold betaWeight
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_pos (fun i _ => by have := B.row_nonempty i; omega) Finset.univ_nonempty
  omega

theorem splice_not_dvd_corner_right (K : BetaDiagram (d + 1)) (B : BetaDiagram (j + 1))
    (hK : IsNorm K) (hB : IsNorm B) (hBc : B.Connected) :
    ¬ schurOf lambdaLetters (splice K B hK hB) ∣ cornerOf lambdaLetters B := by
  apply not_dvd_of_weight_lt (isWeightedHomogeneous_schurOf _)
    (isWeightedHomogeneous_cornerOf B hB hBc) (cornerOf_lambda_ne_zero hBc)
  rw [betaWeight_splice]
  have h1 := betaWeight_nonneg K
  have h2 := betaWeight_nonneg B
  have h3 : 0 < B.row 0 := top_pos B hB
  have h4 : 0 < betaWeight K := by
    unfold betaWeight
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_pos (fun i _ => by have := K.row_nonempty i; omega) Finset.univ_nonempty
  omega

/-- **`s_S` and `s_T` are associates** when `κ_B s_S = κ_D s_T`. -/
theorem associated_splices (J : BetaDiagram (j + 1)) (D : BetaDiagram (d + 1))
    (B : BetaDiagram (c + 1)) (hJ : IsNorm J) (hD : IsNorm D) (hB : IsNorm B)
    (hJc : J.Connected) (hDc : D.Connected) (hBc : B.Connected)
    (hcross : cornerOf lambdaLetters B * schurOf lambdaLetters (splice D J hD hJ) =
      cornerOf lambdaLetters D * schurOf lambdaLetters (splice J B hJ hB)) :
    Associated (schurOf lambdaLetters (splice D J hD hJ))
      (schurOf lambdaLetters (splice J B hJ hB)) := by
  have hS := irreducible_schurOf_connected _ (splice_norm D J hD hJ)
    (splice_connected D J hD hJ hDc hJc)
  have hT := irreducible_schurOf_connected _ (splice_norm J B hJ hB)
    (splice_connected J B hJ hB hJc hBc)
  exact associated_of_cross_mul hS hT hcross (splice_not_dvd_corner_left D J hD hJ hDc)
    (splice_not_dvd_corner_right J B hJ hB hBc)

end SkewRibbonRecognition.Endpoints
