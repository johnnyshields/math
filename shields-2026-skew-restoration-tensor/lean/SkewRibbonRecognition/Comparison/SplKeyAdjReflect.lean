-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplKeyAdjReflect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplKeyAdjReflect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplKeyAdjReflect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplKeyAdjBridge
import SkewCoframeRigidity.Coframe.Coherent

/-!
# Equality of coherent keyed adjugates from equality over `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`.  The evaluation
`cohEv` factors the physical normalization `ϑ ↦ 1`: `physSpec = physInclude ∘ cohEv`
(`physSpec_eq_comp`).  The substitution `H_k ↦ ϑ H_k` multiplies every adjugate entry of the
coherent matrix by `ϑ^{N-1}` times its physical form (`thetaScale_adjugate`), and is injective
(`thetaScale_injective`).  Hence two keyed adjugates of same-size diagrams that agree under
`cohEv` agree in the coherent ring (`keyAdj_eq_of_cohEv`), and `keyAdj` equalities follow from
the `Λ`-side cofactor equalities (`keyAdj_eq_of_keyedAdj_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix Comparison Endpoints
  MvPolynomial

theorem physSpec_eq_comp :
    (physSpec : CohRing →ₐ[ℚ] CohRing) = physInclude.comp cohEv := by
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = 0
  · subst hk
    simp [physSpec, cohEv]
  · have h1 : physSpec (X k) = X k := by simp [physSpec, hk]
    have h2 : cohEv (X k) = X ⟨k, Nat.pos_of_ne_zero hk⟩ := by
      simp [cohEv, hh_natCast, hPos, Nat.pos_of_ne_zero hk]
    rw [h1, AlgHom.comp_apply, h2]
    simp only [physInclude]
    exact (MvPolynomial.rename_X (R := ℚ) (fun k : ℕ+ => (k : ℕ))
      (⟨k, Nat.pos_of_ne_zero hk⟩ : ℕ+)).symm

theorem thetaScale_adjugate {N : ℕ} (F : Matrix (Fin N) (Fin N) CohRing)
    (hF : ∀ i j, thetaScale (F i j) = (X 0 : CohRing) * physSpec (F i j)) (c r : Fin N) :
    thetaScale (adjugate F c r) = (X 0 : CohRing) ^ (N - 1) * physSpec (adjugate F c r) := by
  have h1 := congrFun (congrFun (RingHom.map_adjugate (thetaScale : CohRing →+* CohRing) F) c) r
  have h2 := congrFun (congrFun (RingHom.map_adjugate (physSpec : CohRing →+* CohRing) F) c) r
  have e : (thetaScale : CohRing →+* CohRing).mapMatrix F =
      (X 0 : CohRing) • (physSpec : CohRing →+* CohRing).mapMatrix F := by
    refine Matrix.ext fun i j => ?_
    simpa using hF i j
  simp only [RingHom.mapMatrix_apply] at h1 h2 e
  have h3 : thetaScale (adjugate F c r) = (adjugate (F.map ⇑(thetaScale : CohRing →+* CohRing))) c r :=
    h1
  have h4 : physSpec (adjugate F c r) = (adjugate (F.map ⇑(physSpec : CohRing →+* CohRing))) c r :=
    h2
  rw [h3, h4, e, Matrix.adjugate_smul]
  simp

/-- The coherent keyed adjugate scales by `ϑ^{N-1}`. -/
theorem thetaScale_keyAdj {N : ℕ} (D : BetaDiagram N) (j k : ℤ) :
    thetaScale (keyAdj D j k) = (X 0 : CohRing) ^ (N - 1) * physSpec (keyAdj D j k) := by
  classical
  unfold keyAdj
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact thetaScale_adjugate _ (fun i j => thetaScale_fullMatrix D i j) c r
  · simp

/-- **Equal keyed adjugates over `Λ` are equal in the coherent ring** (same diagram size). -/
theorem keyAdj_eq_of_cohEv {N : ℕ} (D E : BetaDiagram N) {j k j' k' : ℤ}
    (h : cohEv (keyAdj D j k) = cohEv (keyAdj E j' k')) : keyAdj D j k = keyAdj E j' k' := by
  apply thetaScale_injective
  rw [thetaScale_keyAdj, thetaScale_keyAdj]
  congr 1
  rw [physSpec_eq_comp]
  simp only [AlgHom.comp_apply, h]

/-- **Coherent keyed adjugate equality from the `Λ`-side cofactor equality.** -/
theorem keyAdj_eq_of_keyedAdj_eq {n : ℕ} (P : Profile n) {j k j' k' : ℤ}
    (h : keyedAdj P j k = keyedAdj P j' k') :
    keyAdj (betaDiagramOf P) j k = keyAdj (betaDiagramOf P) j' k' :=
  keyAdj_eq_of_cohEv _ _ (by rw [cohEv_keyAdj, cohEv_keyAdj, h])

end SkewRibbonRecognition
