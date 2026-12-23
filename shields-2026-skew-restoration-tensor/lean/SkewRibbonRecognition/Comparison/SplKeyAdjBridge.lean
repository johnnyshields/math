-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplKeyAdjBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplKeyAdjBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplKeyAdjBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeAtlas
import SkewRibbonRecognition.Comparison.EndpointData
import SkewRibbonRecognition.Comparison.Defs

/-!
# The coherent keyed adjugate specializes to the keyed adjugate over `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`: the evaluation
`cohEv : ℚ[ϑ, H₁, H₂, …] → Λ`, `H_n ↦ h_n` (`ϑ ↦ h_0 = 1`), sends the coherent Jacobi-Trudi
matrix of `betaDiagramOf P` to `jtMatrix P 0`, hence `keyAdj (betaDiagramOf P) j k` to
`keyedAdj P j k` (`cohEv_keyAdj`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCoframeRigidity.Coframe Matrix Comparison Endpoints

/-- The evaluation of the coherent letters at the complete homogeneous symmetric functions. -/
noncomputable def cohEv : CohRing →ₐ[ℚ] Lambda := MvPolynomial.aeval fun n => hh (n : ℤ)

theorem cohEv_letterOf (k : ℤ) : cohEv (letterOf (MvPolynomial.X : ℕ → CohRing) k) = hh k := by
  unfold letterOf
  split_ifs with h
  · rw [map_zero, hh_of_neg h]
  · simp only [cohEv, MvPolynomial.aeval_X]
    congr 1
    omega

theorem cohEv_fullMatrix {n : ℕ} (P : Profile n) :
    cohEv.toRingHom.mapMatrix (fullMatrixOf (MvPolynomial.X : ℕ → CohRing)
      (betaDiagramOf P)) = Comparison.jtMatrix P 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf,
    Comparison.jtMatrix]
  change cohEv (letterOf MvPolynomial.X (P.xi i - P.zeta j)) = hh (0 + P.xi i - P.zeta j)
  rw [cohEv_letterOf]
  congr 1
  ring

/-- **The coherent keyed adjugate specializes to the keyed adjugate over `Λ`.** -/
theorem cohEv_keyAdj {n : ℕ} (P : Profile n) (j k : ℤ) :
    cohEv (keyAdj (betaDiagramOf P) j k) = keyedAdj P j k := by
  classical
  have hadj : ∀ c r, cohEv (adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing)
      (betaDiagramOf P)) c r) = adjugate (Comparison.jtMatrix P 0) c r := by
    intro c r
    have := congrFun (congrFun (RingHom.map_adjugate cohEv.toRingHom
      (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (betaDiagramOf P))) c) r
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    have hm : (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (betaDiagramOf P)).map
        ⇑cohEv.toRingHom = Comparison.jtMatrix P 0 := by
      have := cohEv_fullMatrix P
      simpa [RingHom.mapMatrix_apply] using this
    rw [hm] at this
    exact this
  unfold keyAdj keyedAdj
  by_cases hx : ∃ i, P.xi i = j
  · by_cases hy : ∃ l, P.zeta l = k
    · rw [dif_pos hx, dif_pos hy, map_sum]
      have hcol : ∀ c : Fin (n + 1), (betaDiagramOf P).col c = k ↔ c = hy.choose := fun c =>
        ⟨fun h => P.zeta_strictAnti.injective (h.trans hy.choose_spec.symm),
          fun h => h ▸ hy.choose_spec⟩
      have hrow : ∀ r : Fin (n + 1), (betaDiagramOf P).row r = j ↔ r = hx.choose := fun r =>
        ⟨fun h => P.xi_strictAnti.injective (h.trans hx.choose_spec.symm),
          fun h => h ▸ hx.choose_spec⟩
      rw [Finset.sum_eq_single hy.choose]
      · rw [map_sum, Finset.sum_eq_single hx.choose]
        · rw [if_pos ⟨(hcol _).2 rfl, (hrow _).2 rfl⟩, hadj]
        · intro r _ hr
          rw [if_neg (fun h => hr ((hrow r).1 h.2)), map_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        rw [map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg (fun h => hc ((hcol c).1 h.1)), map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_pos hx, dif_neg hy, map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (fun h => hy ⟨c, h.1⟩), map_zero]
  · rw [dif_neg hx, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg (fun h => hx ⟨r, h.2⟩), map_zero]

end SkewRibbonRecognition
