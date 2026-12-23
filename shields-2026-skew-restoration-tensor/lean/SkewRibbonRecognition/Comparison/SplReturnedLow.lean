-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplReturnedLow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplReturnedLow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplReturnedLow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplKeyAdjReflect
import SkewRibbonRecognition.Comparison.SplRowValueInputs
import SkewRibbonRecognition.Endpoints.MixedUpperEndpoint
import SkewRibbonRecognition.Endpoints.EndpointScalarExact

/-!
# The returned low equation in the coherent gauge

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`: the `Λ`-side
cofactor equality `A_{w,0}(W) = A_{v,δ}(W)` of `markCofactor_eq_of_rowValueZero` gives, through
`keyAdj_eq_of_keyedAdj_eq`, the coherent-gauge equality of `ReturnedLowEquation`
(`keyAdj_eq_of_rowValueZero`), for `0 < w`.  The `w = 0` case of the statement is not covered.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

/-- **The returned low equation, `0 < w`.** -/
theorem keyAdj_eq_of_rowValueZero (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hRV : RowValueZero L L.μ.width 0)
    (hw0 : 0 < (L.w : ℤ)) (hwv : (L.w : ℤ) < L.μ.width) :
    keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.w 0 =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.μ.width L.δ :=
  keyAdj_eq_of_keyedAdj_eq (cellProfile L.μ.W).2
    (markCofactor_eq_of_rowValueZero hc hW hph hRV hw0 hwv)

/-- **The returned low equation at `w = 0`**: both sides vanish, since the row beta `0` is absent
and `δ = v` is not a column beta of `W` (all column betas of `W` are below its span `v`). -/
theorem keyAdj_returned_zero (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hw : L.w = 0) :
    keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.w 0 =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) L.μ.width L.δ := by
  have hWc := pivot_connected_W L.legal hc hph hW
  have hxiW : (cellProfile L.μ.W).2.xi 0 = (L.μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  set P := (cellProfile L.μ.W).2 with hP
  have hL : keyAdj (betaDiagramOf P) L.w 0 = 0 := by
    refine keyAdj_of_row (betaDiagramOf P) (fun r => ?_) 0
    have h1 := P.xi_sub_zeta r
    have h2 := P.r_pos r
    have h3 := P.zeta_nonneg r
    change P.xi r ≠ (L.w : ℤ)
    omega
  have hR : keyAdj (betaDiagramOf P) L.μ.width L.δ = 0 := by
    refine keyAdj_of_col (betaDiagramOf P) _ (fun c => ?_)
    have h1 := P.xi_sub_zeta c
    have h2 := P.r_pos c
    have h4 : P.xi c ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le c)
    change P.zeta c ≠ L.δ
    unfold LandingData.δ
    omega
  rw [hL, hR]

/-- **`ReturnedLowEquation` from the `n = 0` row value at the landings with `w > 0`.** -/
theorem returnedLowEquation_of_rowValueZero
    (hRV : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
      L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → χ.ω.case.IsMixed → 0 < L.w →
      RowValueZero L L.μ.width 0) :
    ReturnedLowEquation := by
  intro n F H χ ψ L hb hW hc hph hδ hmix
  by_cases hw : L.w = 0
  · exact keyAdj_returned_zero hc hW hph hw
  · have hw0 : 0 < L.w := Nat.pos_of_ne_zero hw
    have hwv : (L.w : ℤ) < L.μ.width := by unfold LandingData.δ at hδ; omega
    exact keyAdj_eq_of_rowValueZero hc hW hph (hRV n F H χ ψ L hb hW hc hph hδ hmix hw0)
      (by exact_mod_cast hw0) hwv

/-- **`ReturnedLowEquation` from the row-value inputs** at every such landing. -/
theorem returnedLowEquation_of_inputs
    (hI : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
      L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → χ.ω.case.IsMixed → 0 < L.w →
      RowValueInputs L) :
    ReturnedLowEquation :=
  returnedLowEquation_of_rowValueZero fun n F H χ ψ L hb hW hc hph hδ hmix hw0 =>
    rowValueZero_of_inputs hc hW hph (hI n F H χ ψ L hb hW hc hph hδ hmix hw0) hw0
      (by unfold LandingData.δ at hδ; omega)

end SkewRibbonRecognition
