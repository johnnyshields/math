/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StrictConcrete.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.StripG

/-!
# `eq:strict-product` for concrete composites

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`) with the strip shapes of `Grid.StripG`.

`strict_product_concrete` applies `strip_G_agree` to the four composites of the statement: the
source `F`, the trial `T_K`, the maximum whole `Y` of the mate and its counterpart `Y'` on the
source, each against the row strip of its own mark (`R_K ∘ E_K` for the trial and `Y`, `R_E ∘ E_E`
for the source and `Y'`).  The inputs are the strip formulas of the composites and of their turned
boards (the conclusions of `Strip.strip_formula`, `strip_formula_turned`), the equality of the paired
products of the mate and the source (`Ribbon.common_G`) and of the two whole components (equal
function).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon PowerSeries

variable {p : ℕ}

/-- The paired product `G_B = U_B^* U_B` of a diagram. -/
noncomputable def pairedG (B : Diagram) : LambdaField⟦X⟧ :=
  gOf (Prof.span (cellProfile B).2) jtSeries (bdL B)

theorem constantCoeff_pairedG {B : Diagram} (hB : IsConnectedSkew B) :
    constantCoeff (pairedG B) = 1 := by
  unfold pairedG gOf
  rw [map_mul]
  have h1 : constantCoeff (unitU (Prof.span (cellProfile B).2) (bdL B) jtSeries) = 1 :=
    constantCoeff_diagU B
  have h2 : constantCoeff (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) = 1 := by
    rw [← diagU_rotate hB]; exact constantCoeff_diagU _
  rw [h1, h2, mul_one]

/-- **`R_+ R_-` is gridded below `n`, for concrete composites.**  `BF`, `BT`, `BY`, `BY'` are the
source, trial, maximum whole and counterpart; `RE`, `RK` the row strips of the two marks.  Each
`G_B` has the strip shape `G_R (l' l)(z^p)` (hypotheses `hs…`, from the strip formulas), the mate
and the source have equal paired products below `n` (`hHF`) and so do `Y`, `Y'` (`hG`). -/
theorem strict_product_concrete (hp : p ≠ 0) {n : ℕ} {UH UH' : LambdaField⟦X⟧}
    {BF BT BY BY' RE RK : Diagram} {lF lF' lT lT' lY lY' lY2 lY2' : LambdaField⟦X⟧}
    (hBF : IsConnectedSkew BF) (hBT : IsConnectedSkew BT) (hRE : IsConnectedSkew RE)
    (hRK : IsConnectedSkew RK)
    (hlF : coeff 0 lF = 1) (hlF' : coeff 0 lF' = 1) (hlT : coeff 0 lT = 1)
    (hlT' : coeff 0 lT' = 1) (hlY : coeff 0 lY = 1) (hlY' : coeff 0 lY' = 1)
    (hlY2 : coeff 0 lY2 = 1) (hlY2' : coeff 0 lY2' = 1)
    (sF : ∀ k, k < n → coeff k (diagU BF) = coeff k (diagU RE * gridExpand p lF))
    (sF' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BF).2) (antiT (bdL BF)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries * gridExpand p lF'))
    (sT : ∀ k, k < n → coeff k (diagU BT) = coeff k (diagU RK * gridExpand p lT))
    (sT' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile RK).2) (antiT (bdL RK)) jtSeries * gridExpand p lT'))
    (sY : ∀ k, k < n → coeff k (diagU BY) = coeff k (diagU RK * gridExpand p lY))
    (sY' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BY).2) (antiT (bdL BY)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile RK).2) (antiT (bdL RK)) jtSeries * gridExpand p lY'))
    (sZ : ∀ k, k < n → coeff k (diagU BY') = coeff k (diagU RE * gridExpand p lY2))
    (sZ' : ∀ k, k < n →
      coeff k (unitU (Prof.span (cellProfile BY').2) (antiT (bdL BY')) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
          gridExpand p lY2'))
    (hHF : AgreeBelow n (UH * UH') (pairedG BF)) (hG : AgreeBelow n (pairedG BY) (pairedG BY')) :
    GriddedBelow p n (UH * (diagU BT)⁻¹ *
      (UH' * (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)) := by
  have hF := strip_G_agree hp sF sF'
  have hT := strip_G_agree hp sT sT'
  have hY := strip_G_agree hp sY sY'
  have hZ := strip_G_agree hp sZ sZ'
  have hlam : ∀ {l l' : LambdaField⟦X⟧}, coeff 0 l = 1 → coeff 0 l' = 1 →
      constantCoeff (l' * l) ≠ 0 := fun h h' => by
    rw [constantCoeff_pair_coarse h h']; exact one_ne_zero
  have eT : diagU BT * unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries =
      pairedG BT := by
    unfold pairedG gOf; rw [mul_comm]; rfl
  have hc : ∀ {B : Diagram}, IsConnectedSkew B → constantCoeff (gOf (Prof.span (cellProfile B).2)
      jtSeries (bdL B)) ≠ 0 := fun hB => by
    have h := constantCoeff_pairedG hB
    unfold pairedG at h
    rw [h]; exact one_ne_zero
  have hTT : constantCoeff (diagU BT * unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT))
      jtSeries) ≠ 0 := by
    rw [eT]; exact hc hBT
  refine strict_product hp (hlam hlF hlF') (hlam hlT hlT') (hlam hlY hlY')
    (hc hRK) (hc hRE) hTT hHF hF ?_ hG hY hZ
  rw [eT]; exact hT

end SkewRestorationClock.Grid
