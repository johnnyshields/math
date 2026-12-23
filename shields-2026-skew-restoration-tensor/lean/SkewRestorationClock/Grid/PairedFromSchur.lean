/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PairedFromSchur.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.StrictConcrete
import SkewRestorationClock.Windows.BordersWinCommon
import SkewRestorationClock.Grid.CalibrationCharts

/-!
# Equal paired products of two profiles with equal Schur function

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`): "The same holds for `R_+ R_-` by the original paired identity and
`lem:strip` on the source and trial."

The paired product `G = U^* U` of a profile is determined through its span by the Schur function:
two profiles with equal Schur function have equal span, equal `χ` (`chi_eq_of_schur_eq`) and equal
`G` through that degree (`pairedG_agree_of_schur`).  `hHF_of_schur` is the hypothesis `hHF` of
`strict_product_concrete`: the mate parent and a source diagram with the same Schur function have
equal paired products below `n`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Strip PowerSeries

theorem span_eq_of_schur_eq' {n n' : ℕ} (P : Profile n) (P' : Profile n')
    (hS : P.schur = P'.schur) : Prof.span P = Prof.span P' := by
  have hs1 : SkewGluing.span P.cells = Prof.span P := Prof.span_cells
  have hs2 : SkewGluing.span P'.cells = Prof.span P' := Prof.span_cells
  have hsp : SkewGluing.span P.cells = SkewGluing.span P'.cells :=
    span_eq_of_cellSchur_eq P.isConnectedSkew_cells P'.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  omega

theorem span_pos' {n : ℕ} (P : Profile n) : 0 < Prof.span P := by
  have := P.xi_pos 0
  unfold Prof.span
  omega

/-- **Equal paired products from equal Schur functions.** -/
theorem pairedG_agree_of_schur {n n' : ℕ} (P : Profile n) (P' : Profile n')
    (hS : P.schur = P'.schur) {k : ℕ} (hk : k ≤ Prof.span P + 1) :
    AgreeBelow k (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P))
      (gOf (Prof.span P') jtSeries (Prof.properPaddedInverse P')) := by
  have hm := span_eq_of_schur_eq' P P' hS
  have hw0 := span_pos' P'
  have hχ := chi_eq_of_schur_eq P' P (w := Prof.span P') rfl hm hS.symm hw0
  have := Windows.gOf_profile_eq P P' hm (by exact hχ)
  intro j hj
  exact this j (by omega)

/-- **`hHF` of `strict_product_concrete`**: the mate parent `P₂` and a source diagram `BF` of
profile `P₁` with the same Schur function. -/
theorem hHF_of_schur {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {BF : Diagram}
    (hcp : cellProfile BF = ⟨n₁, P₁⟩) (hS : P₁.schur = P₂.schur) {k : ℕ}
    (hk : k ≤ Prof.span P₂ + 1) :
    AgreeBelow k (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
      unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) (pairedG BF) := by
  have hm := span_eq_of_schur_eq' P₂ P₁ hS.symm
  have h := pairedG_agree_of_schur P₂ P₁ hS.symm hk
  have e : pairedG BF = gOf (Prof.span P₁) jtSeries (Prof.properPaddedInverse P₁) := by
    unfold pairedG bdL
    rw [hcp]
  rw [e, mul_comm]
  exact h

/-- **`eq:strict-product` for concrete composites, from the Schur data.**  `strict_product_concrete`
with `hHF` taken from the equal Schur functions of the mate parent `P₂` and the source `P₁`, and `hG`
from the Schur functions `±f` of the maximum whole `BY` and its counterpart `BY'`.  The remaining
inputs are the strip shapes of the source, trial, whole and counterpart (`lem:strip`). -/
theorem strict_product_of_schur {p : ℕ} (hp : p ≠ 0) {n : ℕ} {f : Lambda} {n₁ n₂ : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} (hS : P₁.schur = P₂.schur) (hn2 : n ≤ Prof.span P₂ + 1)
    {BF BT BY BY' RE RK : Diagram} {lF lF' lT lT' lY lY' lY2 lY2' : LambdaField⟦X⟧}
    (hcp : cellProfile BF = ⟨n₁, P₁⟩)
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
    (hm : Prof.span (cellProfile BY).2 = Prof.span (cellProfile BY').2)
    (hw0 : 0 < Prof.span (cellProfile BY').2)
    (h1 : ∃ ε : ℤˣ, (cellProfile BY').2.schur = ((ε : ℤ) : Lambda) * f)
    (h2 : ∃ ε : ℤˣ, (cellProfile BY).2.schur = ((ε : ℤ) : Lambda) * f)
    (hn : n ≤ Prof.span (cellProfile BY').2 + 1) :
    GriddedBelow p n
      ((unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹) *
        (unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
          (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)) := by
  have := strict_product_concrete hp
    (UH := unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
    (UH' := unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
    hBF hBT hRE hRK hlF hlF' hlT hlT' hlY hlY' hlY2 hlY2' sF sF' sT sT' sY sY' sZ sZ'
    (hHF_of_schur hcp hS hn2) (agreeBelow_pairedG_of_schur hm hw0 h1 h2 hn)
  convert this using 1

end SkewRestorationClock.Grid
