/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripG.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.StrictProduct
import SkewRestorationClock.Strip.Turned

/-!
# The strip shape of the paired product

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`): "Applying `lem:strip` separately to them and using equality of their
intrinsic paired products gives `Γ_K / Γ_E` gridded strictly below `t p`.  The same holds for
`R_+ R_-` by the original paired identity and `lem:strip` on the source and trial."

The strip formula for a board `B = A ∘_ω E` and for its turned board
(`Strip.strip_formula`, `Strip.strip_formula_turned`) gives `U_B ≡ γ l(z^p)` and
`U_B^* ≡ γ^* l'(z^p)` below `M p`, with `γ`, `γ^*` the inputs of the row strip `R ∘_ω E`.  Their
product is the strip shape `G_B ≡ Γ_R (l' l)(z^p)` of the paired product
(`strip_G_agree`), the form in which `Grid.strict_product` consumes the source, trial, maximum
whole and counterpart.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **The strip shape of the paired product `G = U^* U` of a composite.**  From the strip
formulas of the board `B` and of its turned board (the conclusions of `Strip.strip_formula` and
`Strip.strip_formula_turned`), `G_B ≡ G_R · (l' l)(z^p)` below `n`, where `G_R` is the paired
product of the row strip `R'`. -/
theorem strip_G_agree (hp : p ≠ 0) {B R' : Diagram} {l l' : LambdaField⟦X⟧} {n : ℕ}
    (hstrip : ∀ k, k < n →
      coeff k (diagU B) = coeff k (diagU R' * gridExpand p l))
    (hstrip' : ∀ k, k < n →
      coeff k (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries *
          gridExpand p l')) :
    AgreeBelow n (gOf (Prof.span (cellProfile B).2) jtSeries (bdL B))
      (gOf (Prof.span (cellProfile R').2) jtSeries (bdL R') * expand p hp (l' * l)) := by
  unfold gOf
  have h1 : AgreeBelow n (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries)
      (unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries * gridExpand p l') := hstrip'
  have h2 : AgreeBelow n (unitU (Prof.span (cellProfile B).2) (bdL B) jtSeries)
      (unitU (Prof.span (cellProfile R').2) (bdL R') jtSeries * gridExpand p l) := hstrip
  have h3 := h1.mul h2
  rw [gridExpand_eq_expand hp, gridExpand_eq_expand hp] at h3
  have e : unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries *
        expand p hp l' *
      (unitU (Prof.span (cellProfile R').2) (bdL R') jtSeries * expand p hp l) =
      unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries *
        unitU (Prof.span (cellProfile R').2) (bdL R') jtSeries * expand p hp (l' * l) := by
    rw [map_mul]; ring
  rw [e] at h3
  exact h3

/-- The coarse series `l' l` of the paired product has constant term one when `l` and `l'` do. -/
theorem constantCoeff_pair_coarse {l l' : LambdaField⟦X⟧} (hl : coeff 0 l = 1)
    (hl' : coeff 0 l' = 1) : constantCoeff (l' * l) = 1 := by
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hl, hl',
    one_mul]

end SkewRestorationClock.Grid
