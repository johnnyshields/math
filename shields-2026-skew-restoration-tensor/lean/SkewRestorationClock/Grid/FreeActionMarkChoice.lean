/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionMarkChoice.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermEnds
import SkewRestorationClock.Grid.FreeActionTermDir
import SkewRestorationClock.Strip.WordsDir

/-!
# The directions of the three signals when the child strip is the reference strip or its half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the strip hypotheses of the signals on `f° = z^{ap} b_x / (𝓗 Γ_E)`.

The strip `ω_K^* ∘ R_K` of the incident child is the reference strip `ω ∘ R` itself
(`ω_K^* = ω`, `R_K = R`) or its half-turn (`ω_K = ω`, `R_K = R^*`); in both cases the paired heats
agree (`gammaPair_rotate`), so the ratio `Γ_K Γ_E⁻¹` is `1` and gridded to every degree
(`gammaPair_ratio_one`).  `hY_of_endData` then gives the three `Dir` facts of the chart theorem for
`EndData` ends: the left end along its own strip, the right end over the half-turn
(`hYR_of_endData`) and the child (`endDir_child_gen`), from the variation alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- The paired heat of the half-turned strip is that of the strip. -/
theorem gammaPair_rotate_compose {ω : MarkedInner} {R : Diagram} (hω : ω.IsLegal)
    (hR : IsConnectedSkew R) :
    gammaPair (ω.rotate.compose (rotate R)) = gammaPair (ω.compose R) := by
  rw [MarkedInner.rotate_compose hR.2.1 ω, gammaPair_rotate (hω.isConnectedSkew_compose hR)]

/-- **The ratio of the strip of the child to the reference strip is gridded to every degree** when
the two strips are equal or half-turns of each other. -/
theorem gammaPair_ratio_one {p n : ℕ} (hp : p ≠ 0) {ω ω' : MarkedInner} {R R' : Diagram}
    (hω : ω.IsLegal) (hR : IsConnectedSkew R)
    (hmark : (ω' = ω ∧ R' = R) ∨ (ω' = ω.rotate ∧ R' = rotate R)) :
    GriddedBelow p n (gammaPair (ω'.compose R') * (gammaPair (ω.compose R))⁻¹) := by
  have hE : constantCoeff (gammaPair (ω.compose R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have e : gammaPair (ω'.compose R') = gammaPair (ω.compose R) := by
    rcases hmark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact gammaPair_rotate_compose hω hR
  rw [e, PowerSeries.mul_inv_cancel _ hE]
  intro k hk hd
  have hk0 : k ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  simp [PowerSeries.coeff_one, hk0]

/-- **The three `Dir` facts of the chart theorem for `EndData` ends**, from the variation alone: `EL`
along its own strip, `ER` over the half-turn, and the incident child `EY` whose strip is the
reference strip or its half-turn. -/
theorem hY_of_endData {p a mv : ℕ} {fpr : Lambda} (hf : Prime fpr) (EL EY ER : EndData p a)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hwK : EY.ω.width = EL.ω.width)
    (hmark : (EY.ω = EL.ω ∧ EY.R = EL.R) ∨ (EY.ω = EL.ω.rotate ∧ EY.R = rotate EL.R))
    (hspL : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ mv)
    (hspY : Prof.span (cellProfile (EY.ω.compose EY.R)).2 ≤ mv) {W : LambdaField⟦X⟧}
    (x : Fin (EL.ω.width + 1) → LambdaField) (hx : rhoRow EL.ω.width W ⬝ᵥ x = 0)
    {D : DerOn LambdaField}
    (hvar : IsVariation D mv jtSeries
      (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x)) :
    (childOf hf (Sum.inl EL : EndData p a ⊕ TermData fpr p a)).Dir D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) ∧
      (childOf hf (Sum.inl EY : EndData p a ⊕ TermData fpr p a)).Dir D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) ∧
      (childOf hf (Sum.inl ER : EndData p a ⊕ TermData fpr p a)).Dir D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) := by
  have hp0 : p ≠ 0 := by have := EL.hf2; omega
  have hL := hYL_of_endData hf EL x hx hspL hvar
  refine ⟨hL, ?_, hYR_of_endData hf EL ER hERω hERR hL⟩
  have hg := gammaPair_ratio_one (p := p) (n := EY.N * p + EY.ω.width + 1) hp0 EL.hω EL.hR hmark
  exact endDir_child_gen EY EL.ω EL.R x hx hwK hg (isVariation_mono hvar hspY)

end SkewRestorationClock.Grid
