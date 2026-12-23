/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEnds.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinComposite
import SkewRestorationClock.Grid.BorderEndsG

/-!
# `SourceEnds` from the strip shapes of the source ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows of
the composition."

`Setting.StripEnds RE` is the strip shape of the ends of the source below `p`
(`lem:strip`): every forward end `U_L` of the source has the coefficients of `U_{RE} l_L(z^p)` and
every turned end `U_R` those of `U_{RE}^* l_R(z^p)`, with `l_L(0) = l_R(0) = 1`, for one connected
row strip `RE`.  It is the hypothesis `hends` of `Grid.borderData_of_strips` at `n = p`.  Since
`l(z^p)` is `1` below `p`, `Setting.sourceEnds_of_strips` gives `SourceEnds` with `UF = U_{RE}`,
`UT = U_{RE}^*`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip PowerSeries

theorem coeff_mul_gridExpand_below {p : ℕ} (hp : 0 < p) (G l : LambdaField⟦X⟧)
    (hl : coeff 0 l = 1) {k : ℕ} (hk : k < p) :
    coeff k (G * gridExpand p l) = coeff k G := by
  have := Strip.coeff_mul_gridExpand hp G l 0 k hk
  simpa [hl] using this

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The strip shape of the ends of the source below `p`** over the row strip `RE`. -/
def StripEnds (RE : Diagram) : Prop :=
  IsConnectedSkew RE ∧
    ∀ UL UR : LambdaField⟦X⟧, EndForward S.O₁ UL → EndTurned S.O₁ UR →
      ∃ lL lR : LambdaField⟦X⟧, coeff 0 lL = 1 ∧ coeff 0 lR = 1 ∧
        (∀ k, k < p → coeff k UL = coeff k (diagU RE * gridExpand p lL)) ∧
        (∀ k, k < p → coeff k UR =
          coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
            gridExpand p lR))

/-- **`SourceEnds` from the strip shapes of the source ends.** -/
theorem sourceEnds_of_strips {RE : Diagram} (h : S.StripEnds RE) : S.SourceEnds := by
  obtain ⟨-, hends⟩ := h
  have hp := S.hp
  refine ⟨diagU RE, unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨lL, lR, hlL, -, hF, -⟩ := hends _
      (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) (Or.inl rfl)
      (Or.inl rfl)
    rw [hF n hn, coeff_mul_gridExpand_below hp _ _ hlL hn]
  · intro n hn
    obtain ⟨lL, lR, -, hlR, -, hT⟩ := hends
      (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) _ (Or.inl rfl) (Or.inl rfl)
    rw [hT n hn, coeff_mul_gridExpand_below hp _ _ hlR hn]
  · intro k hk LY CY IY hY n hn
    obtain ⟨lL, lR, hlL, hlR, hF, hT⟩ := hends (unitU s LY jtSeries)
      (unitU s (antiT LY) jtSeries) (Or.inr ⟨k, hk, LY, CY, IY, hY, rfl⟩)
      (Or.inr ⟨k, hk, LY, CY, IY, hY, rfl⟩)
    exact ⟨by rw [hF n hn, coeff_mul_gridExpand_below hp _ _ hlL hn],
      by rw [hT n hn, coeff_mul_gridExpand_below hp _ _ hlR hn]⟩

/-- **`lem:windows`, second clause**, for a composite mate whose source ends have the strip shape. -/
theorem windows_of_composite_strips {ω : MarkedInner} {R RE : Diagram} {N : ℕ}
    (hmatch : S.MatchingC) (hws : w ≤ s) (hps : p ≤ s) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → Words.wordY R i = 0) (hN : 1 ≤ N)
    (hcomp : cellProfile (ω.compose R) = ⟨n₂, P₂⟩) (hRE : S.StripEnds RE) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
  S.windows_of_composite hmatch hws hps hω hp hf hR hspR hRrow hN hcomp
    (S.sourceEnds_of_strips hRE)

end Setting

end SkewRestorationClock.Windows
