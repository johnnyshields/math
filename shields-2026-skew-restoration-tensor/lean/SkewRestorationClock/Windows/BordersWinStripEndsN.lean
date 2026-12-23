/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEndsN.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinCharts

/-!
# The strip shapes of the source ends below an arbitrary `n`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the strip formula (`eq:strip`), below `n ≤ m p`, `m = span A`.

`Setting.StripEndsBelow n RE` is `Setting.StripEnds RE` with the shapes required in every degree
`k < n` instead of `k < p` (`StripEnds RE` is `StripEndsBelow p RE`).  It is the hypothesis `hends` of
`Grid.borderData_of_strips` at `n = t p`, for the pair `(UL, UR)` with coarse inputs depending on the
pair, and one row strip `RE`.  `Setting.stripEndsBelow_of_charts`: the strip formulas give it
whenever the identification holds in the degrees below `n` and `n ≤ m p` for the outers.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The strip shape of the ends of the source below `n`** over the row strip `RE`. -/
def StripEndsBelow (n : ℕ) (RE : Diagram) : Prop :=
  IsConnectedSkew RE ∧
    ∀ UL UR : LambdaField⟦X⟧, EndForward S.O₁ UL → EndTurned S.O₁ UR →
      ∃ lL lR : LambdaField⟦X⟧, coeff 0 lL = 1 ∧ coeff 0 lR = 1 ∧
        (∀ k, k < n → coeff k UL = coeff k (diagU RE * gridExpand p lL)) ∧
        (∀ k, k < n → coeff k UR =
          coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
            gridExpand p lR))

theorem stripEnds_iff_below (RE : Diagram) : S.StripEnds RE ↔ S.StripEndsBelow p RE := Iff.rfl

/-- **`StripEndsBelow n` from the charts of the ends**, for `n ≤ m p` at every outer. -/
theorem stripEndsBelow_of_charts {ω : MarkedInner} {R : Diagram} {N s₀ t₀ s₁ t₁ n : ℕ}
    {Hc Hc' : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hph : ω.HasPhases s₀ t₀) (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ : coeff s₀ (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s₀) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s₀ (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hF : ∀ UL : LambdaField⟦X⟧, EndForward S.O₁ UL →
      ∃ (A : Diagram) (m : ℕ), IsConnectedSkew A ∧ span A = m ∧ n ≤ m * p ∧ m ≤ N ∧
        (∀ k, k < n → coeff k UL = coeff k (diagU (ω.compose A))) ∧
        ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
            LambdaField,
          IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
            (Finset.univ.image (Prof.properCol (cellProfile A).2))
            (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (hT : ∀ UR : LambdaField⟦X⟧, EndTurned S.O₁ UR →
      ∃ (A : Diagram) (m : ℕ) (l' : LambdaField⟦X⟧), IsConnectedSkew A ∧ span A = m ∧
        n ≤ m * p ∧ m ≤ N ∧
        (∀ k, k < n → coeff k UR =
          coeff k (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
            jtSeries)) ∧
        coeff 0 l' = 1 ∧ (∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0) ∧
        (∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)) :
    S.StripEndsBelow n (ω.compose R) := by
  refine ⟨hω.isConnectedSkew_compose hR, fun UL UR hUL hUR => ?_⟩
  obtain ⟨A, m, hA, hspA, hnm, hmN, hUA, Lc, hLc⟩ := hF UL hUL
  obtain ⟨A', m', l', hA', hspA', hnm', hmN', hUA', hl0', hlY', hlX'⟩ := hT UR hUR
  obtain ⟨hl0, -, -⟩ := unitU_flags (cellProfile A).2 hLc
  have e1 := strip_formula_unitU hω hp hf hph hA hR hspA hspR hmN hRrow hσ hHc hLc
  have e2 := strip_formula_turned hω hp hf hph' hA' hR hspA' hspR hmN' hRrow hσ' hHc' hl0' hlY'
    hlX'
  exact ⟨_, l', hl0, hl0',
    fun k hk => (hUA k hk).trans (e1 k (lt_of_lt_of_le hk hnm)),
    fun k hk => (hUA' k hk).trans (e2 k (lt_of_lt_of_le hk hnm'))⟩

end Setting

end SkewRestorationClock.Windows
