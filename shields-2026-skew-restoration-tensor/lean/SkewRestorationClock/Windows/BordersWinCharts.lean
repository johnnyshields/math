/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCharts.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinStripEnds
import SkewRestorationClock.Strip.Formula
import SkewRestorationClock.Strip.Turned

/-!
# `StripEnds` from the chart shapes of the source ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At span `lp + w` with `l ≥ 2` the source has a proper chart on that component",
and the strip formula (`eq:strip`) for the input of a composite `ω ∘ A` against that of the row
strip `ω ∘ R`.

`Setting.stripEnds_of_charts`: let `ω` be a legal mark of pitch `p ≥ 2` with phases `(s₀, t₀)`
(and `ω*` with phases `(s₁, t₁)`), `R` a connected row outer of span `N ≥ 1` with nonzero second
sequences `σ`, `σ'` of the strips `ω ∘ R`, `ω* ∘ R*`, and `Hc`, `Hc'` the coarse series of `σ`,
`σ'`.  Suppose every forward end of the source agrees below `p` with the input of `ω ∘ A` for a
connected outer `A` of span `m`, `1 ≤ m ≤ N`, whose proper square has a padded inverse `Lc` at
`Hc` on its flags, and every turned end agrees below `p` with the turned input of `ω ∘ A` with a
coarse input `l'` for `ω* ∘ A*`.  Then the ends have the strip shape over `ω ∘ R` below `p`
(`Strip.strip_formula_unitU`, `Strip.strip_formula_turned`).  The identification of the ends with
the composites `ω ∘ A` is the hypothesis `hF`, `hT`: the chart of each component of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`StripEnds` from the charts of the components of the source.** -/
theorem stripEnds_of_charts {ω : MarkedInner} {R : Diagram} {N s₀ t₀ s₁ t₁ : ℕ}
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
      ∃ (A : Diagram) (m : ℕ), IsConnectedSkew A ∧ span A = m ∧ 1 ≤ m ∧ m ≤ N ∧
        (∀ n, n < p → coeff n UL = coeff n (diagU (ω.compose A))) ∧
        ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
            LambdaField,
          IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
            (Finset.univ.image (Prof.properCol (cellProfile A).2))
            (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (hT : ∀ UR : LambdaField⟦X⟧, EndTurned S.O₁ UR →
      ∃ (A : Diagram) (m : ℕ) (l' : LambdaField⟦X⟧), IsConnectedSkew A ∧ span A = m ∧ 1 ≤ m ∧
        m ≤ N ∧
        (∀ n, n < p → coeff n UR =
          coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
            jtSeries)) ∧
        coeff 0 l' = 1 ∧ (∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0) ∧
        (∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)) :
    S.StripEnds (ω.compose R) := by
  have hp0 : 0 < p := S.hp
  refine ⟨hω.isConnectedSkew_compose hR, fun UL UR hUL hUR => ?_⟩
  obtain ⟨A, m, hA, hspA, hm1, hmN, hUA, Lc, hLc⟩ := hF UL hUL
  obtain ⟨A', m', l', hA', hspA', hm1', hmN', hUA', hl0', hlY', hlX'⟩ := hT UR hUR
  obtain ⟨hl0, -, -⟩ := unitU_flags (cellProfile A).2 hLc
  have e1 := strip_formula_unitU hω hp hf hph hA hR hspA hspR hmN hRrow hσ hHc hLc
  have e2 := strip_formula_turned hω hp hf hph' hA' hR hspA' hspR hmN' hRrow hσ' hHc' hl0' hlY'
    hlX'
  have hpm : p ≤ m * p := Nat.le_mul_of_pos_left p hm1
  have hpm' : p ≤ m' * p := Nat.le_mul_of_pos_left p hm1'
  exact ⟨_, l', hl0, hl0',
    fun k hk => (hUA k hk).trans (e1 k (lt_of_lt_of_le hk hpm)),
    fun k hk => (hUA' k hk).trans (e2 k (lt_of_lt_of_le hk hpm'))⟩

end Setting

end SkewRestorationClock.Windows
