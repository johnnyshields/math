/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinIdent.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinCharts

/-!
# The occurrence boards of the source as boards of composites

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "the source has a proper chart on that component".

`ChartOf ω R N Hc Hc' B` says that the profile `B = ⟨n, Q⟩` is the profile of a composite
`ω ∘ A`, `A` a connected outer of span `m`, `1 ≤ m ≤ N`, together with the coarse data of the strip
formulas: a padded inverse `Lc` of the proper square of `A` at `Hc`, and a coarse input `l'` of the
turned board.  `Setting.stripEnds_of_chart_idents` derives `StripEnds` from `ChartOf` for the
profile `P₁` of the source and for the component profile of each of its occurrences: the ends of
the source are `diagU (ω ∘ A)` and its turned input by `diagU_of_cellProfile` and
`childBoard_unitU`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

theorem diagU_of_cellProfile {B : Diagram} {n : ℕ} {Q : Profile n}
    (h : cellProfile B = ⟨n, Q⟩) :
    diagU B = unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries := by
  unfold diagU
  generalize cellProfile B = X at h ⊢
  obtain ⟨a, Qa⟩ := X
  cases h
  rfl

theorem turnedU_of_cellProfile {B : Diagram} {n : ℕ} {Q : Profile n}
    (h : cellProfile B = ⟨n, Q⟩) :
    unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries =
      unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries := by
  unfold bdL
  generalize cellProfile B = X at h ⊢
  obtain ⟨a, Qa⟩ := X
  cases h
  rfl

/-- **The profile `B` is that of a composite `ω ∘ A` with the coarse data of the strip formulas.** -/
def ChartOf (ω : MarkedInner) (R : Diagram) (N : ℕ) (Hc Hc' : LambdaField⟦X⟧)
    (B : (n : ℕ) × Profile n) : Prop :=
  ∃ (A : Diagram) (m : ℕ), IsConnectedSkew A ∧ span A = m ∧ 1 ≤ m ∧ m ≤ N ∧
    cellProfile (ω.compose A) = B ∧
    (∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2))) ∧
    ∃ l' : LambdaField⟦X⟧, coeff 0 l' = 1 ∧
      (∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0) ∧
      (∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`StripEnds` from the charts of the source and of its occurrences.** -/
theorem stripEnds_of_chart_idents {ω : MarkedInner} {R : Diagram} {N s₀ t₀ s₁ t₁ : ℕ}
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
    (hPar : ChartOf ω R N Hc Hc' ⟨n₁, P₁⟩)
    (hCh : ∀ k (hk : k < S.O₁.r),
      ChartOf ω R N Hc Hc' ⟨_, compProfile (S.O₁.flags.comp k hk)⟩) :
    S.StripEnds (ω.compose R) := by
  refine S.stripEnds_of_charts hω hp hf hR hspR hRrow hph hph' hσ hHc hσ' hHc' ?_ ?_
  · intro UL hUL
    rcases hUL with rfl | ⟨k, hk, LY, CY, IY, hY, rfl⟩
    · obtain ⟨A, m, hA, hspA, hm1, hmN, hcp, ⟨Lc, hLc⟩, -⟩ := hPar
      exact ⟨A, m, hA, hspA, hm1, hmN, fun n _ => by rw [diagU_of_cellProfile hcp], Lc, hLc⟩
    · obtain ⟨A, m, hA, hspA, hm1, hmN, hcp, ⟨Lc, hLc⟩, -⟩ := hCh k hk
      refine ⟨A, m, hA, hspA, hm1, hmN, fun n _ => ?_, Lc, hLc⟩
      rw [(childBoard_unitU S.O₁ hk hY).1, diagU_of_cellProfile hcp]
  · intro UR hUR
    rcases hUR with rfl | ⟨k, hk, LY, CY, IY, hY, rfl⟩
    · obtain ⟨A, m, hA, hspA, hm1, hmN, hcp, -, l', hl0, hlY, hlX⟩ := hPar
      exact ⟨A, m, l', hA, hspA, hm1, hmN, fun n _ => by rw [turnedU_of_cellProfile hcp], hl0,
        hlY, hlX⟩
    · obtain ⟨A, m, hA, hspA, hm1, hmN, hcp, -, l', hl0, hlY, hlX⟩ := hCh k hk
      refine ⟨A, m, l', hA, hspA, hm1, hmN, fun n _ => ?_, hl0, hlY, hlX⟩
      rw [(childBoard_unitU S.O₁ hk hY).2, turnedU_of_cellProfile hcp,
        Domino.unitU_rotate (compProfile (S.O₁.flags.comp k hk))]

end Setting

end SkewRestorationClock.Windows
