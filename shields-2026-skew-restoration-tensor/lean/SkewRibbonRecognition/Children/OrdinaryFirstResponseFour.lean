-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseFour.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseFour.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseFour.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryPSideProof
import SkewRibbonRecognition.Cofaces.OrdinaryPairAssemble
import SkewRibbonRecognition.Cofaces.ActiveProducers

/-!
# `OrdinaryFirstResponse` from four named statements

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:coface-data`,
`ph:ordinary-pair`.  At an ordinary landing with the current equality and the pure `PG` shape, an
active entry `A_{pg}` of the first matrix has a *private numerator and available denominator*
(`PrivateIn`) when `v < p - δ < r` and `v < g - δ`.  The first response is derived from:

* `OrdinaryActiveWeight`: an active entry has `s + t = v`;
* `OrdinaryClockFree`: at an active entry, `F_0` at the denominator input has no clock dependence;
* `OrdinaryGTarget`: at a `PrivateIn` active entry, `g - δ ∉ Y_J` and `g - δ < r`;
* `OrdinaryTerminalPair`: at an active entry that is not `PrivateIn`, the pair data
  `OrdinaryPairRat` with the terminal clause.

together with `Ψ` (`OrdinaryMarkCofactorEq`).

* `OrdinaryFirstResponseCur`, `ordinaryFirstResponseCur_of_four`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- An active entry with a private numerator row and an available denominator input. -/
def PrivateIn (L : LandingData) (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width) :
    Prop :=
  (L.μ.width : ℤ) < p.val - L.δ ∧ p.val - L.δ < L.μ.period ∧ (L.μ.width : ℤ) < g.val - L.δ

/-- **`ph:ordinary-pair`: an active entry has `s + t = v`.** -/
def OrdinaryActiveWeight : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    (s : ℤ) + t = L.μ.width

/-- **`ph:intercept-exclusion`, denominator side: `F_0` at an active denominator input is
independent of the clock.** -/
def OrdinaryClockFree : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0 →
    (L.μ.width : ℤ) < g.val - L.δ →
    partialField (clockCoord L s) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inr g)) = 0

/-- **`ph:coface-data`: the denominator target of a private active entry is a missing column
below `r`.** -/
def OrdinaryGTarget : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    PrivateIn L p g → g.val - L.δ ∉ Comparison.betaY L.μ.E ∧ g.val - L.δ < L.μ.period

/-- **`ph:ordinary-pair` at the remaining active entries** (terminal numerator, terminal
denominator, or a denominator target at or below `v`): the pair data, with the terminal clause. -/
def OrdinaryTerminalPair : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    ¬ PrivateIn L p g →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      OrdinaryPairRat L.μ s t L.δ jk jk' i ∧ (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- `OrdinaryFirstResponse` at landings with the current equality and the pure `PG` shape. -/
def OrdinaryFirstResponseCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → (∀ s t : ℤ, L.μ.IsPhases s t → ∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1)
      (i : ℤ), L.μ.IsPhases s t ∧ OrdinaryPairRat L.μ s t L.δ jk jk' i ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

theorem ordinaryFirstResponseCur_of_four (hΨ : OrdinaryMarkCofactorEq)
    (hW : OrdinaryActiveWeight) (hC : OrdinaryClockFree) (hG : OrdinaryGTarget)
    (hT : OrdinaryTerminalPair) : OrdinaryFirstResponseCur := by
  classical
  intro n F H χ ψ L hb hcur hsh hWn hca hact
  obtain ⟨s0, t0, hph0, hact⟩ := hact
  have hmix : ¬ L.μ.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  have hph : L.μ.IsPhases s0 t0 := by
    rcases hph0 with ⟨hW0, -, -⟩ | ⟨-, h⟩
    · exact absurd hW0 (Finset.nonempty_iff_ne_empty.mp hWn)
    · exact h
  rw [if_neg hmix] at hact
  obtain ⟨σ, p, g, hne⟩ := hact
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hWn hca hph
  lift s0 to ℕ using (by omega)
  lift t0 to ℕ using ht0
  simp only [Int.toNat_natCast] at hne hsh
  have hshape : ∀ σ, OrdinaryShape L s0 t0 σ := fun σ => by
    simpa using hsh _ _ hph σ
  by_cases hPin : PrivateIn L p g
  · have hsum := hW n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne
    obtain ⟨hgY, hgr⟩ := hG n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hPin
    obtain ⟨hb1, hb2, hg1⟩ := hPin
    have hph' : L.μ.HasPhases (s0 : ℤ) (t0 : ℤ) := Or.inr ⟨hWn, hph⟩
    have hline := active_line_branchH hb hcur hca hph' σ p g hne
    have hxX := active_target_memH hca hph' σ p g hb1 hb2 hne
    obtain ⟨q, hq, hq0, jk, jk', hjk, hjk', hGrel⟩ :=
      ordinary_active_G_relation hb hcur hWn hca hph hΨ σ (hshape σ) p g hb1 hb2 hsum hne
    obtain ⟨hPX, hPrel⟩ := ordinary_active_P_relation hb hcur hWn hca hph hΨ σ (hshape σ) p g hg1
      hsum (fun hp' => hC n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hp' hg1) q hq hq0
    have hε : ((L.μ.width : ℤ) - s0 - t0) = 0 := by omega
    obtain ⟨jk2, jk2', hrat⟩ := ordinaryPairRat_of_active (L := L) (s := s0) (t := t0) hWn p g hb2
      hline hxX hgY hgr (fun jk1 jk1' h1 h2 => by
        have e1 : jk1 = jk := (properCols_strictAnti _).injective (h1.trans hjk.symm)
        have e2 : jk1' = jk' := (properCols_strictAnti _).injective (h2.trans hjk'.symm)
        subst e1; subst e2
        refine ⟨-q, hGrel, ?_⟩
        rw [hε, add_zero]; exact_mod_cast hPrel)
    refine ⟨s0, t0, jk2, jk2', p.val, hph, hrat, fun hter => ?_⟩
    unfold TerminalPair at hter
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwt⟩ := hrat
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1; omega)
    have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1; omega)
    have hl2 : p.val + g.val = s0 + L.μ.period + L.δ + t0 := by
      rw [hrz, hpz, hgz] at hline; omega
    rw [hε] at hwt
    simp only [sub_zero] at hwt
    rcases hter with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · obtain ⟨jk, jk', i, hrat, hter⟩ := hT n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hPin
    exact ⟨s0, t0, jk, jk', i, hph, hrat, hter⟩

end SkewRibbonRecognition
