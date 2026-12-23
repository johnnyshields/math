-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryFirstResponseMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryFirstResponseFour
import SkewRibbonRecognition.Children.OrdinaryGTargetProof
import SkewRibbonRecognition.Children.OrdinaryPSideMarked
import SkewRibbonRecognition.Cofaces.OrdinaryPairMarked

/-!
# `OrdinaryFirstResponse` with the mark-factor ratio, without `Ψ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:ordinary-pair`.
The first response at an ordinary landing gives `OrdinaryPairMarked` at any phases, from the
marked `G` and `P` relations; the equality of the two normalizers `Ψ` and the weight `s + t = v` are
not used.  The weight enters only as the bound `g - δ < r` at a private-numerator entry, which is
`s + t < p` (`OrdinaryActiveBound`).

* `ordinary_G_target_lt`, `OrdinaryActiveBound`, `OrdinaryTerminalPairMarked`,
  `OrdinaryFirstResponseMarked`, `ordinaryFirstResponseMarked_of_three`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

theorem ordinary_G_target_lt {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0)
    (hPin : PrivateIn L p g) (hlt : (s : ℤ) + t < p.val) :
    g.val - L.δ ∉ Comparison.betaY L.μ.E ∧ g.val - L.δ < L.μ.period := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  obtain ⟨hb1, hb2, hg1⟩ := hPin
  have hline := active_line_branchH hb hcur hca hph' σ p g hne
  obtain ⟨hr1, -⟩ := period_span hl
  obtain ⟨hp0, -, -, hvp, -⟩ := ordinary_active_index L hW p g
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1; omega)
  have hline' : p.val + g.val = s + L.μ.period + L.δ + t := by
    rw [hrz, hpz, hgz] at hline; omega
  refine ⟨fun hY => ?_, by omega⟩
  obtain ⟨m, hm⟩ := Endpoints.mem_betaY_iff.mp hY
  have hmne : m ≠ Fin.last _ := by
    rintro rfl
    rw [Profile.zeta_last] at hm
    omega
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hmne
  have hTh := ordThetaPoint_eq_zero_of_column (landingBaseAlphabet L s t)
    (cellProfile L.μ.E).2 (by simpa using base_rotate_det_ne_zeroH (L := L) hca hph') j
  rw [hm] at hTh
  have hF := landingF₁_inr_closedH (L := L) hca hph' σ g hg1
  simp only [Int.toNat_natCast] at hF
  have hF0 : landingF₁ L s t σ (.inr g) = 0 := by
    rw [hF]
    have : ordThetaPoint (landingBaseAlphabet L s t) (cellProfile L.μ.E).2 (g.val - L.δ) =
        ∑ x ∈ Comparison.betaX L.μ.E, cfK (landingBaseAlphabet L s t) (cellProfile L.μ.E).2 x *
          landingBaseAlphabet L s t (x - (g.val - L.δ)) := rfl
    rw [← this, hTh, zero_div]
  have hgp : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inl p) = 0 := by
    unfold firstMatrix
    rw [hF0]
    exact map_zero _
  apply hne
  rw [hsh.2.2.1 (.inl p) (.inr g), hgp]; simp

/-- **Residual replacing `OrdinaryActiveWeight` here:** at an active private-numerator entry the
denominator target is below `r` exactly when `s + t < p`; `s + t = v` is one way for it to hold. -/
def OrdinaryActiveBound : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    PrivateIn L p g → (s : ℤ) + t < p.val

/-- `OrdinaryTerminalPair` with the mark-factor ratio. -/
def OrdinaryTerminalPairMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℕ, L.μ.IsPhases (s : ℤ) (t : ℤ) →
    (∀ σ, OrdinaryShape L s t σ) → ∀ σ (p : OutsideP L.μ.E L.μ.width)
      (g : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
    ¬ PrivateIn L p g →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      OrdinaryPairMarked L.μ s t L.δ jk jk' i ∧ (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- `OrdinaryFirstResponseCur` with the marked pair. -/
def OrdinaryFirstResponseMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → (∀ s t : ℤ, L.μ.IsPhases s t → ∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1)
      (i : ℤ), L.μ.IsPhases s t ∧ OrdinaryPairMarked L.μ s t L.δ jk jk' i ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

theorem ordinaryFirstResponseMarked_of_three (hB : OrdinaryActiveBound)
    (hC : OrdinaryClockFree) (hT : OrdinaryTerminalPairMarked) : OrdinaryFirstResponseMarked := by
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
  · have hsum := hB n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hPin
    obtain ⟨hgY, hgr⟩ := ordinary_G_target_lt hb hcur hWn hca hph σ (hshape σ) p g hne hPin hsum
    obtain ⟨hb1, hb2, hg1⟩ := hPin
    have hph' : L.μ.HasPhases (s0 : ℤ) (t0 : ℤ) := Or.inr ⟨hWn, hph⟩
    have hline := active_line_branchH hb hcur hca hph' σ p g hne
    have hxX := active_target_memH hca hph' σ p g hb1 hb2 hne
    obtain ⟨hr1, -⟩ := period_span L.legal
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1; omega)
    have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1; omega)
    have hl2 : p.val + g.val = s0 + L.μ.period + L.δ + t0 := by
      rw [hrz, hpz, hgz] at hline; omega
    have hp' : (L.μ.period.toNat : ℤ) + t0 - (g.val.toNat : ℤ) + L.δ ≠ 0 := by
      rw [hrz, hgz]; omega
    obtain ⟨q, hq, hq0, jk, jk', hjk, hjk', hGrel⟩ :=
      ordinary_active_G_relation_marked hb hcur hWn hca hph σ (hshape σ) p g hb1 hb2 hne
    obtain ⟨hPX, hPrel⟩ := ordinary_active_P_relation_marked hb hcur hWn hca hph σ (hshape σ) p g
      hg1 hp' (fun hp'' => hC n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hp'' hg1)
      q hq hq0
    obtain ⟨jk2, jk2', hrat⟩ := ordinaryPairMarked_of_active (L := L) (s := s0) (t := t0) hWn p g
      hb2 hline hxX hgY hgr (fun jk1 jk1' h1 h2 => by
        have e1 : jk1 = jk := (properCols_strictAnti _).injective (h1.trans hjk.symm)
        have e2 : jk1' = jk' := (properCols_strictAnti _).injective (h2.trans hjk'.symm)
        subst e1; subst e2
        exact ⟨-q, hGrel, hPrel⟩)
    refine ⟨s0, t0, jk2, jk2', p.val, hph, hrat, fun hter => ?_⟩
    unfold TerminalPair at hter
    have hrat' := hrat
    unfold OrdinaryPairMarked OrdinaryPairMarkedQ at hrat'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwt⟩ := hrat'
    rcases hter with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · obtain ⟨jk, jk', i, hrat, hter⟩ := hT n F H χ ψ L hb hcur hWn hca s0 t0 hph hshape σ p g hne hPin
    exact ⟨s0, t0, jk, jk', i, hph, hrat, hter⟩

end SkewRibbonRecognition
