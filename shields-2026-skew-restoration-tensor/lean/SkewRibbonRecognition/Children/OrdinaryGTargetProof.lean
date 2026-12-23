-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryGTargetProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryGTargetProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryGTargetProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryFirstResponseFour
import SkewRibbonRecognition.Cofaces.ThetaZeroColumn

/-!
# The denominator target of a private active ordinary entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`: at an
active entry with `s + t = v` and a private numerator row, `g - δ < r` by the weight line, and
`g - δ ∉ Y_J`: otherwise the first response at the denominator input is the theta point at a
proper column, which vanishes for every alphabet, so `A_{gp} = 0` and by skew symmetry
`A_{pg} = 0`.

* `ordinary_G_target`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

theorem ordinary_G_target {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0)
    (hPin : PrivateIn L p g) (hsum : (s : ℤ) + t = L.μ.width) :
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

/-- `OrdinaryGTarget` follows from `OrdinaryActiveWeight`. -/
theorem ordinaryGTarget_of_weight (hW : OrdinaryActiveWeight) : OrdinaryGTarget := by
  intro n F H χ ψ L hb hcur hWn hca s t hph hsh σ p g hne hPin
  exact ordinary_G_target hb hcur hWn hca hph σ (hsh σ) p g hne hPin
    (hW n F H χ ψ L hb hcur hWn hca s t hph hsh σ p g hne)

/-- **`OrdinaryFirstResponse` from three named statements.** -/
theorem ordinaryFirstResponseCur_of_three (hΨ : OrdinaryMarkCofactorEq)
    (hW : OrdinaryActiveWeight) (hC : OrdinaryClockFree) (hT : OrdinaryTerminalPair) :
    OrdinaryFirstResponseCur :=
  ordinaryFirstResponseCur_of_four hΨ hW hC (ordinaryGTarget_of_weight hW) hT

end SkewRibbonRecognition
