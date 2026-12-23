-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMul
import SkewRibbonRecognition.Cofaces.OrdinaryPairSign
import SkewRibbonRecognition.Cofaces.OrdinaryLandingFacts
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Completion.LineDeckRotData

/-!
# The active entry is minus the pair constant, at a landing of a branch with the current equality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: at a landing of a
branch context with the current equality `CurrentEq L`, the wave currents and the whole data of the
landing are produced from the original mark (`originalMark_of_branch`,
`emptyBaselineHyp_of_current`, `exists_first_grade`, `landingWaveCurrents_of_first`), and the
active entry `A_{pg}` of the first matrix equals `-σ'`.

* `firstMatrix_active_eq_neg_sigma_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem firstMatrix_active_mul_cf_branch (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (jk jk' : Fin (cellProfile L.μ.E).1) (σ' : ℚ)
    (hjk : properCols (cellProfile L.μ.E).2 jk = g.val)
    (hjk' : properCols (cellProfile L.μ.E).2.rotate jk' =
      (cellProfile L.μ.E).2.xi 0 - (p.val - L.δ))
    (hpair : cofaceG (cellProfile L.μ.E).2.rotate jk' = (σ' : FractionRing Lambda) *
      cofaceG (cellProfile L.μ.E).2 jk)
    :
    ∃ q : ℚ, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (q : CoordField (LandingCoords L)) ∧
      (q : FractionRing Lambda) * cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) =
        -(σ' : FractionRing Lambda) * gfullK hΛ (cellProfile L.μ.E).2 t := by
  classical
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, hrat'⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  have hw : 0 ≤ L.μ.width := by positivity
  have hp : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hs1', -⟩ := ordWords L.legal hW hc hph
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_index L hW p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hZ : OrdinaryInterceptZero L s t σ p := by
    unfold OrdinaryInterceptZero
    exact ordinaryInterceptZero_of_whole hw σ d hm hM hA1 p (hsh.1 p) hp
  have hunique : ∀ g' : OutsideG L.μ.E L.μ.width, g' ≠ g →
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g') = 0 := by
    intro g' hg'
    by_contra hne'
    have l1 := hline
    have l2 := ordinary_landing_PG_line Hb.o hc hph' μ hμ hfirst hcur σ p g' hne'
    apply hg'
    apply Subtype.ext
    have a1 := (ordinary_active_index L hW p g').2.2.2.2
    obtain ⟨-, -, -, hv1, -⟩ := ordinary_active_index L hW p g
    obtain ⟨-, -, -, hv2, -⟩ := ordinary_active_index L hW p g'
    have : (0 : ℤ) ≤ L.μ.width := by positivity
    have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
    have e2 : ((g'.val.toNat : ℕ) : ℤ) = g'.val := Int.toNat_of_nonneg (by omega)
    omega
  exact firstMatrix_active_mul_cf hc hW hph σ p g hb1 hb2 hxX hsh
    (fun g => by
      obtain ⟨q, hq⟩ := hrat' p g σ
      exact ⟨q, hq⟩) hZ hunique jk jk' σ' hjk hjk' hpair

end SkewRibbonRecognition
