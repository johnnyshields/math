-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveRelationBranchH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveRelationBranchH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveRelationBranchH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryActiveRelation
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranchH
import SkewRibbonRecognition.Cofaces.OrdinaryWaveSecondBranchH
import SkewRibbonRecognition.Cofaces.OrdinaryPairLine
import SkewRibbonRecognition.Cofaces.CfKDerivativeLanding
import SkewRibbonRecognition.Cofaces.OrdinaryPairTarget
import SkewRibbonRecognition.Cofaces.LandingF1OrdH
import SkewRibbonRecognition.Cofaces.LandingFirstOrdH

/-!
# An active entry at a branch: the weight line, the private target and the relation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`, for
phases of either kind (the empty finer included).  At a branch with the current equality, a nonzero
`PG` entry `A_{pg}` of a pure `PG` skew first matrix satisfies

* the weight line `p + g = s + r + δ + t` (`active_line_branchH`);
* `p - δ ∈ X_J` at a private row (`active_target_memH`);
* `A_{pg}` is a rational `q` with `-cf_{p-δ} g_t = q G_g cf_{r+s}` (`active_relation_branchH`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Target

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

theorem landingF₁_inl_ordinary_derivativeH (hmix : ¬ L.μ.case.IsMixed)
    (g : OutsideG L.μ.E L.μ.width) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    partialField (landingGC L g) (landingF₁ L s.toNat t.toNat σ (.inl p)) =
      if p.val - L.δ ∈ betaX L.μ.E then
        (cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
            (L.μ.period + s))⁻¹ ^ 2 *
          (-(cfKDer (landingBaseAlphabet L s.toNat t.toNat) (partialField (landingGC L g))
              (cellProfile L.μ.E).2 (p.val - L.δ)) *
            cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) +
            cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (p.val - L.δ) *
              cfKDer (landingBaseAlphabet L s.toNat t.toNat) (partialField (landingGC L g))
                (cellProfile L.μ.E).2 (L.μ.period + s))
      else 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  rw [landingF₁_inl_ordinaryH hc hph σ p hb1 hb2]
  split_ifs with hx
  · exact cfK_ratio_derivative _ _ _ (base_rotate_det_ne_zeroH hc hph) _ _
  · simp

end Target

section Target2

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
include hc hph

theorem active_target_memH
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    p.val - L.δ ∈ betaX L.μ.E := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  by_contra hn
  apply hne
  have h := landingF₁_inl_ordinary_derivativeH (s := (s : ℤ)) (t := (t : ℤ)) hc hph hmix g σ p hb1 hb2
  rw [if_neg hn] at h
  exact h

end Target2


section Branch

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem active_line_branchH (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t := by
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  exact ordinary_landing_PG_line Hb.o hc hph μ hμ hfirst hcur σ p g hne

theorem active_relation_branchH (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    ∃ q : ℚ, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L)) ∧
      -cfK hΛ (cellProfile L.μ.E).2 (p.val - L.δ) * gfullK hΛ (cellProfile L.μ.E).2 t =
        (q : FractionRing Lambda) * gfullK hΛ (cellProfile L.μ.E).2 g.val *
          cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hline := active_line_branchH hb hcurE hc hph σ p g hne
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  obtain ⟨hA1, hrat'⟩ := ordinary_landing_facts Hb.o hc hph μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  have hw : 0 ≤ L.μ.width := by positivity
  have hp : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hs1', hsv', ht0', htv', hv1', hvr', hsp', -⟩ := ordWordsH L.legal hc hph
    have hp0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1)
    obtain ⟨hr1, -⟩ := period_span L.legal
    have hg0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
    omega
  have hZ : OrdinaryInterceptZero L s t σ p := by
    unfold OrdinaryInterceptZero
    exact ordinaryInterceptZero_of_whole hw σ d hm hM hA1 p (hsh.1 p) hp
  have hunique := firstMatrix_unique_branchH hb hcurE hc hph σ p g hline
  simpa only [Int.toNat_natCast] using
    firstMatrix_active_relationH hc hph σ p g hb1 hb2 hxX hsh
      (fun g => by
        obtain ⟨q, hq⟩ := hrat' p g σ
        exact ⟨q, hq⟩) hZ hunique

end Branch

end SkewRibbonRecognition
