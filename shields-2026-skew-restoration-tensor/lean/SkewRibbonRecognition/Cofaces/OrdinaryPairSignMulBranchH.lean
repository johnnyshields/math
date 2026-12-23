-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranchH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranchH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulBranchH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranch
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulH
import SkewRibbonRecognition.Cofaces.OrdWordsH

/-!
# The active entry against the left coframe, at a branch with phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`:
`firstMatrix_active_mul_cf_branch` for phases of either kind, the empty finer included.

* `ordinary_active_indexH`, `firstMatrix_active_mul_cf_branchH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The index facts of an active pair, from the legality of the mark alone. -/
theorem ordinary_active_indexH (L : LandingData) (p : OutsideP L.μ.E L.μ.width)
    (g : OutsideG L.μ.E L.μ.width) :
    0 < p.val ∧ (L.μ.width : ℤ) < p.val := by
  obtain ⟨hp, -⟩ := Finset.mem_filter.mp p.2
  rw [Finset.mem_Ioo] at hp
  have hw : (0 : ℤ) ≤ L.μ.width := by positivity
  omega

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem firstMatrix_active_mul_cf_branchH (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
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
  have hph' := hph
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, hrat'⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  have hw : 0 ≤ L.μ.width := by positivity
  have hp : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hs1', hsv', ht0', htv', -⟩ := ordWordsH L.legal hc hph
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_indexH L p g
    have hg0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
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
    have hv1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    have hv2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g'.2).1).1
    have : (0 : ℤ) ≤ L.μ.width := by positivity
    have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
    have e2 : ((g'.val.toNat : ℕ) : ℤ) = g'.val := Int.toNat_of_nonneg (by omega)
    omega
  exact firstMatrix_active_mul_cfH hc hph σ p g hb1 hb2 hxX hsh
    (fun g => by
      obtain ⟨q, hq⟩ := hrat' p g σ
      exact ⟨q, hq⟩) hZ hunique jk jk' σ' hjk hjk' hpair

end SkewRibbonRecognition
