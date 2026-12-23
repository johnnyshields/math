-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign4.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign4.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign4.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepSign3
import SkewRibbonRecognition.Cofaces.OrdinaryInterceptDischarge
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranch

/-!
# The active entry at an empty finer is minus the pair constant, at a landing of a branch

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: the
active entry `A_{pg}` of the first matrix of an empty landing with the current equality is `-σ'`,
where `cofaceG J* = σ' cofaceG J` at the pair.

* `empty_active_eq_neg_sigma_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem empty_active_eq_neg_sigma_branch (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W = ∅) (hc : L.μ.case = .a) (hs : s = 0) (ht : t = 0)
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb2 : p.val - L.δ < L.μ.period) (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (jk jk' : Fin (cellProfile L.μ.E).1) (σ' : ℚ)
    (hjk : properCols (cellProfile L.μ.E).2 jk = g.val)
    (hjk' : properCols (cellProfile L.μ.E).2.rotate jk' =
      (cellProfile L.μ.E).2.xi 0 - (p.val - L.δ))
    (hpair : cofaceG (cellProfile L.μ.E).2.rotate jk' = (σ' : FractionRing Lambda) *
      cofaceG (cellProfile L.μ.E).2 jk) :
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = ((-σ' : ℚ) : CoordField (LandingCoords L)) := by
  classical
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := by subst hs ht; exact emptyPhases (L := L) hW
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, hrat'⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  have hw : 0 ≤ L.μ.width := by positivity
  have hw0 := emptyWidth (L := L) hW
  have hb1 : (L.μ.width : ℤ) < p.val - L.δ := by
    have := betaX_pos hxX
    omega
  have hp : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := empty_active_index hW p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hZ : OrdinaryInterceptZero L s t σ p := by
    unfold OrdinaryInterceptZero
    exact ordinaryInterceptZero_of_whole hw σ d hm hM hA1 p (hsh.1 p) hp
  have hunique := empty_unique_branch hb hcurE hW hc hs ht σ p g hline
  obtain ⟨q, hq, hqeq⟩ := empty_active_mul_core (s := (s : ℤ)) (t := (t : ℤ)) hc hph' hW
    (by simpa using hs) (by simpa using ht) σ p g hb1 hb2 hxX hsh
    (fun g => by
      obtain ⟨q, hq⟩ := hrat' p g σ
      exact ⟨q, hq⟩) hZ hunique jk jk' σ' hjk hjk' hpair
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hsp := emptySpan (L := L) hc hW
  have hN : (cellProfile L.μ.E).2.xi 0 = L.μ.period := by
    rw [← span_eq_xi_zero hJ]; exact hsp
  have hcf : cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + (s : ℤ)) = 1 := by
    rw [show L.μ.period + (s : ℤ) = (cellProfile L.μ.E).2.xi 0 by rw [hN, hs]; simp, cfK_xi_zero]
  rw [hcf, show (t : ℤ) = 0 by simpa using ht, gfullK_zero, mul_one, mul_one] at hqeq
  have hq' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) =
      (q : CoordField (LandingCoords L)) := hq
  rw [hq']
  congr 1
  have : (q : FractionRing Lambda) = ((-σ' : ℚ) : FractionRing Lambda) := by
    rw [hqeq]; push_cast; ring
  exact_mod_cast this

end SkewRibbonRecognition
