-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationOwn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationOwn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationOwn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveRelationBranchH
import SkewRibbonRecognition.Cofaces.TwoCopyPairHelpers
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer

/-!
# The `G`-relation of an active ordinary entry, in the own-field normalization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: at a branch with the
current equality, an active entry `A_{pg} = q` at a private numerator row of an ordinary landing gives,
for any phases (`ε = v - s - t` arbitrary) and with no comparison of the two normalizers,
`G_{g+ε}(J*) / g_t* = -q G_g(J) / g_t`: each coframe is normalized by its own coordinate
(`gfullK` at the column `t`, `cfK` at the row `r + s`), the form in which the paper states
`G*'_{j+ε} = σ G'_j`.  The relation with a single normalizer is `ordinary_active_G_relation`, which
needs the equality of the two normalizers.

* `ordinary_active_G_relation_own`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

theorem ordinary_active_G_relation_own {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    ∃ q : ℚ, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) =
        (q : CoordField (LandingCoords L)) ∧ q ≠ 0 ∧
      ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1),
        properCols (cellProfile L.μ.E).2 jk = g.val ∧
        properCols (cellProfile L.μ.rotate.E).2 jk' = g.val + ((L.μ.width : ℤ) - s - t) ∧
        cofaceG (cellProfile L.μ.rotate.E).2 jk' * gfullK hΛ (cellProfile L.μ.E).2 t =
          ((-q : ℚ) : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk *
            cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  set P := (cellProfile L.μ.E).2 with hP
  have hN : (span L.μ.E : ℤ) = P.xi 0 := Comparison.span_eq_xi_zero hJ
  have hxX := active_target_memH hc hph' σ p g hb1 hb2 hne
  obtain ⟨q, hq, hrel⟩ := active_relation_branchH hb hcur hc hph' σ hsh p g hb1 hb2 hxX hne
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; exact hne (by rw [hq]; simp)
  have hline := active_line_branchH hb hcur hc hph' σ p g hne
  obtain ⟨hp0, -, -, hvp, jk, hjk, hvg⟩ := ordinary_active_index L hW p g
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hr1, -⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hline' : p.val + g.val = s + L.μ.period + L.δ + t := by
    rw [hrz, hpz, hgz] at hline; omega
  -- the columns
  obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hxX
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : P.xi 0 = p.val - L.δ := hm
    omega
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hm0
  have hjc : properCols P.rotate k.rev = P.xi 0 - (p.val - L.δ) := by
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hm]
  have hL : cfK hΛ P (p.val - L.δ) = cofaceG P.rotate k.rev := by
    rw [← hm, cfK_xi_succ, cofaceGK_hΛ_eq]
  have hGg : cofaceG P jk = gfullK hΛ P g.val := by
    rw [← hjk]; simp only [properCols]; rw [gfullK_castSucc, cofaceGK_hΛ_eq]
  obtain ⟨jk', hjk'1, hjk'2⟩ : ∃ jk' : Fin (cellProfile L.μ.rotate.E).1,
      properCols (cellProfile L.μ.rotate.E).2 jk' = properCols P.rotate k.rev ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' = cofaceG P.rotate k.rev := rot_col_bwd hJ k.rev
  refine ⟨q, hq, hq0, jk, jk', hjk, ?_, ?_⟩
  · rw [hjk'1, hjc]; omega
  · rw [hjk'2, ← hL, hGg]
    push_cast
    linear_combination (-1 : FractionRing Lambda) * hrel
end SkewRibbonRecognition
