-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryGRelationMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryGRelationOwn
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveStar
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveActual
import SkewRibbonRecognition.Cofaces.ActiveDichotomyMarked
import SkewRibbonRecognition.Completion.SelfEmptyInj

/-!
# The `G`-relation of an active ordinary entry with the mark-factor ratio

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the own-field relation
of `ordinary_active_G_relation_own` read through the mark solves `g_t = Γ / A_{s,0}(W)` and
`g_t* = Γ / A_{v,t}(W)` is `G*_{g+ε}(J*) = -q (A_{s,0}(W) / A_{v,t}(W)) G_g(J)`, a rational constant
times the ratio of two mark factors of ceiling at most the width.  This is the form consumed by
`ordinary_active_dichotomy_marked`.

* `markCofactor_data`, `ordinary_active_G_relation_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- **The two mark factors of an ordinary mark.**  `A_{s,0}(W)` and `A_{v,t}(W)` are nonzero and have
ceiling at most the width. -/
theorem markCofactor_data {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    markCofactor μ.W s 0 ≠ 0 ∧ markCofactor μ.W μ.width t ≠ 0 ∧
      markCofactor μ.W s 0 ∈ lowLetters μ.width ∧
      markCofactor μ.W μ.width t ∈ lowLetters μ.width := by
  obtain ⟨h1, -, -⟩ := ordinary_mark_solve hl hc hph hW
  obtain ⟨h2, -⟩ := ordinary_mark_solve_star hl hc hph hW
  have hWc := pivot_connected_W hl hc hph hW
  exact ⟨h1, h2, diagramAdj_mem hWc _ _, diagramAdj_mem hWc _ _⟩

theorem ordinary_active_G_relation_marked {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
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
        cofaceG (cellProfile L.μ.rotate.E).2 jk' = ((-q : ℚ) : FractionRing Lambda) *
          (algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s 0) /
            algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W L.μ.width t)) *
          cofaceG (cellProfile L.μ.E).2 jk := by
  obtain ⟨q, hq, hq0, jk, jk', hjk, hjk', hrel⟩ :=
    ordinary_active_G_relation_own hb hcur hW hc hph σ hsh p g hb1 hb2 hne
  refine ⟨q, hq, hq0, jk, jk', hjk, hjk', ?_⟩
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hm1, hm2, -, -⟩ := markCofactor_data hl hc hph hW
  obtain ⟨-, -, hgt, -⟩ := fine_point_ordinary (L := L) (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph
  rw [gfullK_eq_mixedGt hc hW hph, cfK_rs_eq_mixedGt_rotate hc hW hph] at hrel
  obtain ⟨-, hlow, -⟩ := ordinary_mark_solve hl hc hph hW
  obtain ⟨-, hup⟩ := ordinary_mark_solve_star hl hc hph hW
  rw [hup, hlow] at hrel
  unfold upperNormalizer lowerNormalizer at hrel
  have hφ1 : algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm1
  have hφ2 : algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W L.μ.width t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm2
  have hgt' := hgt
  rw [gfullK_eq_mixedGt hc hW hph, hlow] at hgt'
  unfold lowerNormalizer at hgt'
  have hΓ : algebraMap Lambda (FractionRing Lambda) (markGamma L.μ.W s t) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hgt'; exact hgt' rfl
  field_simp at hrel ⊢
  linear_combination hrel

end SkewRibbonRecognition
