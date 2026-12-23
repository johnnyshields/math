-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfInnerNF.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfInnerNF.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfInnerNF.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInnerSplit

/-!
# `rt:self-inner` inside the branch where the prescribed fiber fails

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`: the lemma concludes that the
original whole mate lies in the prescribed fiber, so its proof takes place under `¬ MainFiber H χ`
(`SelfInner` concludes `MainFiber H χ`, and `by_contra` supplies the negation).  The activation of
`rt:self-inner` ("the two complete global contractions are earned afresh in the horizontal finer
field") is therefore needed only under that negation.

* `SelfInnerActivationBr`: `SelfInnerActivation` with the extra hypothesis `¬ MainFiber H χ`.
* `SelfInnerCoarseNF`: `SelfInnerCoarse` with the same hypothesis.
* `selfInner_of_coarse_nf`: `SelfInner` from `SelfInnerCoarseNF`.
* `selfInnerCoarse_of_split_nf`: `SelfInnerCoarseNF` from `SelfInnerActivationBr`, the principal
  reader, the reader case and the endpoint recovery.  The vertical (b) case transports `¬ MainFiber`
  through the whole antitransposition (`mainFiber_of_atChart`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:activation` reapplied on the self-rotational finer, in the branch where the fiber fails.** -/
def SelfInnerActivationBr : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → Reflection L → (L.μ.W = ∅ ∨ L.μ.case = .a) →
      diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q

/-- `SelfInnerCoarse` in the branch where the prescribed fiber fails. -/
def SelfInnerCoarseNF : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → Reflection L →
    (∃ t, L.V' = translate t L.V) ∨ (∃ t, L.V' = translate t (SkewGluing.rotate L.V)) ∨
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf L.E ∧ χ'.score < (⟨L.V, L.μ⟩ : Chart).score

/-- **`rt:self-inner`** from its scalar calculation in the failing branch. -/
theorem selfInner_of_coarse_nf (hC : SelfInnerCoarseNF) : SelfInner := by
  intro n F H χ ψ L hctx hR
  by_contra hmf
  rcases hC n F H χ ψ L hctx hmf hR with ⟨t, ht⟩ | hrot | ⟨χ', h1, h2, h3⟩
  · exact L.ne t ht
  · exact hmf (mainFiber_of_rotated_coarse hctx hR hrot)
  · exact (not_le.mpr h3) (L.minimal.2.2 χ' h1 h2)

/-- `SelfInnerCoarseNF` at an empty or horizontal positive finer. -/
theorem selfInnerCoarse_horizontal_nf (hA : SelfInnerActivationBr) (hP : PrincipalStar)
    (hX : SelfInnerReader) (hR : EndpointProductRecovery) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hRef : Reflection L)
    (hca : L.μ.W = ∅ ∨ L.μ.case = .a) :
    (∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V) := by
  have hG := hA n F H χ ψ L hc hmf hRef hca
  have hne := L.w_ne
  by_cases hW : L.μ.W = ∅
  · by_cases hN : SelfInnerNoReader L
    · exact absurd hN (not_selfInnerNoReader hc hca)
    · exact hR _ _ L.connV L.connV' L.span_eq (hX L hRef (Or.inl hW) hG hN)
  · have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hcaA : L.μ.case = .a := hca.resolve_left hW
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hP L hWn hcaA hlt hG
    · by_cases hN : SelfInnerNoReader L
      · exact absurd hN (not_selfInnerNoReader hc hca)
      · exact hR _ _ L.connV L.connV' L.span_eq (hX L hRef (Or.inr ⟨hcaA, hgt⟩) hG hN)

/-- **`SelfInnerCoarseNF`**, from the activation on the self-rotational finer (in the failing
branch), `rt:principal-star`, the reader case of `rt:self-inner` and `rt:endpoint-product`. -/
theorem selfInnerCoarse_of_split_nf (hA : SelfInnerActivationBr) (hP : PrincipalStar)
    (hX : SelfInnerReader) (hR : EndpointProductRecovery) : SelfInnerCoarseNF := by
  intro n F H χ ψ L hc hmf hRef
  have hnm := not_mixed_of_reflection hRef
  have lift : ((∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V)) →
      (∃ t, L.V' = translate t L.V) ∨ (∃ t, L.V' = translate t (SkewGluing.rotate L.V)) ∨
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf L.E ∧
          χ'.score < (⟨L.V, L.μ⟩ : Chart).score := by
    rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hW : L.μ.W = ∅
  · exact lift (selfInnerCoarse_horizontal_nf hA hP hX hR hc hmf hRef (Or.inl hW))
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  cases hcase : L.μ.case with
  | a => exact lift (selfInnerCoarse_horizontal_nf hA hP hX hR hc hmf hRef (Or.inr hcase))
  | b =>
    apply lift
    have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWn⟩
    have hRa : Reflection (L.anti hWn) := by
      change L.μ.anti.rotate.EquivTranslate L.μ.anti
      refine rotate_equivTranslate_of_anti (anti_isLegalNonempty hl) ?_ ?_
      · rw [MarkedInner.anti_case, AttachCase.isMixed_anti]; exact hnm
      · rw [MarkedInner.anti_anti]; exact hRef
    have hca : (L.anti hWn).μ.W = ∅ ∨ (L.anti hWn).μ.case = .a := by
      right; change L.μ.case.anti = .a; rw [hcase]; rfl
    have hmf' : ¬ MainFiber (antitranspose H) (atChart χ) := fun h =>
      hmf (mainFiber_of_atChart hc.1.properF h)
    have := selfInnerCoarse_horizontal_nf hA hP hX hR (branchCtx_at hc hWn) hmf' hRa hca
    exact this
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hnm
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hnm

end SkewRibbonRecognition
