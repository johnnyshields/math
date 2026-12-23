-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryReadersS.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryReadersS.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryReadersS.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedColumnLinkFinal
import SkewRibbonRecognition.Completion.AssemblyProved
import SkewRibbonRecognition.Completion.ZeroReaderProofs

/-!
# The ordinary readers without the protected row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`.  The row reader of
`OrdinaryZeroReadersCore` is false at the returned row: at the available input `i = r + s + δ` the
response is the constant `-1` (`landingF₁_protected_row`), so a zero first matrix cannot force
`i - δ = r + s` out of `X_J`.  (An exact instance with `(r, v, s, t) = (4, 2, 1, 1)`, `w = 3`,
`X_J = {6, 5, 3, 2}`, `Y_J = {4, 3, 1, 0}`, `δ = -1`: `scripts/check_ordinary_readers.py`.)  The
reader of the paper concerns the nonreturned rows, `OrdinaryRowReaderS`, and that is what the
consumer `ordinary_closures_of_zero_matrix_S` takes.

* `OrdinaryLinkS`, `OrdinaryZeroReadersCoreS`: the statements with `OrdinaryRowReaderS`.
* `ordinaryZeroResponse_of_readersS`: the consumer chain closes on the weaker reader.
* `recognition_of_remaining_S`: `thm:recognition` from `OrdinaryZeroReadersCoreS` in place of
  `OrdinaryZeroReadersCore`, all other inputs as in `recognition_of_remaining`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-zero`, the ordinary link, with the row reader off the returned row.** -/
def OrdinaryLinkS : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
    (∀ σ : Fin (landingRows L).card,
      ∀ i, OutsideConstant L s.toNat t.toNat σ i) →
    OrdinaryRowReaderS L.μ.E L.μ.width L.μ.period.toNat s.toNat L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width t.toNat L.δ

/-- **`ph:ordinary-zero`, the readers at the landing, with the row reader off the returned row.** -/
def OrdinaryZeroReadersCoreS : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → ¬ landingAct L →
    OrdinaryRowReaderS L.μ.E L.μ.width L.μ.period.toNat s.toNat L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width t.toNat L.δ

/-- The response identities at a landing with the ordinary link of `OrdinaryLinkS`. -/
structure LandingFirstResponseIdentitiesS : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ
  ordinaryLink : OrdinaryLinkS
  emptyLink : EmptyLink

theorem not_isMixed_of_case_a' {c : AttachCase} (h : c = .a) : ¬ c.IsMixed := by
  rw [h]; simp [AttachCase.IsMixed]

/-- The readers at an ordinary landing from the ordinary shape and link. -/
theorem ordinaryZeroReadersCoreS_of (h : LandingFirstResponseIdentitiesS) :
    OrdinaryZeroReadersCoreS := by
  intro n F H χ ψ L s t hc hW hca hph hact
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  refine h.ordinaryLink n F H χ ψ L hc hW hca s t hph ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.ordinaryShape n F H χ ψ L hc hW hca s t hph σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨s, t, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a' hca)]
  exact ⟨σ, j, k, hne⟩

/-- **`OrdinaryZeroResponse landingAct`**, from the readers off the returned row. -/
theorem ordinaryZeroResponse_of_readersS (h : OrdinaryZeroReadersCoreS) :
    OrdinaryZeroResponse landingAct := by
  intro n F H χ ψ L s t hctx hW hca hph
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨hR, hC⟩ := h n F H χ ψ L s t hctx hW hca hph hact
  have hM := mates_of_ctx hctx
  have hM2 : 2 ≤ span L.V := by have := L.span_ge; omega
  obtain ⟨cB, cC⟩ := ordinary_closures_of_zero_matrix_S L.legal hW hca hph L.connV hM2 L.w_lt
    L.w_ne hM hR hC
  have hr0 : 0 < L.μ.period.toNat := by have := L.legal.period_pos; omega
  exact nativeShift_of_closed L s t cB cC
    (fun x hx => by
      unfold nativeRowSet at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
        have := hl.width_lt_period; have := hph.2.1
        have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
          Int.toNat_of_nonneg L.legal.period_pos.le
        unfold MarkedInner.widthZ at *; omega
      · exact Finset.mem_range.1 (Finset.mem_filter.1 hx).1)
    (fun x hx => by
      unfold nativeColSet at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hr0
      · exact Finset.mem_range.1 (Finset.mem_filter.1 hx).1)

/-- **`thm:recognition`**, with the ordinary readers off the returned row.  The other thirteen
inputs are those of `recognition_of_remaining`. -/
theorem recognition_of_remaining_S
    (hOR : OrdinaryZeroReadersCoreS) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) :
    Recognition :=
  recognition_of_inputs_act periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved))
    (ordinaryZeroResponse_of_readersS hOR)
    (emptyZeroResponse_of_readers (emptyZeroReaders_of_core hER))
    (ordinaryActiveExit_of_pairs (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF) hEA
      (ordinaryZeroResponse_of_readersS hOR)
      (selfInner_of_coarse (selfInnerCoarse_of_three hSA hPS hSR)))
    (selfInnerCoarse_of_three hSA hPS hSR) (mixedEmptyCore_of_reader mixedEmptyReader_proved)
    (mixedZeroResponse_of_readers (mixedZeroReaders_of_core hMR))
    (mixedActiveExit_of_pairs (mixedActivePairs_of_firstResponse hMF) hMC)

end SkewRibbonRecognition
