-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BranchesCur
import SkewRibbonRecognition.Completion.MixedShapeBranch
import SkewRibbonRecognition.Completion.RecognitionCombined
import SkewRibbonRecognition.Completion.LineDeckPPZero
import SkewRibbonRecognition.Cofaces.RecognitionLt
import SkewRibbonRecognition.Cofaces.MixedColumnLinkFinal

/-!
# `thm:recognition` with the current equality in the readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current`, `ph:ordinary-zero`,
`ph:finite-block`: the readers and the three zero responses with `CurrentEq L` as a premise, the
three finite-block shapes from the current equality (`LandingShapesCur`), and the combined
recognition reduction over `BranchesCur`.

* `LandingShapesCur`, the three `…Cur_of_core` response lemmas, `recognition_of_pairs_siLtCur`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- The three finite-block shapes at a landing of a branch context with the current equality. -/
structure LandingShapesCur : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ,
      L.μ.IsPhases s t → ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → CurrentEq L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → CurrentEq L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ,
      L.μ.IsPhases s t → ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ

/-- `ph:ordinary-zero`, the readers below `r` at the landing, with the current equality. -/
def OrdinaryZeroReadersCoreLtCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → ¬ landingAct L →
    OrdinaryRowReaderLt L.μ.E L.μ.width L.μ.period L.δ ∧
      OrdinaryColReaderLt L.μ.E L.μ.period L.μ.width t L.δ

/-- `ph:ordinary-zero`, the empty readers at the landing, with the current equality. -/
def EmptyZeroReadersCoreCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W = ∅ → ¬ landingAct L →
    OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width 0 L.δ

/-- `ph:zero-matrix`, the mixed readers at the landing, with the current equality. -/
def MixedZeroReadersCoreCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.case = .d → 0 < L.w → ¬ landingAct L →
    ∃ s t : ℤ, L.μ.IsPhases s t ∧
      (∃ (K : Type) (_ : Field K) (resp : ℤ → K),
        (∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) → resp x ≠ 0) ∧
        ∀ i : ℤ, (L.μ.width : ℤ) < i → i < (span L.μ.E : ℤ) → i ∉ betaX L.μ.E →
          i - L.δ < (span L.μ.E : ℤ) → resp (i - L.δ) = 0) ∧
      ∀ i ∈ betaY L.μ.E, (L.μ.width : ℤ) < i → (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - i →
        (span L.μ.E : ℤ) + L.δ - i < span L.μ.E →
        ZeroMatrixEquation (cellProfile L.μ.E).2 L.μ.width L.δ i

/-- The readers at an ordinary landing from the ordinary shape and link. -/
theorem ordinaryZeroReadersCoreLtCur_of (h : LandingShapesCur) :
    OrdinaryZeroReadersCoreLtCur := by
  intro n F H χ ψ L s t hc hcur hW hca hph hact
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  refine ordinaryLinkLt_proved n F H χ ψ L hc hW hca s t hph ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.ordinaryShape n F H χ ψ L hc hcur hW hca s t hph σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨s, t, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a_lt hca)]
  exact ⟨σ, j, k, hne⟩

/-- **`OrdinaryZeroResponse landingAct`**, from the readers off the returned row. -/
theorem ordinaryZeroResponseCur_of_readersLt (h : OrdinaryZeroReadersCoreLtCur) :
    OrdinaryZeroResponseCur landingAct := by
  intro n F H χ ψ L s t hctx hcur hW hca hph
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨hR, hC⟩ := h n F H χ ψ L s t hctx hcur hW hca hph hact
  have hM := mates_of_ctx hctx
  have hM2 : 2 ≤ span L.V := by have := L.span_ge; omega
  obtain ⟨cB, cC⟩ := ordinary_closures_of_zero_matrix_lt L.legal hW hca hph L.connV hM2 L.w_lt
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

theorem emptyZeroReadersCoreCur_of (h : LandingShapesCur) :
    EmptyZeroReadersCoreCur := by
  intro n F H χ ψ L hc hcur hW hact
  have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
  have hph' : L.μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  refine emptyLink_proved n F H χ ψ L hc hW ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.emptyShape n F H χ ψ L hc hcur hW σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨0, 0, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a_lt hca)]
  exact ⟨σ, j, k, hne⟩

/-- `EmptyZeroResponse`, from the readers at the landing. -/
theorem emptyZeroResponseCur_of_core (h : EmptyZeroReadersCoreCur) :
    EmptyZeroResponseCur landingAct := by
  intro n F H χ ψ L hctx hcur hW
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨hR, hC⟩ := h n F H χ ψ L hctx hcur hW hact
  have hM := mates_of_ctx hctx
  have hv0 : L.μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
  have hw0 : 0 < L.w := by have := L.w_ne; omega
  exact ⟨L.w, empty_cycles_of_readers L.legal hW L.connV hw0 L.w_lt hM hR hC⟩

theorem mixedZeroReadersCoreCur_of (h : LandingShapesCur) :
    MixedZeroReadersCoreCur := by
  intro n F H χ ψ L hc hcur hcd hw hact
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  obtain ⟨s, t, hph⟩ := (show L.μ.IsLegalNonempty from ⟨L.legal, hWne⟩).exists_phases
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hWne, hph⟩
  obtain ⟨σ, hσ⟩ := exists_contact_column hcd hph'
  have hsh := h.mixedShape n F H χ ψ L hc hcur hcd hw s t hph σ hσ
  have hz : ∀ j k : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr j) (.inr k)
        = 0 := by
    intro j k
    by_contra hne
    apply hact
    refine ⟨s, t, hph', ?_⟩
    rw [if_pos (show L.μ.case.IsMixed from Or.inr hcd)]
    exact ⟨σ, hσ, j, k, hne⟩
  refine ⟨s, t, hph, ⟨CoordField (LandingCoords L), inferInstance,
    ellResp (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ,
    landing_base_hsupp_lists hcd hph' hσ, hsh.1⟩, ?_⟩
  intro i hi hv h1 h2
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hiN : i < (span L.μ.E : ℤ) := by omega
  have hmem : i ∈ availableCols L.μ.E L.μ.width := by
    unfold availableCols
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hv, hiN⟩, hi⟩
  exact (mixedColumnLink_of_interfaces cofaceDecomp cohMixedPointMarkOnly) n F H χ ψ L hc hcd hw s t hph σ hσ ⟨i, hmem⟩ h1 h2
    (outsideConstant_of_zero_mixedG hsh hz ⟨i, hmem⟩)

/-- `MixedZeroResponse`, from the readers at the landing. -/
theorem mixedZeroResponseCur_of_core (h : MixedZeroReadersCoreCur) :
    MixedZeroResponseCur landingAct := by
  intro n F H χ ψ L hctx hcur hcd hw0
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨s, t, hph, ⟨K, _, resp, hsupp, hzero⟩, hcol⟩ := h n F H χ ψ L hctx hcur hcd hw0 hact
  have hM := mates_of_ctx hctx
  have hM2 : 2 ≤ span L.V := by have := L.span_ge; omega
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  obtain ⟨cB, cC⟩ := native_closures_of_row_reader L.legal hWne hcd hph L.connV hM2 L.w_lt
    L.w_ne hM resp hsupp hzero hcol
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := L.legal.period_toNat_cast
  have hv := hl.width_lt_period
  have hv1 := hl.width_pos
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hwl := L.w_lt
  have hwn := L.w_ne
  refine ⟨s, t, hph, ?_, ?_, cB, cC⟩
  · -- `0 < |δ| < r`
    rintro ⟨k, hk⟩
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hrc] at hk
    have hne : L.δ ≠ 0 := by
      intro h0; apply hwn; rw [hδ] at h0; omega
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : L.μ.period * k ≤ -L.μ.period := by nlinarith
      omega
    · simp at hk; exact hne hk
    · have : L.μ.period ≤ L.μ.period * k := by nlinarith
      omega
  · -- the returned row `v` is present
    have hmw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
    unfold mixRowSet
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, hmw.B_v⟩

/-- The prescribed fiber at a positive case-(a) finer, from the zero and active exits. -/
theorem mainFiber_caseACur (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → act L → Reflection L ∨ ImprovingChart L)
    (hS : SelfInner) (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) : MainFiber H χ := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  by_cases hmf : MainFiber H χ
  · exact hmf
  rcases hZ n F H χ ψ L s t hc (currentEq_of_branch hc hmf) hW hca hph with hact | hsh
  · rcases hA n F H χ ψ L hc hW hca hact with h | h
    · exact hS n F H χ ψ L hc h
    · exact absurd h (not_improvingChart L)
  obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
  set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
  rcases Nat.lt_or_ge g 2 with hg1 | hg2
  · have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
    have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by unfold Nat.Coprime; omega
    exact hS n F H χ ψ L hc (primitiveReflection L s t L.legal hW hca hph hsh hcop)
  obtain ⟨hB', hC'⟩ := nativeCycles L s t L.legal hW hca hph hsh hg2
  have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
  have hglt : g < L.μ.period.toNat :=
    lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
  obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  refine absurd ⟨χ', h1, h2, ?_, ?_⟩ (not_improvingChart L)
  · rw [h3, ← hrc]; exact_mod_cast hgr
  · rw [h3, ← hrc]; exact_mod_cast hglt

/-- **`OrdinaryActiveExit landingAct`** from the active pairs, `ge:terminal-signed` and
`ge:ordinary-amplified`.  The case-(b) exit is the prescribed fiber by `ordinaryCaseB`. -/
theorem ordinaryActiveExit_of_pairsCur (hP : OrdinaryActivePairs) (hT : TerminalSigned)
    (hO : OrdinaryAmplified) (hEP : EmptyActivePairs) (hE : EmptyAmplified)
    (hZ : OrdinaryZeroResponseCur landingAct) (hS : SelfInner) :
    OrdinaryActiveExit landingAct := by
  intro n F H χ ψ L hc hmix hact
  by_cases hW : L.μ.W = ∅
  · exact Or.inr (emptyActiveExit hEP hE hc hW hact)
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  have hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → landingAct L → Reflection L ∨ ImprovingChart L :=
    fun _ _ _ _ _ _ hc hW hca hact => ordinaryActiveExit_caseA hP hT hO hc hW hca hact
  cases hcase : L.μ.case with
  | a => exact Or.inr (ordinaryActiveExit_caseA hP hT hO hc hWn hcase hact)
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACur landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

/-- The pairs-level assembly with the current equality in the zero responses. -/
theorem recognition_of_pairs_siLtCur (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCoreLtCur) (hER : EmptyZeroReadersCoreCur)
    (hOP : OrdinaryActivePairs) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEP : EmptyActivePairs) (hEA : EmptyAmplified) (hSI : SelfInner)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCoreCur) (hMP : MixedActivePairs)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_inputs_lineCur hp lineFinerGcd (lineFinerDeck_of_coarse hLC) landingAct
    (ordinaryZeroResponseCur_of_readersLt hOR) (emptyZeroResponseCur_of_core hER)
    (ordinaryActiveExit_of_pairsCur hOP hT hO hEP hEA (ordinaryZeroResponseCur_of_readersLt hOR) hSI)
    hSI (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader hMER))
    (mixedZeroResponseCur_of_core hMR) (mixedActiveExit_of_pairs hMP hMC)

end SkewRibbonRecognition
