-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Branches.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Branches.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Branches.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BranchInputs
import SkewRibbonRecognition.Completion.LandingAssembly
import SkewRibbonRecognition.Children.ZeroMatrixFold
import SkewRibbonRecognition.Reduction.Preprocessing

/-!
# The two finite comparisons and the recognition assembly

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`, "Ordinary and empty finers" and
"Mixed finers"), following the case split of the proof.

`ordinaryEmptyBranch`:

* empty finer: a nonzero first matrix goes to `OrdinaryActiveExit`; a zero one gives
  `EmptyCyclesData`, and `rt:empty-cycles` constructs a proper period-`g` empty chart of `J`
  (`g ≥ 2`, an improving chart, contradicting the held minimum) or makes `J` self-rotational
  (`g = 1`), so the full empty mark is self-rotational and `rt:self-inner` finishes;
* positive case (a): a nonzero first matrix goes to `OrdinaryActiveExit`; at a zero one, with
  `g = gcd(δ, r)` (and `0 < δ mod r < r` in the narrow domain), the ordinary residue fold gives an
  improving chart at `g ≥ 2`, and `ge:primitive-cycle` gives reflection at `g = 1`;
* positive case (b): by antitransposition (`OrdinaryCaseB`).

`mixedBranch`: case (c) by whole rotation (`MixedCaseC`); in case (d), `w = 0` is `rt:mixed-empty`;
a zero `GG` matrix gives the native closures, and the mixed residue fold
(`zero_matrix_finish_of_closures`) an improving chart; a nonzero one goes to `MixedActiveExit`.

Every improving chart contradicts the minimum held on `E` (`not_improvingChart`).

`landingReduction_of_preprocessing` builds `LandingReduction` from `preprocessing`, and
`recognition_of_inputs` is `thm:recognition` with one binder per remaining input.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod

theorem shiftNat_pos_lt (L : LandingData) (hl : L.μ.IsLegalNonempty) :
    0 < shiftNat L ∧ shiftNat L < L.μ.period.toNat := by
  have hr := hl.1.period_pos
  have hv := hl.width_lt_period
  have hw := L.w_lt
  have hne := L.w_ne
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have h1 : 0 ≤ L.δ % L.μ.period := Int.emod_nonneg _ hr.ne'
  have h2 : L.δ % L.μ.period < L.μ.period := Int.emod_lt_of_pos _ hr
  have h3 : L.δ % L.μ.period ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    have : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith
      · exact hk0
      · nlinarith
    subst this
    have : (L.μ.width : ℤ) = L.w := by omega
    exact hne (by exact_mod_cast this.symm)
  unfold shiftNat
  omega

/-- A legal mixed mark is nonempty. -/
theorem nonempty_of_mixed {μ : MarkedInner} (hμ : μ.IsLegal) (hm : μ.case.IsMixed) :
    μ.W.Nonempty := by
  by_contra h
  have hW : μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have := (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hμ, hW⟩).2.2
  rw [this] at hm
  rcases hm with h | h <;> cases h

/-- **The ordinary and empty finers.** -/
theorem ordinaryEmptyBranch (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act)
    (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act) (hNC : NativeCycles)
    (hPR : PrimitiveReflection) (hB : OrdinaryCaseB) (hS : SelfInner) : OrdinaryEmptyBranch := by
  have exit : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      MainFiber H χ ∨ Reflection L ∨ ImprovingChart L → MainFiber H χ := by
    intro n F H χ ψ L hc h
    rcases h with h | h | h
    · exact h
    · exact hS n F H χ ψ L hc h
    · exact absurd h (not_improvingChart L)
  -- the positive case (a)
  have caseA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → MainFiber H χ := by
    intro n F H χ ψ L hc hW hca
    have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    rcases hZ n F H χ ψ L s t hc hW hca hph with hact | hsh
    · exact exit n F H χ ψ L hc (hA n F H χ ψ L hc (by simp [hca, AttachCase.IsMixed]) hact)
    · obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
      set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
      rcases Nat.lt_or_ge g 2 with hg1 | hg2
      · have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by
          unfold Nat.Coprime; omega
        exact hS n F H χ ψ L hc (hPR L s t L.legal hW hca hph hsh hcop)
      · obtain ⟨hB', hC'⟩ := hNC L s t L.legal hW hca hph hsh hg2
        have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
        have hglt : g < L.μ.period.toNat :=
          lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
        obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
        refine absurd ⟨χ', h1, h2, ?_, ?_⟩ (not_improvingChart L)
        · have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
            Int.toNat_of_nonneg L.legal.period_pos.le
          rw [h3, ← hrc]; exact_mod_cast hgr
        · have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
            Int.toNat_of_nonneg L.legal.period_pos.le
          rw [h3, ← hrc]; exact_mod_cast hglt
  intro n F H χ ψ h hp hrw L hline hon hcard hmix
  have hc : BranchCtx n F H χ ψ L := ⟨h, hp, hrw, hline, hon, hcard⟩
  by_cases hW : L.μ.W = ∅
  · rcases hZE n F H χ ψ L hc hW with hact | ⟨w', hd⟩
    · exact exit n F H χ ψ L hc (hA n F H χ ψ L hc hmix hact)
    have hem := MarkedInner.IsLegalEmpty.isEmptyMark ⟨L.legal, hW⟩
    rcases Nat.lt_or_ge (Nat.gcd L.μ.period.toNat w') 2 with hg1 | hg2
    · have hg : Nat.gcd L.μ.period.toNat w' = 1 := by
        have := Nat.gcd_pos_of_pos_right L.μ.period.toNat hd.w_pos; omega
      obtain ⟨t, ht⟩ := hd.rotate_eq_translate hg
      exact hS n F H χ ψ L hc (rotate_equivTranslate_of_diagram L.legal (Or.inl hem.2.2) ht)
    · obtain ⟨K, A, u, hK, hA', hspK, -, hJ, hA2, hK2, -, -⟩ := hd.exists_chart hg2
      have hKl : (emptyMarkH K).IsLegal := emptyMarkH_isLegal hK
      have hper : (emptyMarkH K).period = (Nat.gcd L.μ.period.toNat w' : ℤ) := by
        rw [OrdinaryFold.emptyMarkH_period hK, hspK]
      have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
        Int.toNat_of_nonneg L.legal.period_pos.le
      refine absurd ⟨⟨A, emptyMarkH K⟩, ⟨hA', hA2, hK2, hKl⟩, ⟨u, hJ⟩, ?_, ?_⟩
        (not_improvingChart L)
      · change (emptyMarkH K).period ∣ _
        rw [hper, ← hrc]; exact_mod_cast Nat.gcd_dvd_left _ _
      · change (emptyMarkH K).period < _
        rw [hper, ← hrc]; exact_mod_cast hd.gcd_lt
  · have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    cases hcase : L.μ.case with
    | a => exact caseA n F H χ ψ L hc hWn hcase
    | b => exact hB caseA n F H χ ψ L hc hWn hcase
    | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
    | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

/-- **The mixed finers.** -/
theorem mixedBranch (act : LandingData → Prop) (hE : MixedEmptyUpper) (hC : MixedCaseC)
    (hZ : MixedZeroResponse act) (hA : MixedActiveExit act) : MixedBranch := by
  have caseD : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.case = .d → MainFiber H χ := by
    intro n F H χ ψ L hc hcd
    rcases Nat.eq_zero_or_pos L.w with hw0 | hw0
    · exact hE n F H χ ψ L hc (Or.inr hcd) hw0
    rcases hZ n F H χ ψ L hc hcd hw0 with hact | ⟨s, t, hph, hδ, hv, hrows, hcols⟩
    · rcases hA n F H χ ψ L hc hcd hw0 hact with h | h
      · exact h
      · exact absurd h (not_improvingChart L)
    · have hW := nonempty_of_mixed L.legal (Or.inr hcd)
      obtain ⟨χ', h1, h2, h3, -⟩ :=
        zero_matrix_finish_of_closures L.legal hW hcd hph hδ hv hrows hcols
      have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
        Int.toNat_of_nonneg L.legal.period_pos.le
      have hd1 : (Int.gcd (L.μ.period.toNat : ℤ) L.δ : ℤ) ∣ L.μ.period := by
        rw [← hrc]; exact Int.gcd_dvd_left _ _
      refine absurd ⟨χ', h1, ⟨0, by rw [translate_zero, h2]⟩, ?_, ?_⟩ (not_improvingChart L)
      · rw [h3]; exact hd1
      · rw [h3]
        have hle := Int.le_of_dvd L.legal.period_pos hd1
        refine lt_of_le_of_ne hle fun heq => hδ ?_
        rw [hrc, ← heq]; exact Int.gcd_dvd_right _ _
  intro n F H χ ψ h hp hrw L hline hon hcard hmix
  have hc : BranchCtx n F H χ ψ L := ⟨h, hp, hrw, hline, hon, hcard⟩
  rcases hmix with hcc | hcd
  · exact hC caseD n F H χ ψ L hc hcc
  · exact caseD n F H χ ψ L hc hcd

/-- `rt:lower-landing` and `rt:preprocessing`, from `preprocessing`. -/
theorem landingReduction_of_preprocessing (hW : RtWide) (hB : RtBoundary) (hL : RtLineFiner) :
    LandingReduction := by
  intro n F H χ ψ h hp _ _ _
  rcases preprocessing h hp hW hB hL with hf | ⟨L, t, t', η₂, hη, hE, hU, hw, hline⟩
  · exact Or.inl hf
  right
  refine ⟨L, hline, ?_, ?_⟩
  · have hE' : L.E = translate (-t) χ.ω.E := by
      rw [hE, translate_translate, neg_add_cancel, translate_zero]
    have hU' : L.U = translate (-t') η₂.E := by
      rw [hU, translate_translate, neg_add_cancel, translate_zero]
    rcases hη with rfl | rfl
    · exact ⟨false, ⟨-t, hE'⟩, ⟨-t', hU'⟩, hw.symm⟩
    · exact ⟨true, ⟨-t, hE'⟩, ⟨-t', hU'⟩, hw.symm⟩
  · have hlt := h.properF.inner_card_lt_of_chartOf h.minF.2.1
    have hc : L.E.card = χ.ω.E.card := by
      rw [hE, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
    rw [hc, ← h.area]; exact hlt

/-- **`thm:recognition`**, with one binder per remaining input: ribbon-outer period rigidity, the
three appendix inputs of `rt:preprocessing`, and the inputs of the two finite comparisons. -/
theorem recognition_of_inputs (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act)
    (hNC : NativeCycles) (hPR : PrimitiveReflection) (hOB : OrdinaryCaseB) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMC : MixedCaseC) (hMZ : MixedZeroResponse act)
    (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_branches hp literalBranch dominoProbeLarge dominoProbeSmall
    (nonliteral_of_landing ribbonInheritance (landingReduction_of_preprocessing hW hB hL)
      (ordinaryEmptyBranch act hZ hZE hA hNC hPR hOB hS) (mixedBranch act hME hMC hMZ hMA))

end SkewRibbonRecognition
