-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/BranchesCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/BranchesCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/BranchesCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Branches
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Completion.AssemblyWide

/-!
# The branch theorems with the current equality in the zero responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current`, `ph:ordinary-zero`: the
branch theorems of `Branches` and the assembly wrappers above them, with the three zero-response
statements taking `CurrentEq L` as a premise.  Each branch theorem concludes `MainFiber H χ`, so the
sites that use a zero response split on `MainFiber H χ` first and obtain `CurrentEq L` from
`currentEq_of_branch` where the fiber fails.

* `OrdinaryZeroResponseCur`, `EmptyZeroResponseCur`, `MixedZeroResponseCur`.
* `ordinaryEmptyBranchCur`, `mixedBranchCur`, `recognition_of_inputsCur`, and the wrappers
  `recognition_of_inputs_rotatedCur`, `recognition_of_inputs_nativeCur`,
  `recognition_of_inputs_bestCur`, `recognition_of_inputs_wideCur`, `recognition_of_inputs_lineCur`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- `OrdinaryZeroResponse` with the current equality as a premise. -/
def OrdinaryZeroResponseCur (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → act L ∨ NativeShift L s t

/-- `EmptyZeroResponse` with the current equality as a premise. -/
def EmptyZeroResponseCur (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W = ∅ → act L ∨ ∃ w', EmptyCycles.EmptyCyclesData L.μ.E L.μ.period.toNat w'

/-- `MixedZeroResponse` with the current equality as a premise. -/
def MixedZeroResponseCur (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.case = .d → 0 < L.w → act L ∨ ∃ s t : ℤ, L.μ.IsPhases s t ∧
      ¬ (L.μ.period.toNat : ℤ) ∣ L.δ ∧ L.μ.width ∈ mixRowSet L.μ.E L.μ.period.toNat ∧
      ShiftClosedOn (mixRowSet L.μ.E L.μ.period.toNat) L.μ.period.toNat L.δ (fun _ => True) ∧
      ShiftClosedOn (mixColSet L.μ.E L.μ.period.toNat t.toNat) L.μ.period.toNat (-L.δ)
        (fun x => x % Int.gcd (L.μ.period.toNat : ℤ) L.δ ≠
            t.toNat % Int.gcd (L.μ.period.toNat : ℤ) L.δ ∧
          x % Int.gcd (L.μ.period.toNat : ℤ) L.δ ≠ s.toNat % Int.gcd (L.μ.period.toNat : ℤ) L.δ)

/-- **The ordinary and empty finers.** -/
theorem ordinaryEmptyBranchCur (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExit act) (hNC : NativeCycles)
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
    by_cases hmf : MainFiber H χ
    · exact hmf
    rcases hZ n F H χ ψ L s t hc (currentEq_of_branch hc hmf) hW hca hph with hact | hsh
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
  · by_cases hmf : MainFiber H χ
    · exact hmf
    rcases hZE n F H χ ψ L hc (currentEq_of_branch hc hmf) hW with hact | ⟨w', hd⟩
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
theorem mixedBranchCur (act : LandingData → Prop) (hE : MixedEmptyUpper) (hC : MixedCaseC)
    (hZ : MixedZeroResponseCur act) (hA : MixedActiveExit act) : MixedBranch := by
  have caseD : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.case = .d → MainFiber H χ := by
    intro n F H χ ψ L hc hcd
    rcases Nat.eq_zero_or_pos L.w with hw0 | hw0
    · exact hE n F H χ ψ L hc (Or.inr hcd) hw0
    by_cases hmf : MainFiber H χ
    · exact hmf
    rcases hZ n F H χ ψ L hc (currentEq_of_branch hc hmf) hcd hw0 with hact | ⟨s, t, hph, hδ, hv, hrows, hcols⟩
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

/-- **`thm:recognition`**, with one binder per remaining input: ribbon-outer period rigidity, the
three appendix inputs of `rt:preprocessing`, and the inputs of the two finite comparisons. -/
theorem recognition_of_inputsCur (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExit act)
    (hNC : NativeCycles) (hPR : PrimitiveReflection) (hOB : OrdinaryCaseB) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMC : MixedCaseC) (hMZ : MixedZeroResponseCur act)
    (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_branches hp literalBranch dominoProbeLarge dominoProbeSmall
    (nonliteral_of_landing ribbonInheritance (landingReduction_of_preprocessing hW hB hL)
      (ordinaryEmptyBranchCur act hZ hZE hA hNC hPR hOB hS) (mixedBranchCur act hME hMC hMZ hMA))

/-- `recognition_of_inputs_rotated` with the current equality in the zero responses. -/
theorem recognition_of_inputs_rotatedCur (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExit act) (hNC : NativeCycles) (hPR : PrimitiveReflection)
    (hOB : OrdinaryCaseB) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputsCur hp hW hB hL act hZ hZE hA hNC hPR hOB hS hME mixedCaseC hMZ hMA

/-- `recognition_of_inputs_native` with the current equality in the zero responses. -/
theorem recognition_of_inputs_nativeCur (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExit act) (hOB : OrdinaryCaseB) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_rotatedCur hp hW hB hL act hZ hZE hA nativeCycles primitiveReflection hOB
    hS hME hMZ hMA

/-- `recognition_of_inputs_best` with the current equality in the zero responses. -/
theorem recognition_of_inputs_bestCur (hp : PeriodRigidity) (hW : RtWide)
    (hB : RtBoundaryOrdinary) (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExit act) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_nativeCur hp hW (rtBoundary_of_ordinary hB) hL act hZ hZE hA ordinaryCaseB
    hS hME hMZ hMA

/-- `recognition_of_inputs_wide` with the current equality in the zero responses. -/
theorem recognition_of_inputs_wideCur (hp : PeriodRigidity) (hL : RtLineFiner)
    (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExit act) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_bestCur hp rtWide rtBoundaryOrdinary hL act hZ hZE hA hS hME hMZ hMA

/-- `recognition_of_inputs_line` with the current equality in the zero responses. -/
theorem recognition_of_inputs_lineCur (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExit act) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_wideCur hp (rtLineFiner_of_branches hLG hLD) act hZ hZE hA hS hME hMZ hMA

end SkewRibbonRecognition
