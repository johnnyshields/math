-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ZeroReaders.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ZeroReaders.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ZeroReaders.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyAct
import SkewRibbonRecognition.Cofaces.OrdinaryFold

/-!
# The ordinary zero response from its readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "First responses and the unshifted
defect" (`app:first-responses`, `ph:ordinary-zero`) as consumed by the proof of `thm:recognition`.

`OrdinaryZeroReaders` is the input at the landing: when the first response matrix is zero
(`¬ landingAct L`) at a positive case-(a) finer, the actual source carries its mates and the row and
column readers of `ph:ordinary-zero` hold on the finer with `δ = v - w`.  `ordinary_closures_of_zero_matrix`
turns these into the two shift closures, and `nativeShift_of_closed` reads them as `NativeShift`,
so `ordinaryZeroResponse_of_readers` proves `OrdinaryZeroResponse landingAct`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-zero`, the readers at the landing.** -/
def OrdinaryZeroReaders : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → ¬ landingAct L →
    Mates L.E L.w ((span L.E : ℤ) - L.w) ∧
      OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width t.toNat L.δ

/-- Shift closures modulo `r` give the native shift conditions. -/
theorem nativeShift_of_closed (L : LandingData) (s t : ℤ)
    (hB : ShiftClosedOn (nativeRowSet L.μ.E L.μ.period.toNat s.toNat) L.μ.period.toNat L.δ
      (fun x => x ≠ s.toNat))
    (hC : ShiftClosedOn (nativeColSet L.μ.E L.μ.period.toNat) L.μ.period.toNat (-L.δ)
      (fun x => x ≠ t.toNat))
    (hBr : ∀ x ∈ nativeRowSet L.μ.E L.μ.period.toNat s.toNat, x < L.μ.period.toNat)
    (hCr : ∀ x ∈ nativeColSet L.μ.E L.μ.period.toNat, x < L.μ.period.toNat) :
    NativeShift L s t := by
  set r := L.μ.period.toNat with hr
  have hr0 : 0 < r := by have := L.legal.period_pos; omega
  have hrc : ((r : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  have hd : ((shiftNat L : ℕ) : ℤ) = L.δ % r := by
    unfold shiftNat; rw [hrc]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨fun b hb hne => ?_, fun c hc hne => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    have hxs : x ≠ s.toNat := fun h => hne (by rw [h])
    set y := ((x + L.δ) % r).toNat
    have hy0 : 0 ≤ (x + L.δ) % r := Int.emod_nonneg _ (by omega)
    have hyc : (y : ℤ) = (x + L.δ) % r := Int.toNat_of_nonneg hy0
    have hyr : y < r := by have := Int.emod_lt_of_pos (x + L.δ) (show (0 : ℤ) < r by omega); omega
    have hmem := hB x hx hxs y hyr (by rw [hyc]; exact Int.mod_modEq _ _)
    refine Finset.mem_image.2 ⟨y, hmem, ?_⟩
    have : ((y : ℤ) : ZMod r) = ((x : ℤ) : ZMod r) + ((shiftNat L : ℤ) : ZMod r) := by
      rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff, hyc, hd]
      exact (Int.mod_modEq _ _).trans ((Int.ModEq.add_left _ (Int.mod_modEq _ _)).symm)
    exact_mod_cast this
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    have hxt : x ≠ t.toNat := fun h => hne (by rw [h])
    set y := ((x + -L.δ) % r).toNat
    have hy0 : 0 ≤ (x + -L.δ) % r := Int.emod_nonneg _ (by omega)
    have hyc : (y : ℤ) = (x + -L.δ) % r := Int.toNat_of_nonneg hy0
    have hyr : y < r := by have := Int.emod_lt_of_pos (x + -L.δ) (show (0 : ℤ) < r by omega); omega
    have hmem := hC x hx hxt y hyr (by rw [hyc]; exact Int.mod_modEq _ _)
    refine Finset.mem_image.2 ⟨y, hmem, ?_⟩
    have : ((y : ℤ) : ZMod r) = ((x : ℤ) : ZMod r) - ((shiftNat L : ℤ) : ZMod r) := by
      rw [← Int.cast_sub, ZMod.intCast_eq_intCast_iff, hyc, hd, ← sub_eq_add_neg]
      exact (Int.mod_modEq _ _).trans ((Int.ModEq.sub_left _ (Int.mod_modEq _ _)).symm)
    exact_mod_cast this

/-- **`OrdinaryZeroResponse landingAct`**, from the readers. -/
theorem ordinaryZeroResponse_of_readers (h : OrdinaryZeroReaders) :
    OrdinaryZeroResponse landingAct := by
  intro n F H χ ψ L s t hctx hW hca hph
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨hM, hR, hC⟩ := h n F H χ ψ L s t hctx hW hca hph hact
  have hM2 : 2 ≤ span L.V := by have := L.span_ge; omega
  obtain ⟨cB, cC⟩ := ordinary_closures_of_zero_matrix L.legal hW hca hph L.connV hM2 L.w_lt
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

/-- **`thm:recognition`**, with `ph:ordinary-zero` reduced to its readers at the landing. -/
theorem recognition_of_inputs_readers (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (hOR : OrdinaryZeroReaders)
    (hZE : EmptyZeroResponse landingAct) (hA : OrdinaryActiveExit landingAct)
    (hSC : SelfInnerCoarse) (hcore : MixedEmptyCore) (hMZ : MixedZeroResponse landingAct)
    (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_inputs_act hp hLG hLD (ordinaryZeroResponse_of_readers hOR) hZE hA hSC hcore
    hMZ hMA

end SkewRibbonRecognition
