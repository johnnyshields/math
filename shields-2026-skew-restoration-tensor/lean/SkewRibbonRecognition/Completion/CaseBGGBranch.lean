-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBGGBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBGGBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBGGBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBGGZeroO
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# The `GG` block of the opposite field from a branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("the opposite first-response
equation would have a nonzero `GG` entry"): the denominator block of the first matrix of
`L.anti` vanishes, from the branch context of `L`, the current equality of `L.anti`, and the
phases.  Source: `emptyBaselineHyp_of_current` (`Comparison/LandingBaselineProducer.lean`) and
`landingGG_zero_of_current` (`Completion/LandingBranchProducer.lean`), with the case-(a) phase
pair `(s, t)` read as `(t, s)`.

* `baseline_numericB`, `emptyBaselineHypB_of_current`: the baseline data of a case-(b) landing.
* `landingGG_zero_of_current_anti`: the opposite `C_GG = 0`, in the form `landingBranchI_of_opposite_anti`
  consumes as `hGG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section BaselineB

variable {L : LandingData} {s t : ℕ}

/-- The numeric facts of the baseline data at a case-(b) landing, for the numerator phase `t`. -/
theorem baseline_numericB (hW : L.μ.W.Nonempty) (htv : (t : ℤ) ≤ L.μ.width) :
    (baseBeta L t : ℤ) < L.μ.period ∧
      landingQ L + baseBeta L t = (L.M + baseTau L t) * L.μ.period.toNat + t ∧
      t ≠ baseBeta L t := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hw := L.w_lt
  have hwne : (L.w : ℤ) ≠ L.μ.width := by exact_mod_cast L.w_ne
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hQ := landingQ_cast (L := L)
  have hτ : (baseTau L t : ℤ) = if (t : ℤ) < L.δ then 1 else 0 := by
    unfold baseTau; split_ifs <;> simp
  have hb : (baseBeta L t : ℤ) = (t : ℤ) - L.δ + (baseTau L t : ℤ) * L.μ.period := by
    unfold baseBeta
    apply Int.toNat_of_nonneg
    split_ifs at hτ with h <;> rw [hτ] <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hτ with h <;> rw [hb, hτ] <;> nlinarith
  · have : ((landingQ L + baseBeta L t : ℕ) : ℤ) =
        (((L.M + baseTau L t) * L.μ.period.toNat + t : ℕ) : ℤ) := by
      push_cast
      rw [hQ, hb, hrz]; ring
    exact_mod_cast this
  · intro h
    have h' : (t : ℤ) = baseBeta L t := by exact_mod_cast h
    have hδ0 : L.δ ≠ 0 := by omega
    split_ifs at hτ with h2 <;> rw [hb, hτ] at h' <;>
      first | exact hδ0 (by linarith) | nlinarith

/-- **The producer of the baseline hypotheses** of a case-(b) landing, from the original mark and
the current equality. -/
noncomputable def emptyBaselineHypB_of_current (o : OriginalMark L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) :
    EmptyBaselineHypB L t s L.μ.period.toNat L.μ.width (natRows L) (natCols L s)
      (landingQ L) (baseBeta L t) (baseTau L t) := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  obtain ⟨-, -, -, htv'⟩ := ordinaryB_phases L.legal hc hph hW
  obtain ⟨-, -, hsv, hs⟩ := ordinaryB_phases L.legal hc hph hW
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨h1, h2, h3⟩ := baseline_numericB (L := L) (t := t) hW (by omega)
  have nl := natListFactsB' hc hph hW
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  refine ⟨o, hcurE, hc, hph, hW, hrz, rfl, nl.hBinj, nl.hCinj, nl.hρ, nl.hκ, nl.hBset, nl.hCset,
    nl.hlo, ?_, ?_, h2, h3⟩
  · have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have h1 : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [landingQ_cast, h1, hN', ← hMM, hδ, hrz]; ring
  · rw [← hrz] at h1; exact_mod_cast h1

end BaselineB

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The opposite `C_GG = 0`.**  The denominator block of the first matrix of `L.anti` vanishes at
its phases `(t, s)`, from the branch context of `L`, the current equality of `L.anti` and the
phases.  This is the `hGG` of `landingBranchI_of_opposite_anti`. -/
theorem landingGG_zero_of_current_anti {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty)
    (hcurA : CurrentEq (L.anti hW))
    (hca : (L.anti hW).μ.case = .b) (hph : (L.anti hW).μ.IsPhases (s : ℤ) (t : ℤ))
    (σ' : Fin (landingRows (L.anti hW)).card) :
    ∀ g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
      firstMatrix (landingPC (L.anti hW)) (landingGC (L.anti hW))
        (landingF₁ (L.anti hW) t s σ') (.inr g) (.inr g') = 0 :=
  landingGG_zero_firstBO
    (emptyBaselineHypB_of_current (originalMark_of_branch (branchCtx_at hb hW)) hcurA hca hph
      (by rw [show (L.anti hW).μ = L.μ.anti from rfl, MarkedInner.anti_W]; exact hW.image _))
    σ'

end SkewRibbonRecognition
