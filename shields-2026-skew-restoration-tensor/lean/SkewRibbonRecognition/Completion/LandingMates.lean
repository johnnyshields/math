-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingMates.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingMates.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingMates.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MixedReaders
import SkewRibbonRecognition.Comparison.MateImplications

/-!
# The mates of a landing, and the zero readers without them

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:UM` ("The genuine ordinary mark gives
both open mate implications") at a landing in the narrow domain of the comparison, and the three
zero readers of `ph:ordinary-zero`, `ph:mixed-native`, `ph:zero-matrix` with the mates discharged.

The source `E` of a landing is a translate of the parent of the original chart `χ`, whose mark is
legal of the original width `w` (`LandsOn`).  The mate implications of the legal mark
(`mates_of_legal`) are translation invariant, so `E` carries its mates at `w` and `N - w`
(`mates_of_ctx`).  `OrdinaryZeroReadersCore`, `EmptyZeroReadersCore` and `MixedZeroReadersCore` are
the readers at a vanishing first matrix, stated without the mates, and they give
`OrdinaryZeroReaders`, `EmptyZeroReaders` and `MixedZeroReaders`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

theorem betaX_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) :
    betaX (translate v D) = betaX D := by
  unfold betaX; rw [cellProfile_translate hD]

theorem betaY_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) :
    betaY (translate v D) = betaY D := by
  unfold betaY; rw [cellProfile_translate hD]

/-- The mate implications are translation invariant. -/
theorem mates_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) {w Q : ℤ}
    (h : Mates D w Q) : Mates (translate v D) w Q := by
  rw [Mates, betaX_translate hD, betaY_translate hD, span_translate]; exact h

/-- **`ph:UM` at a landing.**  In the narrow domain, `E` satisfies the open mate implications at
its original upper width `w` and `Q = N - w`. -/
theorem mates_of_ctx {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) : Mates L.E L.w ((span L.E : ℤ) - L.w) := by
  obtain ⟨h, -, -, -, ⟨-, ⟨t, ht⟩, -, hw⟩, -⟩ := hc
  have hl : χ.ω.IsLegal := h.properF.2.2.2
  have hm := mates_of_legal hl
  rw [ht, span_translate, ← hw]
  exact mates_translate hl.1.1 t hm

/-- **`ph:ordinary-zero`, the readers at the landing**, without the mates. -/
def OrdinaryZeroReadersCore : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → ¬ landingAct L →
    OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width t.toNat L.δ

/-- **`ph:ordinary-zero`, empty reading, at the landing**, without the mates. -/
def EmptyZeroReadersCore : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ → ¬ landingAct L →
    OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width 0 L.δ

/-- **`ph:mixed-native`, `ph:zero-matrix`, at the landing**, without the mates: phases `s`, `t`, a
one-period numerator response nonzero at every actual row and zero at every available outside
input, and the column equations of `ph:zero-matrix`. -/
def MixedZeroReadersCore : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → ¬ landingAct L →
    ∃ s t : ℤ, L.μ.IsPhases s t ∧
      (∃ (K : Type) (_ : Field K) (resp : ℤ → K),
        (∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) → resp x ≠ 0) ∧
        ∀ i : ℤ, (L.μ.width : ℤ) < i → i < (span L.μ.E : ℤ) → i ∉ betaX L.μ.E →
          i - L.δ < (span L.μ.E : ℤ) → resp (i - L.δ) = 0) ∧
      ∀ i ∈ betaY L.μ.E, (L.μ.width : ℤ) < i → (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - i →
        (span L.μ.E : ℤ) + L.δ - i < span L.μ.E →
        ZeroMatrixEquation (cellProfile L.μ.E).2 L.μ.width L.δ i

theorem ordinaryZeroReaders_of_core (h : OrdinaryZeroReadersCore) : OrdinaryZeroReaders :=
  fun n F H χ ψ L s t hc hW hca hph hact =>
    ⟨mates_of_ctx hc, h n F H χ ψ L s t hc hW hca hph hact⟩

theorem emptyZeroReaders_of_core (h : EmptyZeroReadersCore) : EmptyZeroReaders :=
  fun n F H χ ψ L hc hW hact => ⟨mates_of_ctx hc, h n F H χ ψ L hc hW hact⟩

theorem mixedZeroReaders_of_core (h : MixedZeroReadersCore) : MixedZeroReaders := by
  intro n F H χ ψ L hc hcd hw hact
  obtain ⟨s, t, hph, hr, hcol⟩ := h n F H χ ψ L hc hcd hw hact
  exact ⟨s, t, hph, mates_of_ctx hc, hr, hcol⟩

end SkewRibbonRecognition
