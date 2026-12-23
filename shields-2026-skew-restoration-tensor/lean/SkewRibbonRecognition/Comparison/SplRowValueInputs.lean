-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueInputs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueInputs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointLow
import SkewRibbonRecognition.Comparison.SplRowValueZero
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The row-value inputs at an endpoint landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:row-value` at the contact
phases `(s, t) = (v, 0)`, `τ = 0`, `β = w`.  `RowValueInputs L` bundles exactly the hypotheses of
`landingRowValue_zero_range` that are not derived from the landing: the position condition
`hGpos`, the cutoff equations, `PurePGCutoffInput` and `AdjacentPrefixInput` at the actual
`d_0 = ∂G'_{δ}`, `d_1 = ∂G'_{r+δ}`, the Jacobi currents `J_1 = 0`, `J_2 ≠ 0`, and the baseline
identity.  The fine facts are derived (`natListFacts`, `ordinary_fixed_units`,
`fineMates_of_hasPhases`, `landing_wholeLists`).  `rowValueZero_of_inputs` is `RowValueZero` from
them, and `endpointLowEquation` is `EndpointLowEquation` from them at every endpoint landing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSRVI {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- **The row-value inputs of an endpoint landing**, with `s = v`, `t = 0`, `β = w`. -/
structure RowValueInputs (L : LandingData) : Prop where
  hGpos : ∀ n : ℕ, 2 ≤ n → n ≤ L.M - 1 → ∀ o : OutIn L,
    partialField (inFine L o) (fineGz L 0 ((n : ℤ) * L.μ.period.toNat + L.δ + (0 : ℕ))) = 0
  hCut : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
    CutoffEq L L.μ.width 0 L.μ.period.toNat (natRows L) (natCols L 0) L.w 0 a o
  hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
    PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
      (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
      (fun o => fineMap L (partialField (inFine L o)
        (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o
  hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L L.μ.width a
  hJ1 : jacobiForm (landingArray L L.μ.width)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0
  hJ2 : jacobiForm (landingArray L L.μ.width)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0
  hBase : BaselineJ (landingArray L L.μ.width) (landingR L)
    (landingRecord L L.μ.width 0 L.μ.period.toNat (natRows L) (natCols L 0) L.w) L.M 0

section Derive

variable {L : LandingData}

set_option maxHeartbeats 1600000 in
/-- **`RowValueZero` from the row-value inputs.** -/
theorem rowValueZero_of_inputs (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (I : RowValueInputs L) (hw0 : 0 < L.w)
    (hwv : L.w < L.μ.width) : RowValueZero L L.μ.width 0 := by
  classical
  have hph' : L.μ.HasPhases ((L.μ.width : ℕ) : ℤ) (((0 : ℕ)) : ℤ) := Or.inr ⟨hW, hph⟩
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFacts hc hph'
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hc hph'
  obtain ⟨hDu₀, -⟩ := ordinary_fixed_units hc hph' L.μ.width L.M L.μ.period.toNat L.μ.width hrz rfl
    (natRows L) (natCols L 0) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
  have hD := isUnit_fine_fixedBlock L L.μ.width 0 L.μ.period.toNat hmix _ _ hDu₀
  have hs := phase_mem_lowP hc hph'
  have hl := landing_wholeLists hc hph'
  rw [← hBe, ← hCe] at hl
  have hm := fineMates_of_hasPhases hc hph'
  have hM3 : 3 ≤ L.M := L.span_ge
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  have hδ0 : 0 < L.δ := by unfold LandingData.δ; omega
  have hrpos : 0 < L.μ.period.toNat := by omega
  have hrange := landingRowValue_zero_range (L := L) (s := L.μ.width) (t := 0) (δ := L.δ) hmix hs hm
    hrpos hM3 (natRows L) (natCols L 0) L.w hl hD
    (by omega) (by omega) (by omega) (by unfold LandingData.δ; omega) hδ0 rfl
    I.hGpos I.hCut I.hPG I.hAdj I.hJ1 I.hJ2 I.hBase
  have h0 := hrange 0 (by omega)
  refine rowValueZero_of_record hmix (natRows L) (natCols L 0) hBe hCe L.w ?_ ?_
  · have hnl : ¬ ((L.μ.width : ℤ) < L.δ) := by unfold LandingData.δ; omega
    rw [if_neg hnl]
    unfold LandingData.δ
    push_cast
    ring
  · have hnl : ¬ (((L.μ.width : ℕ) : ℤ) < L.δ) := by unfold LandingData.δ; omega
    rw [if_neg hnl]
    simpa using h0

/-- **`EndpointLowEquation` conditional on the single structure `RowValueInputs`** at every
endpoint landing with `w > 0`. -/
theorem endpointLowEquation_of_inputs
    (hI : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → EndpointHyp L → 0 < L.w → RowValueInputs L) :
    EndpointLowEquation :=
  endpointLowEquation_of_rowValueZero fun n F H χ ψ L hb hy hw =>
    rowValueZero_of_inputs (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts
      (hI n F H χ ψ L hb hy hw) hw hy.w_lt

end Derive

end SkewRibbonRecognition
