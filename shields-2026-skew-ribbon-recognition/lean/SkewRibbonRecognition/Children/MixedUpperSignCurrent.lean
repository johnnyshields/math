/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.PinchedRowValue
import SkewRibbonRecognition.Endpoints.KeyedRowReadout
import SkewRibbonRecognition.Endpoints.UpperWindow

/-!
# Mixed upper signs from the actual current

Formalizes `ph:mixed-upper-sign` in `shields-2026-skew-ribbon-recognition.tex`,
including both strict signs and the excluded endpoint.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

/-- `ph:mixed-upper-sign` at the actual comparison, including the endpoint exclusion. The upper
contacts belong to the actual legal upper mark, not to an independently chosen window. -/
theorem mixed_upper_sign_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} {a b : ℤ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hw : 0 < L.w) (hδ : 0 < L.δ) (hsδ : L.δ ≤ s) (htw : t ≤ L.w)
    (O : OriginalMark L) (hpO : O.ω.HasPhases b a) (hmix : O.ω.case.IsMixed) :
    (O.ω.case = .d → a < t ∧ (t : ℤ) < b) ∧
    (O.ω.case = .c → a < (s : ℤ) - L.δ ∧ (s : ℤ) - L.δ < b) ∧
    ¬ (s = L.μ.width ∧ t = 0) := by
  have hrow := rowValueZero_of_landingRowValue (landingRowValue_of_current_pinched hb hcur hc hW hp hδ)
  have hkey := keyed_row_zero_of_ordinary_value hc hW hp hδ hsδ htw hrow
  obtain ⟨hD, hC⟩ := mixed_upper_strict_of_keyed hW hc hp hδ hsδ htw O hpO hmix hkey
  refine ⟨hD, hC, ?_⟩
  rintro ⟨rfl, rfl⟩
  have hwv : (L.w : ℤ) < L.μ.width := by unfold LandingData.δ at hδ; omega
  exact false_of_mixed_upper L hW hp hδ O hmix
    (keyAdj_eq_of_rowValueZero hc hW hp hrow (by exact_mod_cast hw) hwv)

end SkewRibbonRecognition
