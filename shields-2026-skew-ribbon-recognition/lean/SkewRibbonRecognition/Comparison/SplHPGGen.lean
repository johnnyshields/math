/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SplHPG2

/-!
# `hPG` at every ordinary endpoint landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the pure `PG` cutoff input
of the row-value inputs does not depend on the half-turn: it follows from the original mark, the
current equality and `LandingHNonzero` (`hPG_of_landing`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

/-- **The `hPG` field of the row-value inputs at an ordinary endpoint landing.** -/
theorem hPG_of_landing (o : OriginalMark L) (hcurE : CurrentEq L) (hc : L.μ.case = .a)
    (hW : L.μ.W.Nonempty) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width)
    (hH : LandingHNonzero L L.μ.width) :
    ∀ o' : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o' := by
  classical
  have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) := Or.inr ⟨hW, hph⟩
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have Hb := emptyBaselineHyp_of_current o hcurE hc hph'
  have hcur : LandingWaveCurrents L L.μ.width 0 μ := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing o hc hph' μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing o hc hph' μ hμ hfirst hcur
  obtain ⟨hPP, hGG⟩ := fineA_PPGG_zero_ordinary Hb d hk hH
  exact fun o' a _ _ => purePG_of_one hc hW hph o' a
    (purePGCutoffInput1_of_landing o hc hph' hwv μ hμ hfirst hcur hPP hGG o' a)

end SkewRibbonRecognition
