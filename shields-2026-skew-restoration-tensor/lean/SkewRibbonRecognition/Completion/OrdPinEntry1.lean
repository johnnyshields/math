-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinDualDet
import SkewRibbonRecognition.Comparison.OrdPinDualTheta
import SkewRibbonRecognition.Completion.CaseBLanding
import SkewRibbonRecognition.Completion.OppositeDualityReduction

/-!
# The first response of the antitranspose, as a coframe sum

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:transpose`: step 1
of the per-entry identity.  The denominator entry of the neutral first response of `L.anti` is

`F₁(g) = ∑_{x ∈ X†} cf†_x h†(x - (g - δ)) / cf†(r + t)`

with `cf†` the left coframe of the antitranspose profile at the dual alphabet.

* `landingF₁N_inl`, `landingF₁N_inr`, `landingF₁N_anti_inr`.

Hypotheses: `DualDetInputs` (the corner determinant `hR` of `rotate J` at the neutral alphabet, and
`cf†(r + t) ≠ 0`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- The numerator entries of the neutral first response are the first coefficients of `Λ_{p - δ}`. -/
theorem landingF₁N_inl (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) :
    landingF₁N L s t σ (.inl p) =
      PowerSeries.coeff 1 (Comparison.lambdaSeries (chartAlphabet (landingNeutralP L) (landingBaseG L s t))
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (p.val - L.δ)) := rfl

/-- The denominator entries are the first coefficients of `Θ_{g - δ}`. -/
theorem landingF₁N_inr (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) :
    landingF₁N L s t σ (.inr g) =
      PowerSeries.coeff 1 (Comparison.thetaSeries (chartAlphabet (landingNeutralP L) (landingBaseG L s t))
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (g.val - L.δ)) := rfl

/-- **The denominator entries of the antitranspose, as a coframe sum.** -/
theorem landingF₁N_anti_inr (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t)
    (σ' : Fin (landingRows (L.anti hW)).card) (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) :
    landingF₁N (L.anti hW) t s σ' (.inr g) =
      (∑ x ∈ betaX (antitranspose L.μ.E),
        dualCf hW s t x * dualAlphabet hW s t (x - (g.val - (L.anti hW).δ))) /
        dualCf hW s t ((L.μ.period.toNat : ℤ) + t) := by
  classical
  obtain ⟨hc', hph', hW', hE, hp, hw⟩ := anti_facts hW hca hph
  obtain ⟨hB, hC⟩ := landing_lists_eqB hc' hph' hW'
  have flags := dualFlags_of_inputs hW hca hph hin
  have hrz : (((L.anti hW).μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    rw [hp]; exact Int.toNat_of_nonneg (by have := (period_span L.legal).1; omega)
  have hpt : (L.anti hW).μ.period.toNat = L.μ.period.toNat := by rw [hp]
  have hcf : dualCf hW s t ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t) ≠ 0 := hin.hcf0
  rw [landingF₁N_inr, ← hB, ← hC]
  have nl := natListFactsB' hc' hph' hW'
  have hBinj : Function.Injective (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) := fun a b h => by
    have h' : ((natRows (L.anti hW) a : ℕ) : ℤ) = ((natRows (L.anti hW) b : ℕ) : ℤ) := h
    exact nl.hBinj (by exact_mod_cast h')
  obtain ⟨A, Bs, hA, hBs, hd1, hd2, hX⟩ := dual_rows_partition L.legal hW hca hph
  have himg := natRows_image (L.anti hW) nl.hBset
  have hA' : A = Finset.univ.image (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) := by
    rw [himg, hA]; rw [hE, hp]
  have hBim : Finset.univ.image (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) =
      (betaX (antitranspose L.μ.E)).filter (fun x => 0 < x ∧ x < L.μ.period) := by
    rw [← hA', hA]
  have hcf' : dualCf hW s t (L.μ.period + t) ≠ 0 := by rw [← hrz]; exact hcf
  have key := dual_coframe_sum L.legal hW hca hph (dualAlphabet hW s t)
    (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)) (fun c => ((natCols (L.anti hW) s c : ℕ) : ℤ))
    hBinj hBim (dualCf hW s t) hcf'
    (fun b => by
      have := flags.hL1' hcf b
      rw [hrz, hpt] at this
      exact this)
    (fun b => by
      have := flags.hL0' hcf b
      rw [hrz, hpt, hw] at this
      exact this)
    (g.val - (L.anti hW).δ)
  have hr2 : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by rw [← hpt]; exact hrz
  rw [hr2, hpt, eq_div_iff hcf']
  rw [mul_comm]
  exact key

end SkewRibbonRecognition
