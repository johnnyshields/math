-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueOneIn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueOneIn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueOneIn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueInputs

/-!
# The order-one row value of an endpoint landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:row-value`: the row-value inputs give
the row record at \(\beta = w\) for \(0 \le n \le M - 2\) (`landingRowValue_zero_range`); at
\(n = 1\) this is \([u^1] L_w = -G'_{r+\delta}\) at the native lists (`rowValueOne_of_inputs`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **The order-one row value** `[u¹] L_w = -G'_{r+δ}` at the native lists. -/
theorem rowValueOne_of_inputs (I : RowValueInputs L) (hw0 : 0 < L.w) (hwv : L.w < L.μ.width) :
    PowerSeries.coeff 1 (rowRecordAt (landingBaseAlphabet L L.μ.width 0) L.μ.period.toNat
        (L.μ.width : ℤ) (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ)) (L.w : ℤ))
      = -(landingBaseG L L.μ.width 0).coeff (((L.μ.period + L.μ.width : ℤ)) - L.w).toNat := by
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
  have h1 := hrange 1 (by omega)
  unfold landingRecord at h1
  rw [fineMap_fineGz (s := L.μ.width) hmix] at h1
  rw [h1]
  have e : ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + L.δ + ((0 : ℕ) : ℤ))
      = (L.μ.period + L.μ.width : ℤ) - L.w := by
    unfold LandingData.δ; push_cast; rw [hrz]; ring
  rw [e, if_pos (by omega)]

end SkewRibbonRecognition
