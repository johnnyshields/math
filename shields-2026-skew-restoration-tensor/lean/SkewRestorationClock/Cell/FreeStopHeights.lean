/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopHeights.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSrc
import SkewRestorationClock.Cell.FreeStopCapsLoc
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Domino.CutHeight

/-!
# Free first and last internal heads force height one in the outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "The first and reflected last internal heads are free."

* The converse of `isCut_properPadded` is `Domino.heightB_of_isCut`: a cut of the proper padded inverse of
  a profile at `d` is height one of the closed word at `d - 1`.
* `free_heads_heights`: for a proper legal chart `χ` of pitch `p` and width `w` with outer `D` of length
  `M`, and a Schur mate `PH` of the source `PF`, if the mate board has the cuts at `p + w + 1` (the right
  end of the first internal head) and at `(M - 1) p` (the left end of the last internal head), then
  `H_D(1) = 1` and `H_D(M - 2) = 1`.  No hypothesis on the outer `D` is made.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix

/-- **Free first and last internal heads give height one at `1` and `M - 2` of the outer.** -/
theorem free_heads_heights {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF)
    (cR : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (χ.ω.width + 1)))
    (cL : IsCut (hm ▸ Prof.properPaddedInverse PH) ((span χ.D - 1) * p)) :
    heightB χ.D 1 = 1 ∧ heightB χ.D (span χ.D - 2) = 1 := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFb, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχb : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  have e1 : Prof.span PF + 1 - (p + (χ.ω.width + 1)) = (span χ.D - 1) * p := by
    have : span χ.D * p = (span χ.D - 1) * p + p := by
      obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
      rw [hM']; simp [Nat.add_mul]
    omega
  have e2 : Prof.span PF + 1 - (span χ.D - 1) * p = p + (χ.ω.width + 1) := by
    have : span χ.D * p = (span χ.D - 1) * p + p := by
      obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
      rw [hM']; simp [Nat.add_mul]
    omega
  have cR' : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (p + (χ.ω.width + 1)) :=
    isCut_antiT_of _ (by rw [e1]; exact cL)
  have cL' : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) ((span χ.D - 1) * p) :=
    isCut_antiT_of _ (by rw [e2]; exact cR)
  obtain ⟨sR, -⟩ := cutPair_transfer_back hFb hH h0F h0H hlF hlH hχb cR cR'
  obtain ⟨sL, -⟩ := cutPair_transfer_back hFb hH h0F h0H hlF hlH hχb cL cL'
  have hmp : span χ.D * p = (span χ.D - 1) * p + p := by
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    rw [hM']; simp [Nat.add_mul]
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have h1p : 1 * p ≤ (span χ.D - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hq1 := Domino.heightB_of_isCut PF (by omega) (by omega) sR
  have hq2 := Domino.heightB_of_isCut PF (by omega) (by omega) sL
  refine ⟨?_, ?_⟩
  · obtain ⟨f1, -, -⟩ := hfacts 1 (by omega)
    rw [show p + (χ.ω.width + 1) - 1 = 1 * p + χ.ω.width by omega,
      hhF _ (by omega), ← f1] at hq1
    exact hq1
  · obtain ⟨f1, f2, -⟩ := hfacts (span χ.D - 2) (by omega)
    have e4 : span χ.D - 2 + 1 = span χ.D - 1 := by omega
    rw [e4] at f2
    rw [hhF _ (by omega), ← f2, ← f1] at hq2
    exact hq2

/-- The height of any diagram at `0` is one. -/
theorem heightB_zero_eq_one (B : Diagram) : heightB B 0 = 1 := by
  simp [heightB, wordHeight_zero, wordY_zero, wordX]

/-- **`CapStarts` at the first head from free first and last internal heads.**  The ribbon hypothesis of
`capStarts_of_chart` is replaced by the cuts of the source boards at the windows `0`, `p`, `(M - 1) p`,
`M p` (`cutsF`, `cutsG`) and the mate cuts at the inner ends of the first and last internal heads, which
give the heights of the outer (`free_heads_heights`). -/
theorem capStarts_of_free_heads {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF)
    (cR : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (χ.ω.width + 1)))
    (cL : IsCut (hm ▸ Prof.properPaddedInverse PH) ((span χ.D - 1) * p))
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (ht : 1 < span χ.D) {s : Lambda} {d : ℕ} (hs : Prime s) (hCS : ColorSpan s d)
    (cutsF : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = 1 ∨ j = span χ.D - 1 ∨ j = span χ.D)) →
      IsCut (Prof.properPaddedInverse PF) t' ∧
        IsCut (Prof.properPaddedInverse PF) (t' + (χ.ω.width + 1)))
    (cutsG : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = 1 ∨ j = span χ.D - 1 ∨ j = span χ.D)) →
      IsCut (antiT (Prof.properPaddedInverse PF)) t' ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (t' + (χ.ω.width + 1)))
    (hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width → ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d')
    (hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') :
    CapStarts eF s p χ.ω.width 1 := by
  obtain ⟨h1, h2⟩ := free_heads_heights hχ hF' PF PH v hFeq hS hm cR cL
  have hconn : IsConnectedSkew χ.D := hχ.1.1
  have hpred := Words.heightB_pred hconn
  have hjh : heightB χ.D (1 - 1) = heightB χ.D 1 := by
    rw [Nat.sub_self, heightB_zero_eq_one, h1]
  have hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1) := by
    rw [hpred, show span χ.D - 1 - 1 = span χ.D - 2 by omega, h2]
  exact capStarts_of_chart_loc hχ hF' PF v hFeq hF eF heF hwF (t := 1) le_rfl ht hjh hjhR
    (by simpa using cutsF) (by simpa using cutsG) hs hCS hmaxP hmaxT

end SkewRestorationClock.Cell
