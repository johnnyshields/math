/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2MiddleCount
import SkewRestorationClock.Operators.TiedMiddleDelta

/-!
# The end traces of the mate's middle windows, with the cut positivity of the leading window as an input

`lem_tied_hDelta_cross` is `lem_tied_hDelta` with `hcross` in place of `0 < d` and the tied signature.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The end traces of the mate's middle windows agree, given the end ranks.** -/
theorem lem_tied_hDelta_cross {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (hcross : (∀ q, t * p < q → q ≤ t * p + d → 0 < cross eF q) ∧
      (∀ q, t * p < q → q ≤ t * p + d → 0 < cross (turnPair eF) q))
    -- the end ranks of the mate's middle windows agree
    (hrank : Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
      Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1))) :
    ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)) := by
  obtain ⟨CH, IH, hH, h0H, hlH, ⟨c1, c2, c3, c4⟩, hcnt⟩ := lem_tied_middle_counts_cross hchart hF' hD PF PH v
    hFeq hS hm ht1 ht hw' hnosp hcutM hwfull eF he hweak hcross
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  have hmM : Prof.span PF = span χ.D * p + χ.ω.width := by
    obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmw : Prof.span PF + 1 - (d + 1 + span χ.D * p + (w' + 1)) = d + 1 := by omega
  have hw1 : d + 1 + 0 * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hw2 : d + 1 + span χ.D * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hb1 := fun c => balanced_of_isCut heH hwH hH c1 c
  have hb2 := fun c => balanced_of_isCut heH hwH hH c2 c
  have hb3 := fun c => balanced_of_isCut heH hwH hH c3 c
  have hb4 := fun c => balanced_of_isCut heH hwH hH c4 c
  refine blk_trace_shift_eq_of_counts hH h0H hlH eH heH hwH (a := d + 1 + 0 * p)
    (a' := d + 1 + span χ.D * p) (w := w') hw1 hw2 (by simpa using c1) (by simpa using c2) c3 c4
    ?_ hrank
  intro s hs0
  obtain ⟨n, hn, h1, h2⟩ := hcnt eH heH hwH s hs0
  have hturn := card_turn_window_any heH hwH hs0 (x₀ := d + 1 + span χ.D * p)
    (x₁ := d + 1 + span χ.D * p + (w' + 1)) (by omega) (by omega)
    (fun c hc => hb3 c hc) (fun c hc => hb4 c hc)
  rw [show Prof.span PF + 1 - (d + 1 + span χ.D * p + (w' + 1)) = d + 1 by omega,
    show Prof.span PF + 1 - (d + 1 + span χ.D * p) = d + 1 + (w' + 1) by omega] at hturn
  have e1 : χ.ω.width - d = d + 1 + w' + 1 := by omega
  rw [e1] at h1 h2
  simp only [zero_mul, add_zero]
  rw [← hturn]
  have e2 : d + 1 + w' + 1 = d + 1 + (w' + 1) := by omega
  rw [e2] at h1 h2
  rw [h1, h2]

end SkewRestorationClock.Operators
