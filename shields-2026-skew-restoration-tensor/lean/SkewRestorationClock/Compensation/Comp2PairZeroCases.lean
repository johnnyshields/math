/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairZeroCases.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairInputsFinal

/-!
# The zero-corner head: the plain and the turned deviation vanish together

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:head-split`: `B_i^+ = A + \lambda_i^+ E_0 + X_i`, `B_i^- = B + \lambda_i^- E_0 - X_i`; the paired
sum has the same row-deleted deviation as the source, which is zero).

* `headDev_turned_zero_of_pairedSum`: the turned counterpart of `headDev_zero_of_pairedSum`.
* `headDev_plain_iff_turned`: at every internal head of a Schur mate of a chart source the plain
  row-deleted deviation vanishes iff the turned one does (no cut, corner or window hypothesis).
* `ZeroCornerDevWin`, `DoublyFreeZeroCornerDev`: the zero-corner statement at a head with the two
  plain cuts and the windows of the mark, and its case in which the mirror window is a free square.
* `zeroCornerDevWin_of_cases`: the zero-corner statement is the covered-mirror clause
  (`CoveredOppositeDevZero`) together with the doubly free case.
* `zeroCornerDevWin_of_freeZero`: it follows from `FreeZeroCornerDev`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

/-- **The turned row deviation from the paired sum and the plain one.** -/
theorem headDev_turned_zero_of_pairedSum {M₁ M₂ p w j : ℕ}
    {L₁ : Matrix (Fin (M₁ + 1)) (Fin (M₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (M₂ + 1)) (Fin (M₂ + 1)) LambdaField}
    (h0 : PairedSumAt L₁ L₂ p w 0) (hj : PairedSumAt L₁ L₂ p w j)
    (hs : Cell.headDev L₁ p w j = 0) (hs' : Cell.headDev (antiT L₁) p w j = 0)
    (hp : Cell.headDev L₂ p w j = 0) : Cell.headDev (antiT L₂) p w j = 0 := by
  rw [headDev_zero_iff_rows] at hs hs' hp ⊢
  intro i hi k
  have a := congrFun (congrFun hj i) k
  have b := congrFun (congrFun h0 i) k
  have c := hs i hi k
  have d := hs' i hi k
  have e := hp i hi k
  simp only [Matrix.add_apply, Matrix.sub_apply, Nat.zero_mul] at a b c d e ⊢
  linear_combination a - b + c + d - e

/-- **Plain and turned row deviations vanish together** at an internal head of a Schur mate of a
chart source. -/
theorem headDev_plain_iff_turned {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHv : H = translate v PH.cells)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) :
    Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ↔
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width j = 0 := by
  classical
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hspH := span_mate_of_chart hχ hF hD hS PH v hHv
  have hmm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hw0 : 0 < Prof.span PF := by
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    rw [← hmm, hspH, hM']
    have : 1 ≤ p := by omega
    nlinarith
  obtain ⟨hs, hs'⟩ := source_headDev_zero (P₁ := PF) hχ.1 hχ.2 hch hj1 hjM
  have h0 := pairedSumAt_of_profiles hS' hmm hw0 p χ.ω.width 0
  have hj := pairedSumAt_of_profiles hS' hmm hw0 p χ.ω.width j
  exact ⟨fun h => headDev_turned_zero_of_pairedSum h0 hj hs hs' h,
    fun h => headDev_zero_of_pairedSum h0 hj hs hs' h⟩

/-- **The zero-corner clause at a head with the two plain cuts**, whatever the mirror window: with the
windows of the mark and a zero plain corner, the row-deleted deviation of the plain board vanishes. -/
def ZeroCornerDevWin : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **The doubly free case of `ZeroCornerDevWin`**: the mirror window is a free square too. -/
def DoublyFreeZeroCornerDev : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **The zero-corner clause is the covered-mirror clause and the doubly free case.** -/
theorem zeroCornerDevWin_of_cases (hC : CoveredOppositeDevZero) (hD : DoublyFreeZeroCornerDev) :
    ZeroCornerDevWin := by
  intro F χ p hχ hF hD' H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hz
  by_cases hmir : IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))
  · exact hD F χ p hχ hF hD' H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir.1 hmir.2 hz
  · exact hC F χ p hχ hF hD' H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir hz

/-- **`ZeroCornerDevWin` from `FreeZeroCornerDev`.** -/
theorem zeroCornerDevWin_of_freeZero (hZ : FreeZeroCornerDev) : ZeroCornerDevWin := by
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hz
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨z1, z2⟩ := zeroCorner_projCorners PH hsp hjM hwp c1 c2 hz
  exact hZ F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 hjM
    (hfree_of_cuts PH H v hHv hsp hwp hj1 hjM c1 c2) c1 c2 z1 z2

end SkewRestorationClock.Compensation
