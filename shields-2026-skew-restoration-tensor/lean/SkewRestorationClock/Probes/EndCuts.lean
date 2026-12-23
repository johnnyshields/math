/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/EndCuts.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.NonribbonLayout
import SkewRestorationClock.Probes.HeadsEquiv
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Ribbon.HeadPop
import SkewRestorationClock.Ribbon.ChartStationary

/-!
# The end cuts of the mate for any outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`eq:samples`, `lem:paired`): "The two end heads are cut by `eq:samples` and
`lem:paired`."

For a proper legal chart `F = D ∘_ω E` of pitch `p`, width `w` and outer span `M`, the closed word of
`F` has height `1` at the positions `w` and `M p - 1` (`prop:two-slots` heights of the chart, the
first and the last diagonal of `D` being single cells).  The proper boards of `F` are cut at `w + 1`
and `M p`; by cut transfer (`lem:paired`) so are those of every connected Schur mate `H`.  No
hypothesis on `D` is used: `nonribbonEndCuts` is `NonribbonEndCuts`.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- **The end cuts of the mate from the heights of the source word.** -/
theorem endCuts_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hspan : Prof.span PF = M * p + w)
    (h1 : heightB PF.cells w = 1) (h2 : heightB PF.cells (M * p - 1) = 1) :
    IsCut (Prof.properPaddedInverse PH) (w + 1) ∧ IsCut (Prof.properPaddedInverse PH) (M * p) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  have hMp : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have c1 : IsCut (Prof.properPaddedInverse PF) (w + 1) :=
    isCut_properPadded PF (by omega) (by omega) (by simpa using h1)
  have c2 : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) := by
    refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span PF + 1 - (w + 1) = M * p := by omega
    rw [e]
    exact isCut_properPadded PF hMp (by omega) h2
  obtain ⟨t1, t2⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c1 c2
  obtain ⟨t3, -⟩ := cuts_at_end (hm ▸ Prof.properPaddedInverse PH) (M := M) (p := p) (w := w)
    hspan t1 t2
  exact ⟨(isCut_cast hm _).mp t1, (isCut_cast hm _).mp t3⟩

/-- **`NonribbonEndCuts`**: the mate board is cut at `w + 1` and at `M p` for every outer. -/
theorem nonribbonEndCuts : NonribbonEndCuts := by
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM'
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hspanP : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    rw [← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by
      rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by
      rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells u (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hD1 : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨e0, -, -⟩ := hfacts 0 (by omega)
  obtain ⟨e1, e2, -⟩ := hfacts M' (by omega)
  have hDfirst : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have hDlast : heightB χ.D M' = 1 := by
    have := heightB_pred hD1
    rwa [hM', Nat.add_sub_cancel] at this
  have hw1 : heightB PF.cells χ.ω.width = 1 := by
    rw [hhF _ (by omega)]
    have := e0
    simp only [zero_mul, zero_add] at this
    rw [← this]; exact hDfirst
  have hw2 : heightB PF.cells ((M' + 1) * p - 1) = 1 := by
    have hle : (M' + 1) * p - 1 ≤ Prof.span PF := by omega
    rw [hhF _ hle, ← e2, ← e1]; exact hDlast
  exact endCuts_of_heights PF PH hSch (M := M' + 1) (by omega) (by omega) hspanP hw1 hw2

/-- **`NonribbonPopulations`**: the initial head of the mate has two more labeled residues in its
support than the terminal head, for every outer. -/
theorem nonribbonPopulations : NonribbonPopulations :=
  nonribbonPopulations_of_cuts nonribbonEndCuts

/-- **`thm:pitch` from the head inclusions of the ribbon case, the layout inputs and the head
sandwich of the nonribbon case.** -/
theorem thmPitch_of_layout_sandwich (hsel : RibbonSelIncl) (hL : NonribbonLayout)
    (hS : NonribbonSandwich) : ThmPitch :=
  thmPitch_of_layout hsel hL hS nonribbonPopulations

end SkewRestorationClock.Ribbon
