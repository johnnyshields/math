/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/WinCutsCalibrated.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Probes.LayoutReading

/-!
# The window cuts of the two readings from the cuts of the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`: "Every free head has both cuts").

`WinCut P p w j` is the cut of the reading `P` at the start `j p + w + 1` of the window `I_j`: the
`hcut` field of `ReadingLayout`, required at every window not strictly inside an interval.  From
`FreeHeadCuts` of the proper board of the mate over the large intervals:

* `winCut_forward_of_cuts`: the forward reading has it at every window `j` with `j < M` that no
  interval `[a, a + l)` contains: a free window by its end cut, the window `j = a + l` after an interval
  by the cut at `B + 1`;
* `winCut_turned_of_cuts`: the turned reading has it at every window that no turned interval contains:
  the cut of the turned board at `j p + w + 1` is the start cut of the head `M - j` of the board
  (`isCut_antiT_of`), a free head's start cut or the opening `a p` of an interval.

`winCut_chart_source`, `winCut_chart_source_noncell` combine these with `freeHeadCuts_chart_source`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

theorem winCut_forward_of_cuts {n p w M : ℕ} {P : Profile n}
    (hFC : FreeHeadCuts (Prof.properPaddedInverse P) p w M
      (fun i => ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l)) {j : ℕ} (hj : j + 1 ≤ M)
    (hnot : ∀ a l, LargeComp P p w a l → ¬ (a ≤ j ∧ j < a + l)) :
    WinCut (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) p w j := by
  by_cases hc : ∃ a l, LargeComp P p w a l ∧ a ≤ j ∧ j ≤ a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hc
    have hjeq : j = a + l := by
      by_contra hne
      exact hnot a l hl ⟨h1, by omega⟩
    have hcut := (hcutH_of_largeComp P p w a l hl).2
    have e : a * p + (l * p + w + 1) = j * p + (w + 1) := by
      rw [hjeq, Nat.add_mul]; ring
    rw [e] at hcut
    exact fun k l' hk hl' => ext_cut_proj _ jtSeries hcut k l' hk hl'
  · have hcut := (hFC j (by omega) hc).2
    exact fun k l' hk hl' => ext_cut_proj _ jtSeries hcut k l' hk hl'

theorem winCut_turned_of_cuts {n p w M : ℕ} {P : Profile n} (hp : 0 < p) (hwp : w < p)
    (hsp : Prof.span P = M * p + w)
    (hFC : FreeHeadCuts (Prof.properPaddedInverse P) p w M
      (fun i => ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l)) {j : ℕ} (hj : j + 1 ≤ M)
    (hnot : ∀ a l, LargeComp P.rotate p w a l → ¬ (a ≤ j ∧ j < a + l)) :
    WinCut (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) p w j := by
  have hstart : IsCut (Prof.properPaddedInverse P) ((M - j) * p) := by
    by_cases hc : ∃ a l, LargeComp P p w a l ∧ a ≤ M - j ∧ M - j ≤ a + l
    · obtain ⟨a, l, hl, h1, h2⟩ := hc
      have hai : a = M - j := by
        by_contra hne
        have hr : LargeComp P.rotate.rotate p w a l := by rw [Profile.rotate_rotate]; exact hl
        obtain ⟨-, hrot⟩ := largeComp_rotate (P₂ := P.rotate) (M := M) (by
          rw [Domino.span_rotate_eq]; exact hsp) hr
        exact hnot _ _ hrot ⟨by omega, by omega⟩
      rw [← hai]
      exact (hcutH_of_largeComp P p w a l hl).1
    · exact (hFC (M - j) (by omega) hc).1
  have hd : j * p + (w + 1) ≤ Prof.span P + 1 := by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e : Prof.span P + 1 - (j * p + (w + 1)) = (M - j) * p := by
    have : (j + (M - j)) * p = j * p + (M - j) * p := by ring
    rw [show j + (M - j) = M by omega] at this
    omega
  have hcut := isCut_antiT_of (Prof.properPaddedInverse P) hd (by rw [e]; exact hstart)
  exact fun k l' hk hl' => ext_cut_proj _ jtSeries hcut k l' hk hl'

/-- **The window cuts of both readings for a chart source and any Schur mate.** -/
theorem winCut_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) :
    (∀ j, j + 1 ≤ M → (∀ a l, LargeComp P₂ p w a l → ¬ (a ≤ j ∧ j < a + l)) →
      WinCut (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p w j) ∧
    (∀ j, j + 1 ≤ M → (∀ a l, LargeComp P₂.rotate p w a l → ¬ (a ≤ j ∧ j < a + l)) →
      WinCut (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p w j) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w := (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hFC := freeHeadCuts_chart_source hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
  exact ⟨fun j hj hn => winCut_forward_of_cuts hFC hj hn,
    fun j hj hn => winCut_turned_of_cuts (by omega) hwp hspP₂ hFC hj hn⟩

end SkewRestorationClock.Grid
