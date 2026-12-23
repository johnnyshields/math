/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateEndBlocksNonribbon.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.MateEndBlocksTurned
import SkewRestorationClock.Probes.MateEndBlocksChart
import SkewRestorationClock.Domino.LemWindowsNonribbon

/-!
# `hΔ` for every Schur mate of a nonribbon chart source, in both reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`, proof)
with «Whole components and the two end windows» (`lem:windows`).

`mate_cuts_of_heights`: a height `1` of the source at `d - 1` and at `span - d` makes `d` a cut of
the proper board of every Schur mate and of its turn.

`mateEndBlocks_of_nonribbon_chart`: for a proper legal chart source with a nonribbon outer, the
single connected diagram `K` of span `p + w` of `lem:windows` (`lem_windows_prime_rows`) has
`WindowsAgree p K P₂.cells`, so the two end private windows of the mate carry the words of `K`, for
every Schur mate `P₂` and with no hypothesis on the occurrences of any `Setting`; the cuts at the
ends of the two windows come from the heights `1` at the samples of the composite source.  Hence the
equal end blocks `hΔ` of the plain and of the turned read.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- **A cut of the source at `d` is a cut of the mate's proper board and of its turn.** -/
theorem mate_cuts_of_heights {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hS : P₁.schur = P₂.schur) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P₁) (hh1 : heightB P₁.cells (d - 1) = 1)
    (hh2 : heightB P₁.cells (Prof.span P₁ - d) = 1) :
    IsCut (Prof.properPaddedInverse P₂) d ∧ IsCut (antiT (Prof.properPaddedInverse P₂)) d := by
  have cA : IsCut (Prof.properPaddedInverse P₁) d := isCut_properPadded P₁ hd1 hd hh1
  have cB : IsCut (Prof.properPaddedInverse P₁) (Prof.span P₁ + 1 - d) :=
    isCut_properPadded P₁ (by omega) (by omega) (by rwa [show Prof.span P₁ + 1 - d - 1 =
      Prof.span P₁ - d by omega])
  have tA : IsCut (antiT (Prof.properPaddedInverse P₁)) d := isCut_antiT_of _ (by omega) cB
  exact mate_cuts_of_source_cuts P₁ P₂ hS cA tA

/-- The four cuts at the ends of the first and last private windows, for a proper legal chart
source: of the mate's proper board and of its turn. -/
theorem chart_source_end_cuts {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 1 ≤ M') (hw : w + 2 ≤ p)
    (hN : SkewGluing.span P₁.cells = (M' + 1) * p + w) :
    (IsCut (Prof.properPaddedInverse P₂) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1)) ∧
      (IsCut (Prof.properPaddedInverse P₂) p ∧ IsCut (antiT (Prof.properPaddedInverse P₂)) p) ∧
      (IsCut (Prof.properPaddedInverse P₂) ((w + 1) + M' * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) ((w + 1) + M' * p)) ∧
      (IsCut (Prof.properPaddedInverse P₂) ((M' + 1) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) ((M' + 1) * p)) := by
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp (by omega : 2 ≤ M' + 1) (by omega) hN
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have a1 := hfacts 0 (by omega)
  have a2 := hfacts M' (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hw0 : heightB P₁.cells w = 1 := by
    have := a1.1.symm.trans z1; simpa using this
  have hp1 : heightB P₁.cells (p - 1) = 1 := by
    have h0 : heightB P₁.cells (0 * p + w) = 1 := a1.1.symm.trans z1
    have h1 := a1.2.1.symm.trans h0
    rwa [show (0 + 1) * p - 1 = p - 1 by omega] at h1
  have hsl : heightB P₁.cells (Prof.span P₁ - p) = 1 := by
    rw [show Prof.span P₁ - p = M' * p + w by omega, ← a2.1]; exact z2
  have hMm : heightB P₁.cells ((M' + 1) * p - 1) = 1 := by
    have h1 := a2.2.1.symm.trans (a2.1.symm.trans z2)
    rwa [show (M' + 1) * p - 1 = M' * p + p - 1 by omega] at h1 ⊢
  refine ⟨mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) (by simpa using hw0)
      (by rw [show Prof.span P₁ - (w + 1) = (M' + 1) * p - 1 by omega]; exact hMm),
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) hp1 hsl,
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega)
      (by rw [show (w + 1) + M' * p - 1 = Prof.span P₁ - p by omega]; exact hsl)
      (by rw [show Prof.span P₁ - ((w + 1) + M' * p) = p - 1 by omega]; exact hp1),
    mate_cuts_of_heights P₁ P₂ hS (by omega) (by omega) hMm
      (by rw [show Prof.span P₁ - (M' + 1) * p = w by omega]; exact hw0)⟩

/-- **`hΔ` for every Schur mate of a nonribbon chart source, plain and turned.** -/
theorem mateEndBlocks_of_nonribbon_chart {r₁ r₂ p w M : ℕ} {P₁ : Profile (r₁ + 1)}
    {P₂ : Profile (r₂ + 1)} (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w + 2 ≤ p) (hspD : span χ.D = M)
    (hN : SkewGluing.span P₁.cells = M * p + w) (hD : ¬ IsRibbon χ.D)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k)) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧ WindowsAgree p K P₂.cells ∧
      MateEndBlocksFromPairedSum (Prof.properPaddedInverse P₂) p w M ∧
      MateEndBlocksFromPairedSum (antiT (Prof.properPaddedInverse P₂)) p w M := by
  have hr : r₁ = r₂ := by have := profile_index_eq P₁ P₂ hS; omega
  subst hr
  obtain ⟨⟨A, B, h0, hl⟩, -⟩ := Domino.lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
  obtain ⟨S, -, -, K, hKc, hKs, hKW, -⟩ := lem_windows_prime_rows hS hχ hch hper hwid hp hM
    (by omega) hspD h0 hl (hIH A B h0 hl)
  refine ⟨K, hKc, hKs, hKW, ?_⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hsp : Prof.span P₂ = Prof.span P₁ := (span_eq_of_schur_eq P₁ P₂ hS).symm
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have hspH : span P₂.cells = (M' + 1) * p + w := by
    have : span P₂.cells = Prof.span P₂ := Prof.span_cells
    omega
  obtain ⟨⟨c1, t1⟩, ⟨c2, t2⟩, ⟨c3, t3⟩, ⟨c4, t4⟩⟩ :=
    chart_source_end_cuts hS hχ hch hper hwid hp (by omega) hw hN
  have hKp : p ≤ span K := by omega
  have hHp : p ≤ span P₂.cells := by omega
  obtain ⟨wf, wl⟩ := endWords_of_windowsAgree hKc P₂.isConnectedSkew_cells (by omega) hKp hHp hKW
  have hp0 : PrivateWindowWords P₂.cells K p w 0 := by
    intro r' hr1 hr2
    have := wf r' (by omega) hr2
    rw [zero_mul, zero_add]
    exact ⟨this.1.symm, this.2.symm⟩
  have hp1 : PrivateWindowWords P₂.cells K p w M' := by
    intro r' hr1 hr2
    have := wl (p + w - r') (by omega) (by omega)
    rw [hKs, hspH, show p + w - (p + w - r') = r' by omega,
      show (M' + 1) * p + w - (p + w - r') = M' * p + r' by omega] at this
    exact ⟨this.1.symm, this.2.symm⟩
  constructor
  · exact mateEndBlocks_of_windows P₂ K hw (by omega) (by omega) c1 c2 (by simpa using c3) c4 hp0
      (by simpa using hp1)
  · exact mateEndBlocksTurned_of_windows P₂ K hw (by omega) (by omega) t1 t2 (by simpa using t3) t4
      hp0 (by simpa using hp1)

end SkewRestorationClock.Probes
