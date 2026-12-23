/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateEndBlocksChart.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.MateEndBlocks
import SkewRestorationClock.Probes.ChartEndWords

/-!
# `hΔ` for every mate of a proper legal chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof) with «Whole components and the two end windows» (`lem:windows`).

`mate_cut_of_heights`: a height `1` of the source at `d - 1` and at `span - d` makes `d` a cut of
the proper board of every Schur mate (`mate_cuts_of_source_cuts` with `isCut_properPadded`).

`mate_hDelta_of_chart_source`: for a `Setting` whose source is a proper legal chart, and an
occurrence whose cell diagram `K` is connected of span `p + w`, the greatest-displacement traces of
the first and last private blocks of the mate's projection agree (`MateEndBlocksFromPairedSum`).
The four cuts at the ends of the two end windows come from the heights `1` at the samples of the
composite source (`chart_facts`); the words of the two end windows are those of `K`
(`mate_endWords_of_chart_source`); `mateEndBlocks_of_windows` turns these into `hΔ`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- **A cut of the source at `d` is a cut of the mate's proper board** from the heights `1` at
`d - 1` and `span - d`. -/
theorem mate_cut_of_heights {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hS : P₁.schur = P₂.schur) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P₁) (hh1 : heightB P₁.cells (d - 1) = 1)
    (hh2 : heightB P₁.cells (Prof.span P₁ - d) = 1) :
    IsCut (Prof.properPaddedInverse P₂) d := by
  have cA : IsCut (Prof.properPaddedInverse P₁) d := isCut_properPadded P₁ hd1 hd hh1
  have cB : IsCut (Prof.properPaddedInverse P₁) (Prof.span P₁ + 1 - d) :=
    isCut_properPadded P₁ (by omega) (by omega) (by rwa [show Prof.span P₁ + 1 - d - 1 =
      Prof.span P₁ - d by omega])
  have tA : IsCut (antiT (Prof.properPaddedInverse P₁)) d := isCut_antiT_of _ (by omega) cB
  exact (mate_cuts_of_source_cuts P₁ P₂ hS cA tA).1

theorem mate_hDelta_of_chart_source {n₁ n₂ p w s M t : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w + 2 ≤ p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w) (ht : 1 ≤ t) (hs : s = t * p + χ.ω.width)
    {k : ℕ} (hk : k ≤ S.O₂.r) (hKc : IsConnectedSkew (S.cellOf k))
    (hKs : span (S.cellOf k) = p + w) :
    MateEndBlocksFromPairedSum (Prof.properPaddedInverse P₂) p w M := by
  have hWA := windows_of_chart_source_rows S hχ hch hper hwid hp hM (by omega) hps hN ht hs k hk
  have e1 := S.hM
  obtain rfl := profile_index_eq P₁ P₂ e1
  obtain ⟨r, rfl⟩ : ∃ r, n₁ = r + 1 := ⟨n₁ - 1, by have := setting_one_le_index S; omega⟩
  have hsp : Prof.span P₂ = Prof.span P₁ := (span_eq_of_schur_eq P₁ P₂ S.hM).symm
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp hM (by omega) hN
  have hspan : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have a1 := hfacts 0 (by omega)
  have a2 := hfacts (M - 1) (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D (M - 1) = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM] at this
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at a2 z2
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
  have c1 : IsCut (Prof.properPaddedInverse P₂) (w + 1) :=
    mate_cut_of_heights P₁ P₂ S.hM (by omega) (by omega) (by simpa using hw0)
      (by rw [show Prof.span P₁ - (w + 1) = (M' + 1) * p - 1 by omega]; exact hMm)
  have c2 : IsCut (Prof.properPaddedInverse P₂) p :=
    mate_cut_of_heights P₁ P₂ S.hM (by omega) (by omega) hp1 hsl
  have c3 : IsCut (Prof.properPaddedInverse P₂) ((w + 1) + M' * p) :=
    mate_cut_of_heights P₁ P₂ S.hM (by omega) (by omega)
      (by rw [show (w + 1) + M' * p - 1 = Prof.span P₁ - p by omega]; exact hsl)
      (by rw [show Prof.span P₁ - ((w + 1) + M' * p) = p - 1 by omega]; exact hp1)
  have c4 : IsCut (Prof.properPaddedInverse P₂) ((M' + 1) * p) :=
    mate_cut_of_heights P₁ P₂ S.hM (by omega) (by omega) hMm
      (by rw [show Prof.span P₁ - (M' + 1) * p = w by omega]; exact hw0)
  have hspH : span P₂.cells = (M' + 1) * p + w := by
    have : span P₂.cells = Prof.span P₂ := Prof.span_cells
    omega
  have hKp : p ≤ span (S.cellOf k) := by omega
  have hHp : p ≤ span P₂.cells := by omega
  obtain ⟨wf, wl⟩ := endWords_of_windowsAgree hKc P₂.isConnectedSkew_cells (by omega) hKp hHp hWA
  refine mateEndBlocks_of_windows P₂ (S.cellOf k) hw (by omega) (by omega) c1 c2
    (by simpa using c3) c4 ?_ ?_
  · intro r' hr1 hr2
    have := wf r' (by omega) hr2
    rw [zero_mul, zero_add]
    exact ⟨this.1.symm, this.2.symm⟩
  · intro r' hr1 hr2
    have := wl (p + w - r') (by omega) (by omega)
    rw [hKs, hspH, show p + w - (p + w - r') = r' by omega,
      show (M' + 1) * p + w - (p + w - r') = M' * p + r' by omega] at this
    simp only [Nat.add_sub_cancel]
    exact ⟨this.1.symm, this.2.symm⟩

end SkewRestorationClock.Probes
