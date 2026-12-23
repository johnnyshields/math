/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.MateEndBlocksChart
import SkewRestorationClock.Probes.ParentCutsWitness

/-!
# Non-vacuity of `mateEndBlocks_of_windows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

At the source board of the width-zero pair (`p = 2`, `w = 0`, four windows, span `8`), the four cuts
of `mateEndBlocks_of_windows` follow from the heights `1` at the positions `0, 1, 6, 7`
(`mate_cut_of_heights` with the source as its own mate), and the words of the two end windows agree
(`decide`).  The conclusion is `hΔ` for the source, the equal first and last blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0S_end_data : heightB w0S 0 = 1 ∧ heightB w0S 7 = 1 ∧
    wordX w0S 7 = wordX w0S 1 ∧ wordY w0S 7 = wordY w0S 1 := by decide +kernel

section Abstract

variable {n₁ : ℕ} {P₁ : Profile n₁} (h₁ : cellProfile w0S = ⟨n₁, P₁⟩)

include h₁ in
/-- **`hΔ` at the source of the width-zero pair**, from the four cuts and the words of the two end
windows. -/
theorem w0_endBlocks_source :
    MateEndBlocksFromPairedSum (Prof.properPaddedInverse P₁) 2 0 4 := by
  have e1 := w0_n1 h₁
  subst e1
  obtain ⟨v, hv⟩ := w0_hv1 h₁
  have hs1 := w0_span1 h₁
  have hc : span P₁.cells = 8 := by rw [Prof.span_cells]; exact hs1
  have hH : ∀ k, k ≤ 7 → heightB P₁.cells k = heightB w0S k := by
    intro k hk
    rw [hv, heightB_translate P₁.isConnectedSkew_cells v (by omega)]
  obtain ⟨b0, b7, bx, by'⟩ := w0S_end_data
  obtain ⟨g1, g6⟩ := w0S_heights
  have hW : ∀ k, k ≤ 7 → wordX P₁.cells k = wordX w0S k ∧ wordY P₁.cells k = wordY w0S k := by
    intro k hk
    rw [hv, Operators.wordX_translate (v := v) P₁.isConnectedSkew_cells,
      Operators.wordY_translate (v := v) P₁.isConnectedSkew_cells]
    exact ⟨rfl, rfl⟩
  refine mateEndBlocks_of_windows P₁ P₁.cells (p := 2) (w := 0) (Mw := 4) (by norm_num)
    (by norm_num) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · exact mate_cut_of_heights P₁ P₁ rfl (by omega) (by omega) (by rw [hH 0 (by omega)]; exact b0)
      (by rw [hs1, hH 7 (by omega)]; exact b7)
  · exact mate_cut_of_heights P₁ P₁ rfl (by omega) (by omega) (by rw [hH 1 (by omega)]; exact g1)
      (by rw [hs1, hH 6 (by omega)]; exact g6)
  · exact mate_cut_of_heights P₁ P₁ rfl (by omega) (by omega) (by rw [hH 6 (by omega)]; exact g6)
      (by rw [hs1, hH 1 (by omega)]; exact g1)
  · exact mate_cut_of_heights P₁ P₁ rfl (by omega) (by omega) (by rw [hH 7 (by omega)]; exact b7)
      (by rw [hs1, hH 0 (by omega)]; exact b0)
  · intro r _ _; simp
  · intro r hr1 hr2
    obtain rfl : r = 1 := by omega
    have a := hW 7 (by omega)
    have b := hW 1 (by omega)
    refine ⟨?_, ?_⟩
    · rw [show (4 - 1) * 2 + 1 = 7 by norm_num, a.1, b.1]; exact bx
    · rw [show (4 - 1) * 2 + 1 = 7 by norm_num, a.2, b.2]; exact by'

end Abstract

end SkewRestorationClock.Probes
