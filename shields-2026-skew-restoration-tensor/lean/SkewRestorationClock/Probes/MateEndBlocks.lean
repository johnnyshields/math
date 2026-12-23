/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateEndBlocks.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.NoLargeEnds
import SkewRestorationClock.Ribbon.WindowFlags
import SkewRestorationClock.Ribbon.WindowLists

/-!
# The end blocks of the mate's projection from the words of the two end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`, proof:
"The outside cuts localize both triangular multiplications"; "The two end private blocks on the
mate agree separately in each read by `lem:windows`: they are the same private word of \(K\) with
the same gauges").

For a padded inverse `L` of `M_H` with cuts at both ends of a window `[a, a + w]`, the principal
block of the projection `P = M_{1/U} L M_V` on the window is `M^{(w)}_{1/U} L[J, J] M^{(w)}_V`
(`Operators.blk_projOpOf`), and `L[J, J]` is the padded inverse of the local Toeplitz square on the
window selections (`Operators.isPaddedInverse_blk`).  The multipliers `U`, `V` are those of the
board, the same at every window; two windows with the same selections therefore have the same block
(`Ribbon.blk_projOpOf_congr_flags`).

`mateEndBlocks_of_windows`: if the proper board of a profile has the cuts at both ends of the first
and of the last private window, and both windows carry the same words, then the traces of the
greatest-displacement blocks agree: this is `MateEndBlocksFromPairedSum` (the premise `hΔ` of
`privateReturnFinal_nolarge`).  The selections of the window of the proper board are read off from
the words (`Ribbon.mem_winSel_rows`, `Ribbon.mem_winSel_cols`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **Equal words on the first and last private windows, and the four cuts, give `hΔ`.** -/
theorem mateEndBlocks_of_windows {n : ℕ} (PH : Profile n) (K : Diagram) {p w Mw : ℕ}
    (hw : w + 2 ≤ p) (hMw : 1 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (c1 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (c2 : IsCut (Prof.properPaddedInverse PH) p)
    (c3 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + (Mw - 1) * p))
    (c4 : IsCut (Prof.properPaddedInverse PH) (Mw * p))
    (h0 : PrivateWindowWords PH.cells K p w 0)
    (h1 : PrivateWindowWords PH.cells K p w (Mw - 1)) :
    MateEndBlocksFromPairedSum (Prof.properPaddedInverse PH) p w Mw := by
  intro v hv
  obtain ⟨M', rfl⟩ : ∃ M', Mw = M' + 1 := ⟨Mw - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at c3 h1 ⊢
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hwin : ∀ i, i = 0 ∨ i = M' → (w + 1) + i * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by
    intro i hi
    rcases hi with rfl | rfl <;> omega
  have hwa := hwin M' (Or.inr rfl)
  have hwb := hwin 0 (Or.inl rfl)
  have key : blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        ((w + 1) + M' * p) ((w + 1) + M' * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1) := by
    unfold projOp
    refine blk_projOpOf_congr_flags (Prof.isPaddedInverse_properPaddedInverse PH) hwa hwb
      c3 ?_ (by simpa using c1) ?_ ?_ ?_ _
    · rw [show (w + 1) + M' * p + (p - w - 2 + 1) = (M' + 1) * p by omega]; exact c4
    · rw [show (w + 1) + 0 * p + (p - w - 2 + 1) = p by omega]; exact c2
    · ext x
      rw [mem_winSel_cols, mem_winSel_cols]
      have hx := x.2
      have e1 := h1 (w + 1 + x) (by omega) (by omega)
      have e0 := h0 (w + 1 + x) (by omega) (by omega)
      rw [show (w + 1) + M' * p + (x : ℕ) = M' * p + (w + 1 + x) by ring] at *
      rw [show (w + 1) + 0 * p + (x : ℕ) = 0 * p + (w + 1 + x) by ring] at *
      rw [e1.2, e0.2]
      constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
    · ext x
      rw [mem_winSel_rows, mem_winSel_rows]
      have hx := x.2
      have e1 := h1 (w + 1 + x) (by omega) (by omega)
      have e0 := h0 (w + 1 + x) (by omega) (by omega)
      rw [show (w + 1) + M' * p + (x : ℕ) = M' * p + (w + 1 + x) by ring] at *
      rw [show (w + 1) + 0 * p + (x : ℕ) = 0 * p + (w + 1 + x) by ring] at *
      rw [e1.1, e0.1]
      constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
  rw [key]

end SkewRestorationClock.Probes
