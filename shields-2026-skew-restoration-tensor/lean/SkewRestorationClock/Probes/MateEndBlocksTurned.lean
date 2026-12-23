/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateEndBlocksTurned.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.MateEndBlocks

/-!
# `hΔ` for the turned read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`, proof:
"The two end private blocks on the mate agree separately in each read").

The turned read of a padded inverse `L` is `antiT L`, a padded inverse of the same Toeplitz matrix
with the selected columns and rows exchanged and reversed (`IsPaddedInverse.antiT`).  The window
`[a, a + w]` of the turned read is the reversed window starting at `m - a - w` of the plain read
(`mem_winSel_map_rev`): the first private window of the turned read is the last of the plain one,
and conversely.  `mateEndBlocksTurned_of_windows` is `mateEndBlocks_of_windows` for `antiT L` with
the same hypotheses on the words, the cuts being those of `antiT L`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem winSel_start_congr {m a a' w : ℕ} (h : a = a') (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1))) :
    winSel a w hw S = winSel a' w hw' S := by
  subst h; rfl

/-- **A window of the turned read is a reversed window of the plain read.** -/
theorem mem_winSel_map_rev {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (x : Fin (w + 1)) :
    x ∈ winSel a w hw (S.map Fin.revPerm.toEmbedding) ↔
      Fin.rev x ∈ winSel (m - a - w) w (by omega) S := by
  rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_map_equiv]
  have : (Fin.revPerm.symm (winEmb a w hw x) : Fin (m + 1)) = winEmb (m - a - w) w (by omega) x.rev := by
    ext
    have hx := x.2
    simp [winEmb, Fin.val_rev, Fin.revPerm]
    omega
  rw [this]

/-- **Equal words on the first and last private windows give equal window selections** of the
proper board, rows and columns, at the first and last windows. -/
theorem endWindow_sel_eq {n : ℕ} (PH : Profile n) (K : Diagram) {p w M' : ℕ}
    (hw : w + 2 ≤ p) (hm : Prof.span PH = (M' + 1) * p + w)
    (h0 : PrivateWindowWords PH.cells K p w 0)
    (h1 : PrivateWindowWords PH.cells K p w M')
    (hwa : (w + 1) + M' * p + (p - w - 2 + 1) ≤ Prof.span PH + 1)
    (hwb : (w + 1) + 0 * p + (p - w - 2 + 1) ≤ Prof.span PH + 1) :
    winSel ((w + 1) + M' * p) (p - w - 2) hwa (Finset.univ.image (Prof.properCol PH)) =
      winSel ((w + 1) + 0 * p) (p - w - 2) hwb (Finset.univ.image (Prof.properCol PH)) ∧
    winSel ((w + 1) + M' * p) (p - w - 2) hwa (Finset.univ.image (Prof.properRow PH)) =
      winSel ((w + 1) + 0 * p) (p - w - 2) hwb (Finset.univ.image (Prof.properRow PH)) := by
  have hMp : (M' + 1) * p = M' * p + p := by ring
  constructor
  · ext x
    rw [mem_winSel_cols, mem_winSel_cols]
    have hx := x.2
    have e1 := h1 (w + 1 + x) (by omega) (by omega)
    have e0 := h0 (w + 1 + x) (by omega) (by omega)
    rw [show (w + 1) + M' * p + (x : ℕ) = M' * p + (w + 1 + x) by ring]
    rw [show (w + 1) + 0 * p + (x : ℕ) = 0 * p + (w + 1 + x) by ring]
    rw [e1.2, e0.2]
    constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
  · ext x
    rw [mem_winSel_rows, mem_winSel_rows]
    have hx := x.2
    have e1 := h1 (w + 1 + x) (by omega) (by omega)
    have e0 := h0 (w + 1 + x) (by omega) (by omega)
    rw [show (w + 1) + M' * p + (x : ℕ) = M' * p + (w + 1 + x) by ring]
    rw [show (w + 1) + 0 * p + (x : ℕ) = 0 * p + (w + 1 + x) by ring]
    rw [e1.1, e0.1]
    constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩

/-- **`hΔ` for the turned read from the cuts of `antiT L` and equal words on the end windows.** -/
theorem mateEndBlocksTurned_of_windows {n : ℕ} (PH : Profile n) (K : Diagram) {p w Mw : ℕ}
    (hw : w + 2 ≤ p) (hMw : 1 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (c1 : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (c2 : IsCut (antiT (Prof.properPaddedInverse PH)) p)
    (c3 : IsCut (antiT (Prof.properPaddedInverse PH)) ((w + 1) + (Mw - 1) * p))
    (c4 : IsCut (antiT (Prof.properPaddedInverse PH)) (Mw * p))
    (h0 : PrivateWindowWords PH.cells K p w 0)
    (h1 : PrivateWindowWords PH.cells K p w (Mw - 1)) :
    MateEndBlocksFromPairedSum (antiT (Prof.properPaddedInverse PH)) p w Mw := by
  intro v hv
  obtain ⟨M', rfl⟩ : ∃ M', Mw = M' + 1 := ⟨Mw - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at c3 h1 ⊢
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hwa : (w + 1) + M' * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  have hwb : (w + 1) + 0 * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  obtain ⟨sC, sR⟩ := endWindow_sel_eq PH K hw hm h0 h1 hwa hwb
  have hL : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) (antiT (Prof.properPaddedInverse PH))
      ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding) := by
    have := (Prof.isPaddedInverse_properPaddedInverse PH).antiT
    rwa [antiT_mulMat] at this
  have key : blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        ((w + 1) + M' * p) ((w + 1) + M' * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1) := by
    unfold projOp
    have eA : Prof.span PH - ((w + 1) + M' * p) - (p - w - 2) = (w + 1) + 0 * p := by omega
    have eB : Prof.span PH - ((w + 1) + 0 * p) - (p - w - 2) = (w + 1) + M' * p := by omega
    refine blk_projOpOf_congr_flags hL hwa hwb c3 ?_ (by simpa using c1) ?_ ?_ ?_ _
    · rw [show (w + 1) + M' * p + (p - w - 2 + 1) = (M' + 1) * p by omega]; exact c4
    · rw [show (w + 1) + 0 * p + (p - w - 2 + 1) = p by omega]; exact c2
    · ext x
      rw [mem_winSel_map_rev, mem_winSel_map_rev,
        winSel_start_congr eA _ hwb, winSel_start_congr eB _ hwa, sR]
    · ext x
      rw [mem_winSel_map_rev, mem_winSel_map_rev,
        winSel_start_congr eA _ hwb, winSel_start_congr eB _ hwa, sC]
  rw [key]

end SkewRestorationClock.Probes
