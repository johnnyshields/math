/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedCross.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedChart
import SkewRestorationClock.Operators.MiddleCount

/-!
# The leading window of a source head has no cut inside

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`."

If both mate heads span the leading window `[t p, t p + d]` (`hspanp`, `hspanm`) then both corners of
the mate's window blocks are nonzero (`1/χ`), so by `source_mate_corner_data_win` both corners of the
source's window blocks are nonzero.  A nonzero corner has the column `t p` and the row `t p + d` in one
component (`corner_ne_zero_same_comp`), so every cut position strictly inside the window is crossed by
a pair (`cross_pos_of_same_comp`): `cross e q > 0` for `t p < q ≤ t p + d`, in the plus reading and,
for the turned pairing, in the minus reading (`source_cross_pos`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **No cut inside the leading window of the source, in both readings.** -/
theorem source_cross_pos (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (t : ℕ) (hm : Prof.span PH = Prof.span PF) {d : ℕ}
    (hcuts : WinCuts PF PH hm (t * p) (t * p + (d + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hd0 : 0 < d) (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    (∀ q, t * p < q → q ≤ t * p + d → 0 < cross e q) ∧
      (∀ q, t * p < q → q ≤ t * p + d → 0 < cross (turnPair e) q) := by
  obtain ⟨hpair, -⟩ := source_mate_corner_data_win p PF PH hS t hm hcuts hcuts0 hd0 hw
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, -, -⟩ := window_profile hd0 hw hH hcuts.2.1 hcuts.2.2.1 hp0 hpl hpstart
  obtain ⟨h0m, hml, hmstart⟩ := hspanm _ _ hH'
  obtain ⟨n', P', hs', hheadm, -, -⟩ :=
    window_profile hd0 hw hH' hcuts.2.2.2.1 hcuts.2.2.2.2 h0m hml hmstart
  have c1 := corner_of_spanning hhead
  have c2 := corner_of_spanning hheadm
  have n1 : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 := by
    rw [c1]; subst hs; exact inv_ne_zero (chi_ne_zero P hd0 rfl)
  have n2 : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0
      (Fin.last d) ≠ 0 := by
    rw [c2]; subst hs'; exact inv_ne_zero (chi_ne_zero P' hd0 rfl)
  have hF0 := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF0', h0F0', -⟩ := board_antiT hF0 (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1]; exact n1, by rw [h2]; exact n2⟩
    · exact ⟨by rw [h1]; exact n2, by rw [h2]; exact n1⟩
  refine ⟨fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_⟩
  · obtain ⟨c, c', hc, hc', hcomp⟩ := corner_ne_zero_same_comp hw hF0 e hne.1
    exact cross_pos_of_same_comp e hcomp (by omega) (by omega)
  · obtain ⟨c, c', hc, hc', hcomp⟩ := corner_ne_zero_same_comp hw hF0' (turnPair e) hne.2
    exact cross_pos_of_same_comp (turnPair e) hcomp (by omega) (by omega)

end SkewRestorationClock.Operators
