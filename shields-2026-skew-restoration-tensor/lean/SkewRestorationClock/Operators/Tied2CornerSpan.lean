/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CornerSpan.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedCross

/-!
# The corners of a spanning tied window are nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "both largest signatures are the same positive color of span `d`".

`corner_ne_zero_of_span`: if both mate readings span the window `[t p, t p + d]` (the tied
signature `hspanp`, `hspanm`), the corner of the window block of each reading is nonzero: the block is
the full padded inverse of a profile of span `d`, whose corner is the inverse of its terminal Schur
complement (`corner_of_spanning`, `chi_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The corners of the spanning windows of the two mate readings are nonzero.** -/
theorem corner_ne_zero_of_span {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p t d : ℕ} (hd0 : 0 < d)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (hcuts : WinCuts PF PH hm (t * p) (t * p + (d + 1)))
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH')) :
    blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, -, -⟩ := window_profile hd0 hw hH hcuts.2.1 hcuts.2.2.1 hp0 hpl hpstart
  obtain ⟨h0m, hml, hmstart⟩ := hspanm _ _ hH'
  obtain ⟨n', P', hs', hheadm, -, -⟩ :=
    window_profile hd0 hw hH' hcuts.2.2.2.1 hcuts.2.2.2.2 h0m hml hmstart
  have c1 := corner_of_spanning hhead
  have c2 := corner_of_spanning hheadm
  refine ⟨?_, ?_⟩
  · rw [c1]; subst hs; exact inv_ne_zero (chi_ne_zero P hd0 rfl)
  · rw [c2]; subst hs'; exact inv_ne_zero (chi_ne_zero P' hd0 rfl)

end SkewRestorationClock.Operators
