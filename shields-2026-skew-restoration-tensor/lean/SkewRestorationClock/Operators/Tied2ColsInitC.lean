/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ColsInitC.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2RowsInitC

/-!
# The columns of a tied window lie among the columns of the initial window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the literal flags ... are contained in the initial support pair", for the
columns of the leading interval.

`tied_cols_init_corner`: for a window `[s p, s p + d]` (`d > 0`) of the mate that spans in both readings
with equal corners, with the cuts of the four boards at its ends and at `[0, d]`, the selected columns of
the window at `s p` other than `0` are selected columns of the initial window, in the plus reading and in
the turned reading.  This is `win_cols_init_b` on the boards themselves, with the equal terminal Schur
complements of the two window profiles read off the equal corners and the source residue from the
first-row inclusions of `lem:include`.  No chart and no associate colors are involved.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The leading columns of a tied window lie among those of the initial window.** -/
theorem tied_cols_init_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p d s : ℕ} (hd0 : 0 < d)
    (hm : Prof.span PH = Prof.span PF)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1)
    (wcs : WinCuts PF PH hm (s * p) (s * p + (d + 1))) (wc0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hcor : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0 (Fin.last d))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (s * p) d hws CH →
        winEmb 0 d (by omega) x ∈ CH) ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (s * p) d hws (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 d (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  intro CH0 IH0 hH0
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hH0 hH
  rw [e1, e2]
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  obtain ⟨n1, P1, hP1, hh1, hC1, hI1⟩ := window_profile_of_corner hd0 hws hH wcs.2.1 wcs.2.2.1 hcs
  obtain ⟨n1', P1', hP1', hh1', hC1', hI1'⟩ :=
    window_profile_of_corner hd0 hws hH' wcs.2.2.2.1 wcs.2.2.2.2 hcsm
  have hχ0 : coeff d (valueV d (hP1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff d (valueV d (hP1' ▸ Prof.properPaddedInverse P1') jtSeries) := by
    have h := hcor
    rw [corner_of_spanning hh1, corner_of_spanning hh1'] at h
    exact inv_injective h
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id wcs
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id wc0
  obtain ⟨i1, i3⟩ := hsrcIncl CF IF hF
  have hZ : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse PF) (s * p) d ι := fun c ι hι =>
    sourceResidueRow_of_first_b hd0 hws hF h0F hlF cF cF' f0' cFa cFa' f0a' i1 i3 ι c hι
      (fun j => first_row_sum_simplePole hd0 hws hF hF' h0F h0F' cF cF' f0' cFa cFa' f0a' ι c hι j)
  have wc0' : WinCuts PF PH hm 0 (d + 1) := by simpa using wc0
  have key := win_cols_init_b (a := s * p) (w := d) (LF := Prof.properPaddedInverse PF)
    (LH := hm ▸ Prof.properPaddedInverse PH) hF hH h0F h0H hlF hlH hK P1 P1' hP1 hP1' hd0 wcs wc0'
    hws hC1 hI1 hC1' hI1' hχ0 hZ
  obtain ⟨k1, k2⟩ := key
  refine ⟨fun x hx0 hx => ?_, fun x hx0 hx => ?_⟩
  · have hx' : x ∈ insert 0 (Prof.selC P1 d) := by rw [← hC1]; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · exact k1 x h
  · have hx' : x ∈ insert 0 (Prof.selC P1' d) := by rw [← hC1']; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · exact k2 x h

end SkewRestorationClock.Operators
