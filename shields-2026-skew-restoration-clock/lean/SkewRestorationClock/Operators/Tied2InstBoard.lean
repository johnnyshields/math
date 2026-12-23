/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstChart
import SkewRestorationClock.Operators.Tied2Hsep

/-!
# The hypotheses of `lem_tied_chart_final'` at the smallest tied instance

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): non-vacuity.

The source is `tiedProfile` (pitch `4`, `M = 2`, `w = 3`, span `11`) and the mate is the source itself
(`PH = PF`, `hS` and `hm` are `rfl`).  At the head `t = 1` and `d = 1`:

* the source word has height `1` at `5`, so the four boards have a cut at `6 = t p + d + 1`
  (`hcutM`) and the diagonal block of the window `[4, 7]` has corner `0` in both readings (`hnosp`);
* the proper selections of the source are the columns `{2, 4, 6, 8, 10}` and the rows
  `{3, 5, 7, 9, 10}`, so the window `[4, 5]` has the column `4`, the row `5` and no other
  selection in either reading (`hspanp`, `hspanm`);
* a profile of span `1` is one row, with Schur function `h_1` (`hassoc`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem tiedProfile_span : Prof.span tiedProfile = 11 := by decide +kernel

theorem tiedProfile_height : heightB tiedProfile.cells 5 = 1 := by decide +kernel

/-- The four boards of the source have a cut at `6`. -/
theorem tiedProfile_cuts :
    (IsCut (Prof.properPaddedInverse tiedProfile) 6 ∧
      IsCut (antiT (Prof.properPaddedInverse tiedProfile)) 6) := by
  have := four_cuts_of_heights tiedProfile tiedProfile rfl rfl (q := 6) (by omega)
    (by rw [tiedProfile_span]; omega) tiedProfile_height
    (by rw [tiedProfile_span]; exact tiedProfile_height)
  exact this.1

/-- The corners of the head block at `t = 1` vanish in both readings (`hnosp`). -/
theorem tiedProfile_nosp (w : ℕ) (hw : w = 3) :
    blk (Prof.properPaddedInverse tiedProfile) (1 * 4) (1 * 4) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse tiedProfile)) (1 * 4) (1 * 4) (w + 1) 0 (Fin.last w) =
        0 := by
  subst hw
  exact ⟨blk_corner_zero_of_cut _ tiedProfile_cuts.1 (by omega) (by omega),
    blk_corner_zero_of_cut _ tiedProfile_cuts.2 (by omega) (by omega)⟩

/-- A profile of span `1` has Schur function `h_1`. -/
theorem schur_of_span_one {n : ℕ} (P : Profile n) (hs : Prof.span P = 1) : P.schur = hh 1 := by
  have h0 : P.xi 0 = 1 := by
    have h3 := P.xi_pos 0
    have : ((P.xi 0).toNat : ℤ) = P.xi 0 := Int.toNat_of_nonneg h3.le
    have h4 : (P.xi 0).toNat = 1 := hs
    omega
  cases n with
  | zero =>
    rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
    have hz : P.zeta 0 = 0 := P.zeta_last
    simp [jtMatrix, h0, hz]
  | succ m =>
    exfalso
    have h1 : P.xi (Fin.last (m + 1)) < P.xi 0 :=
      P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr (by simp))
    have h2 := P.xi_pos (Fin.last (m + 1))
    omega

theorem tied_hassoc :
    ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n'), Prof.span P = 1 → Prof.span P' = 1 →
      Associated P.schur P'.schur := by
  intro n n' P P' hs hs'
  rw [schur_of_span_one P hs, schur_of_span_one P' hs']

theorem noStart_of_zero {w : ℕ} {C I : Finset (Fin (w + 1))}
    (h : ∀ s ∈ C, ((s : Fin (w + 1)) : ℕ) = 0) : NoStart C I := by
  intro e _ s hs
  exact absurd (h s s.2) (by omega)

end SkewRestorationClock.Operators
