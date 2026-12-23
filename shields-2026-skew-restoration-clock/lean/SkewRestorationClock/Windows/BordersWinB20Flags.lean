/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinB20Mates
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The end flags of a mate of `b20Partner` and the entries of the difference of its head blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`B20EndFlags PH`: the flags of a profile `PH` at the positions `4`, `5` and `M - 4`, `M - 3`
(one window past the initial window `[0, 2]` and the terminal window): `4` is a column and not a
row, `5` is a row, `M - 4` is a column and not a row, `M - 3` is a row.

`b20_diffHyps_of_endFlags`: for a Schur mate of `b20Partner` with these flags, `DiffHyps PH` holds;
the cuts `3`, `6`, `M - 2` and the zero corners come from the heights of the source word
(`b20_mate_corners_zero`, `head_cuts_of_local_heights`).
`b20_incl_unique_of_endFlags` is `b20_incl_unique_all` with the three entries of
`D = B_+ - B_-` taken from `DiffHyps` (`diff_hrd`, `diff_hD0`, `diff_hD1`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Cell
  SkewRestorationClock.Words Matrix PowerSeries

/-- **The flags of a mate at the positions `4`, `5`, `M - 4`, `M - 3`.** -/
def B20EndFlags {n : ℕ} (PH : Profile n) : Prop :=
  4 ∈ profCols PH ∧ 4 ∉ profRows PH ∧ 5 ∈ profRows PH ∧
    Prof.span PH - 4 ∈ profCols PH ∧ Prof.span PH - 4 ∉ profRows PH ∧
      Prof.span PH - 3 ∈ profRows PH

/-- The cuts of a transported board are those of the board. -/
theorem isCut_of_cast {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {d : ℕ}
    (h : IsCut (hm ▸ Prof.properPaddedInverse P) d) : IsCut (Prof.properPaddedInverse P) d := by
  subst hm; exact h

theorem isCut_of_cast_antiT {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {d : ℕ}
    (h : IsCut (antiT (hm ▸ Prof.properPaddedInverse P)) d) :
    IsCut (antiT (Prof.properPaddedInverse P)) d := by
  subst hm; exact h

theorem corner_of_cast {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {a w : ℕ}
    (h : blk (hm ▸ Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) = 0) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) = 0 := by
  subst hm; exact h

theorem corner_of_cast_antiT {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {a w : ℕ}
    (h : blk (antiT (hm ▸ Prof.properPaddedInverse P)) a a (w + 1) 0 (Fin.last w) = 0) :
    blk (antiT (Prof.properPaddedInverse P)) a a (w + 1) 0 (Fin.last w) = 0 := by
  subst hm; exact h

/-- **`DiffHyps` for a Schur mate of `b20Partner` with the end flags.** -/
theorem b20_diffHyps_of_endFlags {r' : ℕ} {PH : Profile (r' + 1)}
    (hS : b20Partner.schur = PH.schur) (hF : B20EndFlags PH) : DiffHyps PH := by
  obtain ⟨hm, hz1, hz2⟩ := b20_mate_corners_zero hS (t := 1) (Or.inl rfl)
  have hsp := b20Partner_span
  obtain ⟨hm', ⟨-, -, -, -⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights b20Partner PH hS (M := 6) (p := 3) (w := 2)
      (by norm_num) hsp (i := 1) (by norm_num) (fun _ => b20Partner_height_two)
      b20Partner_height_five (fun _ => b20Partner_height_seventeen)
      b20Partner_height_fourteen
  have hspan : Prof.span PH = 20 := hm.trans hsp
  obtain ⟨c4, h4, r5, cM4, hM4, rM3⟩ := hF
  have c3 : IsCut (Prof.properPaddedInverse PH) 3 := isCut_of_cast PH hm (by simpa using cH)
  have c6 : IsCut (Prof.properPaddedInverse PH) 6 := isCut_of_cast PH hm (by simpa using cH')
  have t3 : IsCut (antiT (Prof.properPaddedInverse PH)) 3 :=
    isCut_of_cast_antiT PH hm (by simpa using cHa)
  have t6 : IsCut (antiT (Prof.properPaddedInverse PH)) 6 :=
    isCut_of_cast_antiT PH hm (by simpa using cHa')
  have cM2 : IsCut (Prof.properPaddedInverse PH) (Prof.span PH - 2) := by
    have := isCut_antiT_of (antiT (Prof.properPaddedInverse PH)) (d := Prof.span PH - 2)
      (by omega) (by rw [show Prof.span PH + 1 - (Prof.span PH - 2) = 3 by omega]; exact t3)
    rwa [antiT_antiT] at this
  refine ⟨by omega, c3, c6, t3, t6, cM2, corner_of_cast PH hm (by simpa using hz1),
    corner_of_cast_antiT PH hm (by simpa using hz2), h4, hM4, c4, r5, ?_, cM4, rM3, ?_⟩
  · intro i hi hne
    by_contra hcon
    have : i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl
    · exact h4 hi
    · exact hne rfl
  · intro i hi hne
    by_contra hcon
    have : i = Prof.span PH - 4 ∨ i = Prof.span PH - 3 := by omega
    rcases this with rfl | rfl
    · exact hM4 hi
    · exact hne rfl

/-- **The initial inclusions of both readings at the first internal window of every Schur mate of
`b20Partner` with the end flags**: `b20_incl_unique_all` with `hrd`, `hD0`, `hD1` from
`B20EndFlags`.  The start condition `hst` remains an argument. -/
theorem b20_incl_unique_of_endFlags {r' : ℕ} {PH : Profile (r' + 1)}
    (hS : b20Partner.schur = PH.schur) (hFl : B20EndFlags PH)
    (hm : Prof.span PH = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries)
      (hm ▸ Prof.properPaddedInverse PH) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ))
    {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hcuts : (IsCut (hm ▸ Prof.properPaddedInverse PH) 3 ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (3 + (2 + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) 3 ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (3 + (2 + 1))))
    (hst : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ((HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner) b20_hws
          b20Partner_cuts.1 b20Partner_cuts.2.2.1).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT (Prof.isPaddedInverse_properPaddedInverse b20Partner)
            (Prof.properPadded_zero_notMem b20Partner) (Prof.properPadded_last_notMem b20Partner)).1
          b20_hws b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2).start E.s 0 = 1) → ∀ l,
      (HeadBoard.ofWindow he hweak hH b20_hws hcuts.1 hcuts.2.1).start E.s l =
        (HeadBoard.ofWindow he hweak hH b20_hw0
          (Operators.isCut_zero (hm ▸ Prof.properPaddedInverse PH))
          (by simpa using hcuts.1)).start E.s l) :
    Incl 2 3 b20_hw0 b20_hws CH IH ∧
      Incl 2 3 b20_hw0 b20_hws (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) :=
  b20_incl_unique_all hS hm hH he hweak heF hwF hcuts hst
    (diff_hrd (b20_diffHyps_of_endFlags hS hFl) hm)
    (diff_hD0 (b20_diffHyps_of_endFlags hS hFl) hm)
    (diff_hD1 (b20_diffHyps_of_endFlags hS hFl) hm)

end SkewRestorationClock.Windows
