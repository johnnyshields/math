/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinThinMate
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Cell.N20bUnique

/-!
# Every Schur mate of the `N = 20` partner has both corners zero at the thin heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`sec:heads`, `lem:span-head`): "Partial fractions in `h_w` determine the two corners at each index
as an unordered pair, including multiplicity."

The source `b20Partner` (`p = 3`, `w = 2`, `M = 6`, span `20`, chart `pairMark` over the nonribbon
outer `b20OuterP`) has both corners zero at the windows `3` and `15` in both readings.  So has every
profile `PH` with the Schur function of `b20Partner`: the pair of corners of the source heads and
the mate heads is the same unordered pair (`corner_pair_of_cuts`), and the eight cuts of the four
boards come from the six heights of the source word (`head_cuts_of_local_heights`).

`b20_incl_unique_all` is `b20_incl_unique` for an arbitrary such mate: the first rows above `d = 1`
vanish, the cuts and the source inclusions are supplied, and the arguments that remain concern the
mate board: the start condition `hst`, `r_1 ≠ 0` and the entries `hD0`, `hD1` of the difference of
the projection blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Cell
  SkewRestorationClock.Words Matrix PowerSeries

theorem b20Partner_height_two : heightB b20Partner.cells 2 = 1 := by decide +kernel
theorem b20Partner_height_five : heightB b20Partner.cells 5 = 1 := by decide +kernel
theorem b20Partner_height_fourteen : heightB b20Partner.cells 14 = 1 := by decide +kernel
theorem b20Partner_height_seventeen : heightB b20Partner.cells 17 = 1 := by decide +kernel

/-- **Both corners of every Schur mate of `b20Partner` vanish at the windows `3` and `15`.** -/
theorem b20_mate_corners_zero {r' : ℕ} {PH : Profile (r' + 1)} (hS : b20Partner.schur = PH.schur)
    {t : ℕ} (ht : t = 1 ∨ t = 5) :
    ∃ hm : Prof.span PH = Prof.span b20Partner,
      blk (hm ▸ Prof.properPaddedInverse PH) (t * 3) (t * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 3) (t * 3) (2 + 1) 0
        (Fin.last 2) = 0 := by
  have hsp := b20Partner_span
  have hw : t * 3 + (2 + 1) ≤ Prof.span b20Partner + 1 := by omega
  obtain ⟨hx0, hy0⟩ := b20Partner_corner_zero
  have key : (blk (Prof.properPaddedInverse b20Partner) (t * 3) (t * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      blk (antiT (Prof.properPaddedInverse b20Partner)) (t * 3) (t * 3) (2 + 1) 0
        (Fin.last 2) = 0) ∧
      ∃ hm : Prof.span PH = Prof.span b20Partner,
      (IsCut (Prof.properPaddedInverse b20Partner) (t * 3) ∧
        IsCut (Prof.properPaddedInverse b20Partner) (t * 3 + (2 + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse b20Partner)) (t * 3) ∧
        IsCut (antiT (Prof.properPaddedInverse b20Partner)) (t * 3 + (2 + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (t * 3) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (t * 3 + (2 + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 3) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 3 + (2 + 1))) := by
    rcases ht with rfl | rfl
    · exact ⟨⟨hx0, hy0⟩,
        head_cuts_of_local_heights b20Partner PH hS (M := 6) (p := 3) (w := 2)
          (by norm_num) hsp (i := 1) (by norm_num) (fun _ => b20Partner_height_two)
          b20Partner_height_five (fun _ => b20Partner_height_seventeen)
          b20Partner_height_fourteen⟩
    · refine ⟨⟨?_, ?_⟩,
        head_cuts_of_local_heights b20Partner PH hS (M := 6) (p := 3) (w := 2)
          (by norm_num) hsp (i := 5) (by norm_num) (fun _ => b20Partner_height_fourteen)
          b20Partner_height_seventeen (fun _ => b20Partner_height_five)
          b20Partner_height_two⟩
      · exact (corner_blk_antiT (a := 15) (a' := 3) (w := 2) (by omega)
          (Prof.properPaddedInverse b20Partner)).symm.trans hy0
      · exact (corner_blk_antiT (a := 3) (a' := 15) (w := 2) (by omega)
          (Prof.properPaddedInverse b20Partner)).trans hx0
  obtain ⟨⟨hx, hy⟩, hm, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := key
  refine ⟨hm, ?_⟩
  rcases corner_pair_of_cuts b20Partner PH hS hm (a := t * 3) (w := 2) (by norm_num) hw
      cF cF' cFa cFa' cH cH' cHa cHa' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
  · exact ⟨h2 ▸ hy, h1 ▸ hx⟩


/-- **The initial inclusions of both readings at the first internal window of every Schur mate of
`b20Partner`, from the chain of `lem:unique-end`.**  The first rows of the four heads above `d = 1`
vanish (the corners are zero, for the source by `b20Partner_corner_zero` and for every mate by
`b20_mate_corners_zero`); the cuts of the mate come from the heights of the source word.  Arguments
that concern the mate board and are not produced here: the start condition `hst` at the colors that
start at local `0` in the source, `r_1 ≠ 0` (`hrd`), the vanishing of the entry `(0, w)` of the
difference of the two projection blocks (`hD0`) and its entry `(w - d, w) ≠ 0` (`hD1`). -/
theorem b20_incl_unique_all {r' : ℕ} {PH : Profile (r' + 1)} (hS : b20Partner.schur = PH.schur)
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
          (by simpa using hcuts.1)).start E.s l)
    (hrd : (Operators.blk (projOp (Prof.span b20Partner)
        (hm ▸ Prof.properPaddedInverse PH) jtSeries) 3 3 (2 + 1) 0 -
      Operators.blk (projOp (Prof.span b20Partner)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 3 3 (2 + 1) 0) ⟨1, by omega⟩ ≠ 0)
    (hD0 : ∀ i : Fin (2 + 1), (i : ℕ) < 2 - 1 →
      (Operators.blk (projOp (Prof.span b20Partner) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
          3 3 (2 + 1) -
        Operators.blk (projOp (Prof.span b20Partner)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 3 3 (2 + 1)) i (Fin.last 2) = 0)
    (hD1 : (Operators.blk (projOp (Prof.span b20Partner)
          (hm ▸ Prof.properPaddedInverse PH) jtSeries) 3 3 (2 + 1) -
        Operators.blk (projOp (Prof.span b20Partner)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 3 3 (2 + 1))
        ⟨2 - 1, by omega⟩ (Fin.last 2) ≠ 0) :
    Incl 2 3 b20_hw0 b20_hws CH IH ∧
      Incl 2 3 b20_hw0 b20_hws (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hm1, hz1, hz2⟩ := b20_mate_corners_zero hS (t := 1) (Or.inl rfl)
  have hl := b20Partner_corner_zero
  have hdiff : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → y = Fin.last 2 := fun y hy => by
    ext; simp; omega
  have hF := Prof.isPaddedInverse_properPaddedInverse b20Partner
  obtain ⟨h0H, hlH⟩ : (0 : Fin (Prof.span b20Partner + 1)) ∉ CH ∧
      Fin.last (Prof.span b20Partner) ∉ IH :=
    n17_cast_sel PH hm (by simpa [castBoard] using hH)
  obtain ⟨hI1, hI2, hI3, hI4⟩ := b20Partner_incl b20C b20I hF 3
    ⟨1, by norm_num, by decide +kernel, by norm_num⟩ b20_hws
  exact incl_of_unique_end_window_src he hweak hH h0H hlH hF
    (Prof.properPadded_zero_notMem b20Partner)
    (Prof.properPadded_last_notMem b20Partner) (chi_of_profiles b20Partner PH hS hm) b20_hws
    b20Partner_cuts.1 b20Partner_cuts.2.2.1 b20Partner_cuts.1
    b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2 b20Partner_cuts.2.2.2.2.1
    hcuts.1 hcuts.2.1 hcuts.1 hcuts.2.2.1 hcuts.2.2.2 hcuts.2.2.1
    hI1 hI2 hI3 hI4 (by norm_num) (Ribbon.exists_variation (Prof.span b20Partner)) (by norm_num)
    (by norm_num)
    (fun y hy => by rw [hdiff y hy]; exact hz1)
    (fun y hy => by rw [hdiff y hy]; exact hz2)
    heF hwF
    (fun y hy => by rw [hdiff y hy]; exact hl.1)
    (fun y hy => by rw [hdiff y hy]; exact hl.2)
    hst hrd hD0 hD1

end SkewRestorationClock.Windows
