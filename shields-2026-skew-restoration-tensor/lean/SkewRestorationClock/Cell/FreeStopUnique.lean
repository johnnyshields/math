/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopUnique.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Cell.FirstHeadCounts
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Operators.UniqueEndSpanBoard

/-!
# `UniqueEndDiag` from the counts of starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "If a largest
signature occurs just once in the pair, the `d`-diagonal of every row-deleted `X` is zero."

`uniqueEndDiag_of_counts`: for `EnterBoardData` at the window `s`, with the heads
`HP`, `HM` (the windows `s` of the board and of its turn) and `H0P` (the window `0`) of
`HeadBoard.ofWindow`, the `d`-diagonal of every deviation of `lem:enter` is zero when

* the bare first rows of `HP`, `HM` vanish above `d` (the first-row cutoff: the last nonzero entry
  of the first row is the extreme reciprocal monic),
* the counts of starts of the colors of span `d` agree between the first head and the initial head
  (`hcount`), and at the local position `0` (`hzero0`) (`lem:threshold`, the signs of the paths).

It is `diag_zero_of_counts` with the gauges of the board: `blk (projOp L) a a = M_{1/U} L[J,J]
M_{H U}` (`blk_projOpOf`), `U` the unit of the board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  Finset

variable {m w s : ℕ}

/-- The principal block of the projection is the gauged principal block of the board. -/
theorem blk_projOp_head (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {a : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) =
      mulMat w (unitU m L jtSeries)⁻¹ * Operators.blk L a a (w + 1) *
        mulMat w (jtSeries * unitU m L jtSeries) :=
  blk_projOpOf L jtSeries (unitU m L jtSeries) hw hc1 hc2

/-- **The `d`-diagonal of `lem:unique-end` from the counts of starts.** -/
theorem uniqueEndDiag_of_counts (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) {d : ℕ}
    (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eM : D.IH.map Fin.revPerm.toEmbedding ≃ D.CH.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : D.IH.map Fin.revPerm.toEmbedding,
      ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eM c : Fin (m + 1)) : ℕ) < ((eM d : Fin (m + 1)) : ℕ))
    (hweakM : ∀ c : D.IH.map Fin.revPerm.toEmbedding,
      ((c : Fin (m + 1)) : ℕ) ≤ ((eM c : Fin (m + 1)) : ℕ))
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heM hweakM (board_antiT D.hH D.h0H D.hlastH).1 D.hws D.cK1 D.cK2).L 0 y
        = 0)
    (hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s l)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
        (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s 0) :
    UniqueEndDiag D d := by
  intro Y hY i j hij
  obtain ⟨hY0, hp, hm, hcomm, hpolar⟩ := hY
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (w + 1)) := by simpa using D.cH0
  have hU : constantCoeff (unitU m D.LH jtSeries) = 1 := Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU m (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hH0 : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  simp only [hBp, hBm, hB0] at hp hpolar
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  refine diag_zero_of_counts (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow heM hweakM hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2) (unitU m D.LH jtSeries)⁻¹
    (jtSeries * unitU m D.LH jtSeries) (unitU m (antiT D.LH) jtSeries)⁻¹
    (jtSeries * unitU m (antiT D.LH) jtSeries)
    (by rw [PowerSeries.constantCoeff_inv, hU]; simp)
    (by rw [map_mul, hH0, hU]; simp)
    (by rw [PowerSeries.constantCoeff_inv, hU']; simp)
    (by rw [map_mul, hH0, hU']; simp) d hd hdw hrowP hrowM Y hY0 hp hpolar hcount hzero0 hz i j hij

/-- **The first row of the gauged head vanishes above `d` when the bare first row does.** -/
theorem blk_projOp_row0_zero (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {a d : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hrow : ∀ y : Fin (w + 1), d < (y : ℕ) → Operators.blk L a a (w + 1) 0 y = 0)
    (k : Fin (w + 1)) (hk : d < (k : ℕ)) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) 0 k = 0 := by
  rw [blk_projOp_head L hw hc1 hc2]
  exact gauged_row0_zero _ _ _ d hrow k hk

/-- **The first-row signature facts at the window `t`**: the first rows of the two readings'
principal heads agree above `d` and differ at `d`. -/
def FirstRowSigAt (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (w t d : ℕ)
    (hdw : d < w + 1) : Prop :=
  (∀ k : Fin (w + 1), d < (k : ℕ) →
    Operators.blk (projOp m L jtSeries) t t (w + 1) 0 k =
      Operators.blk (projOp m (antiT L) jtSeries) t t (w + 1) 0 k) ∧
    Operators.blk (projOp m L jtSeries) t t (w + 1) 0 ⟨d, hdw⟩ ≠
      Operators.blk (projOp m (antiT L) jtSeries) t t (w + 1) 0 ⟨d, hdw⟩

/-- **The agreement above `d` from the bare first rows of the two heads.** -/
theorem firstRowSigAt_agree_of_bare (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {t d : ℕ} (hw : t + (w + 1) ≤ m + 1) (c1 : IsCut L t) (c2 : IsCut L (t + (w + 1)))
    (k1 : IsCut (antiT L) t) (k2 : IsCut (antiT L) (t + (w + 1)))
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → Operators.blk L t t (w + 1) 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → Operators.blk (antiT L) t t (w + 1) 0 y = 0) :
    ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m L jtSeries) t t (w + 1) 0 k =
        Operators.blk (projOp m (antiT L) jtSeries) t t (w + 1) 0 k := fun k hk => by
  rw [blk_projOp_row0_zero L hw c1 c2 hrowP k hk,
    blk_projOp_row0_zero (antiT L) hw k1 k2 hrowM k hk]

/-- **`FirstRowSingle` from the signature facts at the two windows and the `d`-diagonal.** -/
theorem firstRowSingle_of_sig (D : EnterBoardData m w s) {s' d c : ℕ}
    (hmws : s + (w + 1) + s' = m + 1) (hcd : c + d = w) (hd : 0 < d)
    (h1 : FirstRowSigAt D.LH w s d (by omega)) (h2 : FirstRowSigAt D.LH w s' d (by omega))
    (hU : UniqueEndDiag D d) : FirstRowSingle D :=
  ⟨s', d, c, hmws, hcd, hd, h1.1, h1.2, h2.1, h2.2, hU⟩

/-- **`UniqueEndDiag` from the bare first rows of the source heads and the counts of starts.**  The
first rows of the mate heads vanish above `d` once those of the source heads do
(`mate_row0_vanish`: the paired first row, partial fractions at the largest span); then
`uniqueEndDiag_of_counts` applies with the turned pairing `turnPair e`. -/
theorem uniqueEndDiag_of_source_counts (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s l)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
        (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s 0) :
    UniqueEndDiag D d := by
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 (fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩) hrS hrT
  exact uniqueEndDiag_of_counts D hw0 hd hdw he hweak (turnPair_mono e he)
    (turnPair_weak e hweak) hrowP hrowM hcount hzero0

/-- **`UniqueEndDiag` from a maximal source signature and the counts.**  `d` is the largest span
of an initial signature of the source over the two reads (`¬ ReadSig` above `d`, the paper's
"largest such span on the source"); the bare first rows of the source heads vanish above `d`
(`row0_vanish_above_of_maximal`). -/
theorem uniqueEndDiag_of_maximal (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hnoP : ∀ d', d < d' → d' ≤ w → ¬ ReadSig D.LF s d')
    (hnoT : ∀ d', d < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d')
    (hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        ∑ l ∈ range (w + 1), (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s l)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
        (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s 0) :
    UniqueEndDiag D d :=
  uniqueEndDiag_of_source_counts D hw0 hd hdw he hweak heF hwF
    (fun y hy => row0_vanish_above_of_maximal heF hwF D.hF D.cF1 D.cF2 hnoP y hy)
    (fun y hy => row0_vanish_above_of_maximal (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.cG1 D.cG2 hnoT y hy)
    hcount hzero0

end SkewRestorationClock.Cell
