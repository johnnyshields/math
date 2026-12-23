/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionCases.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadLower
import SkewRestorationClock.Cell.FirstHeadTerminal
import SkewRestorationClock.Cell.OneStart
import SkewRestorationClock.Cell.AdmitProfile
import SkewRestorationClock.Operators.ConjIncl

/-!
# The first internal head lies between its actual caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`): "It suffices that the first internal head in one read lie between
its actual caps. [...] The absent and unit cases use the same inclusion test directly."

`FirstHeadBetween C I a b w` is the conjunction, for the head at the window `a` and the terminal
window `b = m - w` of a board `L` with selection `(C, I)`:
* the initial inclusion `Incl w a` (rows of the initial head among those of the head, columns of the
  head among those of the initial head with `0`), and
* the terminal inclusion: a selected terminal column `b + i` is a selected column `a + i`
  (`i ≤ w`), and an unselected terminal row `b + i` (`i < w`) is an unselected row `a + i`.

* `firstHeadBetween_of_lower`: from the strict lower triangularity of the deviation `Y` of
  `lem:enter` at the window `a`, and `eq:free-first` for the terminal inclusion.
* `firstHeadBetween_zero_row`: the cases of absence and of two unit signatures (`r = 0`).
* `firstHeadBetween_of_diag`: the case of a singly occurring largest signature, with the zero
  `d`-diagonal of `lem:unique-end` as input and `[z^c] X e_w = 0` from `lem:free-stop`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

/-- **The first head at the window `a` lies between its caps**: the initial inclusion and the
terminal inclusion. -/
def FirstHeadBetween {m : ℕ} (C I : Finset (Fin (m + 1))) (a b w : ℕ) (hbm : b + w = m)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1) : Prop :=
  Incl w a hw0 hws C I ∧
    (∀ i, (hi : i ≤ w) → (⟨b + i, by omega⟩ : Fin (m + 1)) ∈ C →
      (⟨a + i, by omega⟩ : Fin (m + 1)) ∈ C) ∧
    ∀ i, (hi : i < w) → (⟨b + i, by omega⟩ : Fin (m + 1)) ∉ I →
      (⟨a + i, by omega⟩ : Fin (m + 1)) ∉ I

section Cases

variable {m a b w : ℕ} {C I : Finset (Fin (m + 1))}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}

/-- **Between the caps from strict lower triangularity.** -/
theorem firstHeadBetween_of_lower (hbm : b + w = m)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a)
    (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) a a (w + 1) 0) + (1 : LambdaField) • Y)
    (hY : ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → Y i j = 0)
    (hfree : ∀ x, rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m L jtSeries) a a (w + 1) *ᵥ x = blk (projOp m L jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween C I a b w hbm hw0 hws := by
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  refine ⟨incl_first_head he hweak hL h0 hw0 hws c0 cH0 ca caw Y hp hY, ?_, ?_⟩
  · intro i hi
    exact terminal_col_in_head hbm hL h0 hlast hws ca caw cb hfree hi
  · intro i hi
    exact terminal_row_out_head hbm hH hL h0 hlast hws ca caw cb hfree hi

/-- **Between the caps from the initial inclusion.**  The terminal inclusion needs only
`eq:free-first` (`FirstHeadTerminal`); the initial inclusion `Incl w a` is the output of the case
analysis: the strict lower triangularity of `X_1` (`first_head_lower*`) or, in the tied case, the
pole argument of `lem:tied` at the initial, first internal, last internal and terminal sites
(`lem_tied_chart_closed` and `tied_hTrail` for a ribbon outer). -/
theorem firstHeadBetween_of_incl (hbm : b + w = m)
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (hinc : Incl w a hw0 hws C I)
    (hfree : ∀ x, rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m L jtSeries) a a (w + 1) *ᵥ x = blk (projOp m L jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween C I a b w hbm hw0 hws := by
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  exact ⟨hinc, fun i hi => terminal_col_in_head hbm hL h0 hlast hws ca caw cb hfree hi,
    fun i hi => terminal_row_out_head hbm hH hL h0 hlast hws ca caw cb hfree hi⟩

/-- **The inclusion on the whole head from the leading window and the rest.**  `Incl d a` on the
leading window `[0, d]` (the conclusion of `tied_incl`, for the plus reading) and the two
memberships on the positions `d < x ≤ w` give `Incl w a`.  In the tied case the positions
`d < x ≤ w` are the middle interval and the trailing interval of `prop:admission`. -/
theorem incl_of_lead_rest {d a : ℕ} (hw0d : 0 + (d + 1) ≤ m + 1)
    (hbd : a + (d + 1) ≤ m + 1) (hw0 : 0 + (w + 1) ≤ m + 1) (hb : a + (w + 1) ≤ m + 1)
    (lead : Incl d a hw0d hbd C I)
    (rest : ∀ x : ℕ, d < x → x ≤ w →
      ((x ∈ natSet I → a + x ∈ natSet I) ∧ (a + x ∈ natSet C → x = 0 ∨ x ∈ natSet C))) :
    Incl w a hw0 hb C I := by
  rw [incl_iff hw0d hbd] at lead
  rw [incl_iff hw0 hb]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxd : (x : ℕ) ≤ d
    · exact lead.1 ⟨x, by omega⟩ hx
    · exact (rest x (by omega) (by have := x.2; omega)).1 hx
  · by_cases hxd : (x : ℕ) ≤ d
    · exact lead.2 ⟨x, by omega⟩ hx
    · exact (rest x (by omega) (by have := x.2; omega)).2 hx

/-- **Absence and two unit signatures** (`r = 0`): the first head lies between its caps from
`eq:polar` alone.  `Bp, Bm` are the first-head blocks of the two readings of the mate at the window
`a`, `Y` the deviation of `lem:enter` (`B^± - A^± = e f_± ± Y`). -/
theorem firstHeadBetween_zero_row (hbm : b + w = m)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a)
    (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hY0 : ∀ j, Y 0 j = 0)
    (Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) a a (w + 1) 0) + (1 : LambdaField) • Y)
    (hr0 : ∀ j, blk (projOp m L jtSeries) a a (w + 1) 0 j - Bm 0 j = 0)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * Y * mulMat w x * Y) =
        Matrix.trace ((mulMat w x * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) u) +
            mulMat w u * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) x)) * Y) -
          fapp (blk (projOp m L jtSeries) a a (w + 1) 0 - Bm 0) (x * act Y u))
    (hfree : ∀ x, rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m L jtSeries) a a (w + 1) *ᵥ x = blk (projOp m L jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween C I a b w hbm hw0 hws :=
  firstHeadBetween_of_lower hbm he hweak hL h0 hlast hw0 hws c0 cH0 ca caw cb Y hp
    (first_head_lower_of_zero_row _ Bm Y hY0 hr0 hpolar) hfree

/-- **A singly occurring largest signature**: the zero `d`-diagonal of `lem:unique-end` for the
deviation `Y` of the first head, with the pivot and `lem:free-stop` data of
`first_head_lower_of_diag` (`Ap, Am` the initial blocks of the two readings, `Bm` the minus first
head). -/
theorem firstHeadBetween_of_diag (hbm : b + w = m)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a)
    (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (Y Ap Am Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) {d c : ℕ}
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0) (hY0 : ∀ j, Y 0 j = 0)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - Ap =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) a a (w + 1) 0) + (1 : LambdaField) • Y)
    (hm : Bm - Am = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (Bm 0) +
      (-1 : LambdaField) • Y)
    (hp0 : blk (projOp m L jtSeries) 0 0 (w + 1) = Ap)
    (hrz : ∀ j : Fin (w + 1), d < (j : ℕ) → blk (projOp m L jtSeries) a a (w + 1) 0 j - Bm 0 j = 0)
    (hrd : blk (projOp m L jtSeries) a a (w + 1) 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((Ap - Am) *ᵥ mono w w) c)
    (hpivc : ((Ap - Am) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(blk (projOp m L jtSeries) a a (w + 1) 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩))
    (hy1 : (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hdiag : ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → Y i j = 0)
    (hcomm : ∀ u x : LambdaField⟦X⟧,
      ((blk (projOp m L jtSeries) a a (w + 1) - Bm) * mulMat w (act Y x) -
          mulMat w (act Y x) * (blk (projOp m L jtSeries) a a (w + 1) - Bm)) *ᵥ coeffVec w u =
        ((blk (projOp m L jtSeries) a a (w + 1) - Bm) * mulMat w (act Y u) -
          mulMat w (act Y u) * (blk (projOp m L jtSeries) a a (w + 1) - Bm)) *ᵥ coeffVec w x)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * Y * mulMat w x * Y) =
        Matrix.trace ((mulMat w x * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) u) +
            mulMat w u * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) x)) * Y) -
          fapp (blk (projOp m L jtSeries) a a (w + 1) 0 - Bm 0) (x * act Y u))
    (hfree : ∀ x, rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m L jtSeries) a a (w + 1) *ᵥ x = blk (projOp m L jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween C I a b w hbm hw0 hws := by
  have hlow := first_head_lower_of_diag (blk (projOp m L jtSeries) a a (w + 1)) Bm Ap Am Y hcd hc
    hd hAp hAm hY0 hp hm hrz hrd hpiv0 hpivc hy1 hdiag hcomm hpolar
  refine firstHeadBetween_of_lower hbm he hweak hL h0 hlast hw0 hws c0 cH0 ca caw cb Y ?_ hlow hfree
  rw [hp0]; exact hp

end Cases

section Assembly

open SkewGluing SkewRestorationClock.Words

variable {n : ℕ}

/-- **The one-start case**: the read `σ` starts a cell (`eq:cell-blocks`), the read `-σ` has a
free first head (`eq:free-first` on `R_0`), and the paired sum of the first heads has the initial
positive rows (the source value). -/
def OneStartCase {w : ℕ} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W) : Prop :=
  ∃ (B B2 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (ℓ : Fin (w + 1) → LambdaField)
    (b : ℤˣ → Fin (w + 1) → LambdaField) (σ : ℤˣ),
    CellBlocksEq E B B2 ℓ b ∧
      (∀ x, rhoRow w W ⬝ᵥ x = 0 → B (-σ) *ᵥ x = E.T (-σ) *ᵥ x) ∧
      ∀ x, InKe w ((B σ + B (-σ) - E.A σ - E.A (-σ)) *ᵥ x)

/-- **The two-starts case**: a `StartVariation` for every driver of `R_0`. -/
def TwoStartsCase {w : ℕ} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W) : Prop :=
  ∀ u, rhoRow w W ⬝ᵥ u = 0 → Nonempty (StartVariation E u)

/-- **`prop:admission`, assembled.**  Let `K = Q.cells` be a connected diagram of span `p + w`,
`2 ≤ p`, `w < p`, with `H_K(w) = H_K(p - 1) = 1`, and `E` the end heads of the mate: its initial
and terminal heads `A_+`, `T_+` are the blocks of `projOp` of the proper padded inverse of `K` at
`0` and `p` (`hA`, `hT`: the two windows), with `W` the series of the board.  If one of the three
cases of the proof holds, then `K` is the inner of a legal mark of pitch `p` and width `w`:

* one start (`OneStartCase`, closed by `one_start_plus`);
* two starts (`TwoStartsCase`, closed by `lem_two_starts`);
* two free first heads: `TerminalInInitial p w K`, the conclusion of the first-head argument
  (`FirstHeadBetween` for the mate, translated to the words of `K` by the two windows; the
  translation, the tied case and the zero `d`-diagonal are inputs there, not proved here).

Named inputs: the three case hypotheses (with `CellBlocksEq`, `FreeFirstEq`, `StartVariation` fields
as in `Cell.Statements`), the paired end equalities of `EndHeads`, the window identifications. -/
theorem admission_of_cases {r : ℕ} (Q : Profile (r + 1)) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (hcases : OneStartCase E ∨ TwoStartsCase E ∨ TerminalInInitial p w Q.cells) :
    AdmitsLegalMark p w Q.cells := by
  have hW : constantCoeff (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    have hL := Prof.isPaddedInverse_properPaddedInverse Q
    obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL (Prof.properPadded_zero_notMem Q)
      (Prof.properPadded_last_notMem Q)
    have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hH ?_ ?_
    · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem Q))]
      exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hop : TerminalInInitial p w Q.cells ∨
      ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
        InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
          headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x) := by
    rcases hcases with ⟨B, B2, ℓ, b, σ, hc, hf, hs⟩ | h2 | h3
    · right
      intro x hx
      have := one_start_plus E B B2 σ hc hf hs hx
      rwa [EndHeads.Δ, hA, hT] at this
    · right
      intro x hx
      have := lem_two_starts hW E h2 x hx
      rwa [EndHeads.Δ, hA, hT] at this
    · exact Or.inl h3
  rcases hop with h | h
  · exact admitsLegalMark_of_inclusion hconn hp hw (by rw [← hspan]; exact Prof.span_cells (P := Q))
      hHw hHp h
  · exact admitsLegalMark_of_heights Q hp hw hconn hspan hHw hHp h

end Assembly

end SkewRestorationClock.Cell
