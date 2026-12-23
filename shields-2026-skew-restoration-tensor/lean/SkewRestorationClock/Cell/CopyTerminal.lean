/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyTerminal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyHmate
import SkewRestorationClock.Cell.CopyLetterFree
import SkewRestorationClock.Cell.SourceEnd
import SkewRestorationClock.Windows.BordersWinMateFree

/-!
# The terminal blocks of a board and of the board of a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, `lem:windows`).

`terminal_blocks_of_sel`: a board `L` of span `m'` and a board `LY` of span `s = p + w`, both with
the cut at `w + 1` and the turns with the cut at `w + 1`, whose first `w + 1` rows and columns have
the same selection and whose turns have the same first `w + 1` selection (the four statements of
`window_sel_first_child_of_endSel`), have

* the same initial head `blk (projOp L) 0 0 (w + 1)` and the same multiplier through degree `w`
  (`window_heads_of_sel`), and the same for the turned boards;
* the same terminal block: `blk (projOp L) (m' - w) (m' - w) (w + 1) = blk (projOp LY) p p (w + 1)`,
  and the same for the turns,

by star duality (`blk_projOp_antiT_adj`, `child_turn_head`).  No cell, occurrence or composite
enters the proof.  `terminal_blocks_of_endSel` is the statement for the proper board of a profile
`P` and the child board of the first occurrence of a prime on `P`, from `EndSelAgree`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Words Matrix PowerSeries

private theorem map_rev_rev' {n : ℕ} (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  ext x
  have e : ∀ y : Fin n, Fin.revPerm (Fin.revPerm y) = y := fun y => Fin.rev_rev y
  simp only [Finset.mem_map_equiv, Fin.revPerm_symm, e]

private theorem isCut_top'' {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

/-- **The initial and the terminal blocks of a board and of the board of a cell agree.**  See the
module docstring for the hypotheses. -/
theorem terminal_blocks_of_sel {m' s p w : ℕ} (hs : p + w = s) (hwm' : w ≤ m')
    {L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C I : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m' jtSeries) L C I) (h0M : (0 : Fin (m' + 1)) ∉ C)
    (hlM : Fin.last m' ∉ I) (cM : IsCut L (w + 1)) (cMT : IsCut (antiT L) (w + 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ C ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ I ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        I.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        C.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding) :
    Operators.blk (projOp m' L jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      (∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i (boardW m' L jtSeries)) ∧
      Operators.blk (projOp m' (antiT L) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp m' L jtSeries) (m' - w) (m' - w) (w + 1) =
        Operators.blk (projOp s LY jtSeries) p p (w + 1) ∧
      Operators.blk (projOp m' (antiT L) jtSeries) (m' - w) (m' - w) (w + 1) =
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) := by
  have hwm : w < m' + 1 := by omega
  have hY' := isPaddedInverse_antiT hY
  have hL' := isPaddedInverse_antiT hL
  have h0T : (0 : Fin (m' + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hlM hm
  have h0YT : (0 : Fin (s + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hl hm
  -- the initial heads, the multipliers and the turned initial heads
  obtain ⟨hA, hW⟩ := window_heads_of_sel (p := p) hs hwm' hL h0M hY h0 c1 c2 cM cMT hCF hIF hCT hIT
  have c1T : IsCut (antiT LY) (w + 1) := isCut_antiT_of LY (by
    have e : s + 1 - (w + 1) = p := by omega
    rw [e]; exact c2)
  have c2T : IsCut (antiT LY) p := isCut_antiT_of LY (by
    have e : s + 1 - p = w + 1 := by omega
    rw [e]; exact c1)
  have hAT := (window_heads_of_sel (p := p) hs hwm' hL' h0T hY' h0YT c1T c2T cMT
    (by rw [Operators.antiT_antiT]; exact cM) hCT hIT
    (fun x => by rw [map_rev_rev', map_rev_rev']; exact hCF x)
    (fun x => by rw [map_rev_rev', map_rev_rev']; exact hIF x)).1
  -- units
  have hU : constantCoeff (unitU m' L jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL h0M]; exact one_ne_zero
  have hU' : constantCoeff (unitU m' (antiT L) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0T]; exact one_ne_zero
  have hgram := gram_congr (w := w) (fun n hn => (hW n hn).symm)
  have e1 : m' + 1 - (m' - w) = w + 1 := by omega
  have e2 : m' - w + (w + 1) = m' + 1 := by omega
  refine ⟨hA, hW, hAT, ?_, ?_⟩
  · -- the terminal block of `L`: duality for the turned board
    have key := blk_projOp_antiT_adj (w := w) (a := 0) (a' := m' - w) (L := antiT L)
      (by omega) (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cMT)
      (isCut_antiT_of _ (by rw [e1]; exact cMT))
      (by rw [e2]; exact isCut_top'' _) hU' (by rw [Operators.antiT_antiT]; exact hU)
    rw [Operators.antiT_antiT] at key
    have hb : jtSeries * unitU m' (antiT L) jtSeries * unitU m' L jtSeries =
        boardW m' L jtSeries := by
      unfold boardW wOf; ring
    have hbY : boardW s (antiT LY) jtSeries = boardW s LY jtSeries := by
      unfold boardW wOf; rw [Operators.antiT_antiT]; ring
    have hct := child_turn_head (LY := antiT LY) hs hY'
      h0YT (by intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0 hm) c1T c2T
    rw [Operators.antiT_antiT, hbY] at hct
    rw [key, hb, hct, hgram, hAT]
  · -- the terminal block of the turn
    have key := blk_projOp_antiT_adj (w := w) (a := 0) (a' := m' - w) (L := L)
      (by omega) (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cM)
      (isCut_antiT_of _ (by rw [e1]; exact cM)) (by rw [e2]; exact isCut_top'' _) hU hU'
    have hb : jtSeries * unitU m' L jtSeries * unitU m' (antiT L) jtSeries =
        boardW m' L jtSeries := by
      unfold boardW wOf; ring
    rw [key, hb, child_turn_head hs hY h0 hl c1 c2, hgram, hA]

/-- **The terminal blocks of the mate and of the board of its first occurrence agree**, for a
profile `P` and a `ProfileOcc` `O` of a prime of span `s = p + w`.  Hypotheses (the content of
`lem:windows`): the cuts of the proper board of `P` and of its turn at `w + 1` (from the heights
`H(w) = 1` of `P` and of `P.rotate`), the height `H_P(w) = 1` and the balance of `P` at `p`, and the
agreement of the first `p - 1` positions of the selections of `P` and of the cell
(`EndSelAgree`).  Conclusions: the initial heads, the multipliers through degree `w`, and the
terminal blocks at `span P - w` of the board and of its turn equal those of the child board at `p`. -/
theorem terminal_blocks_of_endSel {n : ℕ} {P : Profile n} {f : Lambda} {s p w : ℕ}
    (O : ProfileOcc P f s) (hr : 0 < O.r) (hs : p + w = s) (hwp : w < p)
    (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1) (hbal : Bal (profRows P) (profCols P) p)
    (hE : EndSelAgree (compProfile (O.flags.comp 0 hr)) P (p - 1))
    (cM : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate 0 LY CY IY) :
    Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      (∀ i, i ≤ w → coeff i (boardW s LY jtSeries) =
        coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) 0 0
          (w + 1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s LY jtSeries) p p (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) := by
  have hps : p ≤ s := by omega
  have hwP : w ≤ Prof.span P := by omega
  have hE' : EndSelAgree P (compProfile (O.flags.comp 0 hr)) w :=
    ⟨fun k h1 h2 => (hE.col k h1 (by omega)).symm, fun k h1 h2 => (hE.row k h1 (by omega)).symm,
      fun k h1 h2 => (hE.colR k h1 (by omega)).symm, fun k h1 h2 => (hE.rowR k h1 (by omega)).symm⟩
  obtain ⟨S1, S2, S3, S4⟩ := window_sel_first_child_of_endSel O hr (by omega) hwP hE' hY
  have c1 := childBoard_isCut_wp1_of_endSel O hr hwp hps hpP hH hE hY
  have c2 := childBoard_isCut_p_of_endSel O hr (by omega) hps hpP hbal hE hY
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hr hY
  exact terminal_blocks_of_sel hs hwP (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P) cM cMT hY.1 h0 hl c1 c2
    S1 S2 S3 S4

/-- **The child board of an occurrence is the proper padded inverse of the profile of its
component.** -/
theorem childBoard_eq_cell {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {k : ℕ} (hk : k < O.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (h : IsChildBoard O.mate k LY CY IY) :
    ∃ hs : Prof.span (compProfile (O.flags.comp k hk)) = s,
      LY = (hs ▸ Prof.properPaddedInverse (compProfile (O.flags.comp k hk)) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) := by
  have hc := O.flags.comp k hk
  have hes := O.e_eq k hk
  have hs : Prof.span (compProfile hc) = s := by rw [span_compProfile]; omega
  refine ⟨hs, ?_⟩
  have hLY := childBoard_eq_winInv O hk h
  have hw := winInv_eq_proper hc
    (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1))
    (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1))
    (O.flags.window_Qr_iff hk) (O.flags.window_Qc_iff hk)
  have key : ∀ (m : ℕ) (hm : Prof.span (compProfile hc) = m),
      winInv m (O.a (k + 1))
        (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1))
        (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1)) =
        (hm ▸ Prof.properPaddedInverse (compProfile hc) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) := by
    intro m hm
    subst hm
    exact hw
  rw [← hLY]
  exact key s hs

/-- **`hWag` in general**: the multiplier of the proper board of the cell profile of the first
occurrence agrees through degree `w` with that of the proper board of `P`. -/
theorem hWag_of_endSel {n : ℕ} {P : Profile n} {f : Lambda} {s p w : ℕ}
    (O : ProfileOcc P f s) (hr : 0 < O.r) (hs : p + w = s) (hwp : w < p)
    (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1) (hbal : Bal (profRows P) (profCols P) p)
    (hE : EndSelAgree (compProfile (O.flags.comp 0 hr)) P (p - 1))
    (cM : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate 0 LY CY IY) :
    ∀ i, i ≤ w →
      coeff i (boardW (Prof.span (compProfile (O.flags.comp 0 hr)))
        (Prof.properPaddedInverse (compProfile (O.flags.comp 0 hr))) jtSeries) =
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  obtain ⟨hsp, hLY⟩ := childBoard_eq_cell O hr hY
  have key : ∀ (m : ℕ) (hm : Prof.span (compProfile (O.flags.comp 0 hr)) = m),
      boardW m (hm ▸ Prof.properPaddedInverse (compProfile (O.flags.comp 0 hr))) jtSeries =
        boardW (Prof.span (compProfile (O.flags.comp 0 hr)))
          (Prof.properPaddedInverse (compProfile (O.flags.comp 0 hr))) jtSeries := by
    intro m hm; subst hm; rfl
  intro i hi
  rw [← key s hsp, ← hLY]
  exact (terminal_blocks_of_endSel O hr hs hwp hpP hH hbal hE cM cMT hY).2.1 i hi

end SkewRestorationClock.Cell
