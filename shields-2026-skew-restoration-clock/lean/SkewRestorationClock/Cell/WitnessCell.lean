/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Cell.SourceCompositeCell
import SkewRestorationClock.Strip.WordsWitnessAlg
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The child boards of the two-cell witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

For every `ProfileOcc` of a prime of span `5` on the profile of the witness `ω ∘ A` (chart-figure
mark, outer `(3,3,2)/(1)`, `p = 3`, `w = 2`):

* `witness_childBoard_exists`: each occurrence has a child board (`IsChildBoard`);
* `witness_childBoard_eq`: all child boards of the occurrences are equal;
* `witness_cell`: each child board is the proper padded inverse of the profile of its component,
  whose closed-word heights at `w = 2` and `p - 1 = 2` are `1` (`heightB_compProfile`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip MvPolynomial

theorem witness_heights_cells : heightB witnessB 5 = 2 ∧ heightB witnessB 11 = 2 := by
  constructor <;> decide +kernel

/-- Each occurrence of a prime of span `5` on the witness has a child board. -/
theorem witness_childBoard_exists {f : Lambda}
    (hd : pderiv (5 : ℕ).toPNat' f ∉ Ideal.span {f})
    (O : ProfileOcc (cellProfile witnessB).2 f 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk |>.imp fun ε h => h)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- All child boards of the occurrences of a prime of span `5` on the witness are equal. -/
theorem witness_childBoard_eq {f : Lambda}
    (hd : pderiv (5 : ℕ).toPNat' f ∉ Ideal.span {f})
    (O : ProfileOcc (cellProfile witnessB).2 f 5) (hr : 0 < O.r) :
    ∃ LYm : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField,
      ∀ (k : ℕ) (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
        (CY IY : Finset (Fin (5 + 1))), k < O.r → IsChildBoard O.mate k LY CY IY → LY = LYm := by
  obtain ⟨LY0, CY0, IY0, h0⟩ := witness_childBoard_exists hd O hr
  refine ⟨LY0, ?_⟩
  intro k
  induction k with
  | zero =>
    intro LY CY IY _ h
    exact (childBoard_eq_winInv O hr h).symm.trans (childBoard_eq_winInv O hr h0)
  | succ k ih =>
    intro LY CY IY hk h
    obtain ⟨LYk, CYk, IYk, hk'⟩ := witness_childBoard_exists hd O (k := k) (by omega)
    have := ih LYk CYk IYk (by omega) hk'
    rw [← witness_equalSourceCells O hk hk' h]
    exact this

/-- **The child board of an occurrence is the proper padded inverse of the profile of its
component**, whose heights at `w = 2` and `p - 1 = 2` are `1`. -/
theorem witness_cell {f : Lambda} (O : ProfileOcc (cellProfile witnessB).2 f 5) {k : ℕ}
    (hk : k < O.r) {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CY IY : Finset (Fin (5 + 1))} (h : IsChildBoard O.mate k LY CY IY) :
    ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = 5),
      heightB P.cells 2 = 1 ∧ heightB P.cells (3 - 1) = 1 ∧
        LY = (hs ▸ Prof.properPaddedInverse P :
          Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  have hes := O.e_eq k hk
  have hc := O.flags.comp k hk
  have hsp := span_compProfile hc
  have hs5 : Prof.span (compProfile hc) = 5 := by omega
  have hspan : Prof.span (cellProfile witnessB).2 = 17 := witness_span
  have hlt : O.e k < O.e O.r := O.flags.e_lt hk le_rfl
  have hel : O.e O.r = Prof.span (cellProfile witnessB).2 := O.flags.e_last
  have hst := witness_starts witness_cells O (j := k + 1) (by omega) (by omega)
  have hheight : heightB (compProfile hc).cells 2 = 1 := by
    rw [heightB_compProfile _ hc (by omega) (j := 2) (by omega),
      heightB_cells_of_translate witness_cells (by omega)]
    obtain ⟨h5, h11⟩ := witness_heights_cells
    rcases hst with h3 | h9
    · rw [h3, h5]; norm_num
    · rw [h9, h11]; norm_num
  refine ⟨_, compProfile hc, hs5, hheight, hheight, ?_⟩
  have hLY := childBoard_eq_winInv O hk h
  have hw := winInv_eq_proper hc
    (window (OccFlags.Qr (profRows (cellProfile witnessB).2) O.r O.e) (O.a (k + 1)) (O.e k + 1))
    (window (OccFlags.Qc (profCols (cellProfile witnessB).2) O.r O.a) (O.a (k + 1)) (O.e k + 1))
    (O.flags.window_Qr_iff hk) (O.flags.window_Qc_iff hk)
  have key : ∀ (m : ℕ) (hm : Prof.span (compProfile hc) = m),
      winInv m (O.a (k + 1))
        (window (OccFlags.Qr (profRows (cellProfile witnessB).2) O.r O.e) (O.a (k + 1))
          (O.e k + 1))
        (window (OccFlags.Qc (profCols (cellProfile witnessB).2) O.r O.a) (O.a (k + 1))
          (O.e k + 1)) = (hm ▸ Prof.properPaddedInverse (compProfile hc) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) := by
    intro m hm
    subst hm
    exact hw
  rw [← hLY]
  exact key 5 hs5

end SkewRestorationClock.Cell
