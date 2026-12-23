/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinMateFree.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The mate-side facts without a `Setting`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the first window of the mate agrees with that of its first occurrence, the cuts
before `p` hold at both ends of the mate and in the proper part of the occurrence.

These are the statements of `BordersWinFirstChild` and `BordersWinChildCuts` over a bare occurrence
`O : ProfileOcc P f s` of the mate, with the agreement of the ends of the mate and of the cell as a
hypothesis (`EndSelAgree`), so that they apply when the source is a row strip (which carries no
`Setting`).

* `window_sel_first_child_of_endSel`: `hCF`, `hIF`, `hCT`, `hIT` of the first child.
* `bal_mate_of_bal`, `bal_mate_of_isCut`: `Bal (valSet I) (valSet C) p` for the proper board of the
  mate and for its turn.
* `childBoard_isCut_p_of_endSel`, `childBoard_isCut_wp1_of_endSel`: `IsCut LY p` and
  `IsCut LY (w + 1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Words

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}

/-- **The first and last `w + 1` positions of the selection of the mate and of the board of the
first occurrence agree**, from `EndSelAgree P cell w`. -/
theorem window_sel_first_child_of_endSel (O : ProfileOcc P f s) (hr : 0 < O.r) {w : ℕ}
    (hws : w ≤ s) (hwP : w ≤ Prof.span P)
    (hE : EndSelAgree P (compProfile (O.flags.comp 0 hr)) w)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate 0 LY CY IY) :
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P + 1) x ∈
        Finset.univ.image (Prof.properCol P) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P + 1) x ∈
        Finset.univ.image (Prof.properRow P) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P + 1) x ∈
          (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding ↔
        Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding) ∧
      (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P + 1) x ∈
          (Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding ↔
        Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding) := by
  have hsp : Prof.span (compProfile (O.flags.comp 0 hr)) = s := by
    rw [span_compProfile]
    have := O.e_eq 0 hr
    omega
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [mem_image_col, childBoard_col_iff O hr hY]
    simp only [Fin.coe_castLE]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact hE.col x h0 (by omega)
  · rw [mem_image_row, childBoard_row_iff O hr hY]
    simp only [Fin.coe_castLE]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact hE.row x h0 (by omega)
  · rw [mem_map_revPerm', mem_map_revPerm', mem_image_row, childBoard_row_iff O hr hY]
    simp only [Fin.val_rev, Fin.coe_castLE]
    have e1 : Prof.span P + 1 - ((x : ℕ) + 1) = Prof.span P - x := by omega
    have e2 : s + 1 - ((x : ℕ) + 1) = Prof.span (compProfile (O.flags.comp 0 hr)) - x := by
      omega
    rw [e1, e2, rowAt_span_sub (by omega), rowAt_span_sub (by omega)]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact hE.colR x h0 (by omega)
  · rw [mem_map_revPerm', mem_map_revPerm', mem_image_col, childBoard_col_iff O hr hY]
    simp only [Fin.val_rev, Fin.coe_castLE]
    have e1 : Prof.span P + 1 - ((x : ℕ) + 1) = Prof.span P - x := by omega
    have e2 : s + 1 - ((x : ℕ) + 1) = Prof.span (compProfile (O.flags.comp 0 hr)) - x := by
      omega
    rw [e1, e2, colAt_span_sub (by omega), colAt_span_sub (by omega)]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [h0]; exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact hE.rowR x h0 (by omega)

/-- **The balanced cuts of the mate at `p`, for the proper board and for its turn.** -/
theorem bal_mate_of_bal (P : Profile n) {p : ℕ} (hF : Bal (profRows P) (profCols P) p)
    (hT : Bal (profRows P.rotate) (profCols P.rotate) p) :
    Bal (valSet (Finset.univ.image (Prof.properRow P)))
        (valSet (Finset.univ.image (Prof.properCol P))) p ∧
      Bal (valSet ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding))
        (valSet ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)) p := by
  rw [valSet_image_row, valSet_image_col, valSet_map_rev_col, valSet_map_rev_row]
  exact ⟨hF, hT⟩

/-- **The same, from the two cuts of the proper board of the mate at `p` and `span + 1 - p`.** -/
theorem bal_mate_of_isCut (P : Profile n) {p : ℕ} (hpP : p ≤ Prof.span P)
    (hF : IsCut (Prof.properPaddedInverse P) p)
    (hB : IsCut (Prof.properPaddedInverse P) (Prof.span P + 1 - p)) :
    Bal (valSet (Finset.univ.image (Prof.properRow P)))
        (valSet (Finset.univ.image (Prof.properCol P))) p ∧
      Bal (valSet ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding))
        (valSet ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)) p :=
  bal_mate_of_bal P (bal_of_isCut_profile P hF)
    (bal_rotate_of_bal P hpP (bal_of_isCut_profile P hB))

/-- **The cut of the board of an occurrence at `p`**, from the balance of the mate at `p` and the
agreement of the first `p - 1` positions. -/
theorem childBoard_isCut_p_of_endSel (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r) {p : ℕ}
    (hp0 : 0 < p) (hps : p ≤ s) (hpP : p ≤ Prof.span P)
    (hbal : Bal (profRows P) (profCols P) p)
    (hE : EndSelAgree (compProfile (O.flags.comp k hk)) P (p - 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k LY CY IY) : IsCut LY p := by
  have hsp : Prof.span (compProfile (O.flags.comp k hk)) = s := by
    rw [span_compProfile]
    have := O.e_eq k hk
    omega
  have h1 : heightB P.cells (p - 1) = 1 := heightB_pred_of_bal P hp0 hpP hbal
  refine childBoard_isCut_of_height O hk hY hp0 hps ?_
  rw [heightB_first_eq (B' := P.cells) (fun k' hk' => hE.words_first (by omega) (by omega) hk'), h1]

/-- **The cut of the board of an occurrence at `w + 1`**, from `H_mate(w) = 1`. -/
theorem childBoard_isCut_wp1_of_endSel (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r) {p w : ℕ}
    (hwp : w < p) (hps : p ≤ s) (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1)
    (hE : EndSelAgree (compProfile (O.flags.comp k hk)) P (p - 1))
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k LY CY IY) : IsCut LY (w + 1) := by
  have hsp : Prof.span (compProfile (O.flags.comp k hk)) = s := by
    rw [span_compProfile]
    have := O.e_eq k hk
    omega
  refine childBoard_isCut_of_height O hk hY (by omega) (by omega) ?_
  rw [Nat.add_sub_cancel,
    heightB_first_eq (B' := P.cells) (fun k' hk' => hE.words_first (by omega) (by omega)
      (by omega : k' ≤ p - 1)), hH]

end SkewRestorationClock.Windows
