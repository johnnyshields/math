/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Free.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Cells
import SkewRestorationClock.Cell.PairFLinear
import SkewRestorationClock.Cell.SourceLastCell

/-!
# The border data of the positive read at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`pair_freeFirst` is `freeFirstBorderDataAt_of_cells_last` for the source `pairSrc` and the mate
`pairMate` (`p = 3`, `w = 2`, span `20`, the prime `pairF` of span `5`), conditional on `PairSchur`.
The source side is produced: the matched border is the last or the interior one (`3 ≠ 6` excludes
the first), the child boards exist and are equal, the cuts, the end window `15`, `hcap` and the
linear form of `pairF` are proved.  What stays supplied is the data of the mate: `Hmate`, the
end heads `E.T (±1)` against the child board, the series `W` against the boards of the source and
of the cell profile, and the letter-freeness of the heads.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- Each occurrence of `pairF` in the source has a child board. -/
theorem pairSrc_childBoard_exists (hd : pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF})
    (O : ProfileOcc pairSrc pairF 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- The openings of the occurrences of span `5` in the mate are `6` or `12`. -/
theorem pairMate_start {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 6 ∨ O.a (k + 1) = 12 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact pairMate_span5 _ hc

/-- The facts of the prime of the pair that do not involve the occurrences. -/
theorem pair_basic (hM : PairSchur) :
    Prime pairF ∧ (∀ u ∈ pairF.vars, (u : ℕ) ≤ 5) ∧
      pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF} ∧
      pairSrc.schur ∉ Ideal.span {pairF} ∧ (5 : ℕ+) ∈ pairF.vars := by
  obtain ⟨S, -⟩ := pair_setting hM
  exact ⟨S.hf, S.hfs, S.hd, S.hMne, S.top_mem⟩

/-- **The border data of the positive read at the pair**, from the source side and the named data
of the mate. -/
theorem pair_freeFirst (hM : PairSchur) {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (σ : ℤˣ)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 W j / rhoRow 2 W (Fin.last 2)))
    (hWag : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span (compProfile pairMate_comp1))
        (Prof.properPaddedInverse (compProfile pairMate_comp1)) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span pairMate + 1) (O₂.a 1 - 1) 5)
        (hpt : 3 + 2 ≤ O₂.a 1 - 1) (hps : 3 + 2 ≤ 5), B₂.L = Prof.properPaddedInverse pairMate →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow 2 W ⬝ᵥ x = 0 →
        B₂.headSum 3 2 hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (hEnd : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O₁.mate 0 LY CY IY →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) ∧
      (∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W))
    (hgramP : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 σ := by
  obtain ⟨hf, hfs, hd, hMne, hS5⟩ := pair_basic hM
  obtain ⟨cP, r, hfe, hc, hcL, hr⟩ := pairF_linear
  obtain ⟨c15, c18, k3, k6⟩ := pairSrc_parentCuts
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  -- the openings
  have hst₂ : O₂.a 1 = 6 := by
    obtain ⟨i, hi, hai⟩ := hO₂
    have h12 : O₂.a 1 = 6 ∨ O₂.a 1 = 12 := pairMate_start O₂ O₂.r_pos
    have h1 : O₂.a 1 ≤ O₂.a (i + 1) := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact (O₂.flags.a_lt (by omega : 1 < i + 1) (by omega)).le
    omega
  have hne : O₁.a 1 ≠ O₂.a 1 := by
    have h13 : O₁.a 1 = 3 ∨ O₁.a 1 = 9 := pairSrc_start O₁ O₁.r_pos
    omega
  have hsa : 5 < O₂.a 1 := by omega
  have hP' := pair_properDet_eq hM
  obtain ⟨LY0, CY0, IY0, h0⟩ := pairSrc_childBoard_exists hd O₁ O₁.r_pos
  have hLY : ∀ (k : ℕ) (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LY0 :=
    fun k LY CY IY hk h => pairSrc_childBoard_eq O₁ hk O₁.r_pos h h0
  obtain ⟨hT1, hT2, hgY⟩ := hEnd LY0 CY0 IY0 h0
  have hspanP : Prof.span (compProfile pairMate_comp1) = 5 := span_compProfile pairMate_comp1
  have hw0 : 0 < Prof.span (compProfile pairMate_comp1) := by omega
  have htop : (⟨Prof.span (compProfile pairMate_comp1), hw0⟩ : ℕ+) = (5 : ℕ+) :=
    PNat.eq hspanP
  have hcut := pairSrc_childCuts O₁ O₁.r_pos h0
  refine freeFirstBorderDataAt_of_cells_last (P₁ := pairSrc) (P₂ := pairMate) (f := pairF)
    (s := 5) (p := 3) (w := 2) (a := 15) hf hfs (by norm_num) hd O₁ O₂ hM hMne hP' hsa
    (by norm_num) rfl hW0 hne E B1 σ (compProfile pairMate_comp1) hw0 hf (cP := cP) (r := r)
    (by rw [htop]; exact hfe) hc (by rw [htop]; exact hcL) (by rw [htop]; exact hr)
    (by rw [htop]; exact hS5) 1 (by simp [pairF]) hspanP hB hT hρ hWag Hmate
    ⟨LY0, hT1, hT2, hLY, hcut, hcut, hgY⟩ (by rw [hsp]) c15 c18 k3 k6 hgramP ?_
  intro LYm hL
  have : LY0 = LYm := hL 0 LY0 CY0 IY0 O₁.r_pos h0
  subst this
  exact pairSrc_hcap O₁ O₁.r_pos h0

end SkewRestorationClock.Cell
