/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20Free.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20Src
import SkewRestorationClock.Cell.PairFLinear
import SkewRestorationClock.Cell.SourceLastCell

/-!
# The border data of the positive read at the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`b20_freeFirst` is `freeFirstBorderDataAt_of_cells_last` for the source `b20Partner` (cell
`[6, 11]`) and the mate `b20Mate` (cell `[9, 14]`, first opening `9 > s = 5`), `p = 3`, `w = 2`,
span `20`, the prime `pairF` of span `5`.  The Schur equality of the pair is proved
(`b20Schur`).  The source side is produced: the matched border is the last or the interior one
(`6 ≠ 9` excludes the first), the child boards exist and are equal, the cuts, the end window `15`,
`hcap` and the linear form of `pairF` are proved.  What stays supplied is the data of the mate:
`Hmate`, the end heads `E.T (±1)` against the child board, the series `W` against the boards of
the source and of the cell profile, and the letter-freeness of the heads.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- The opening of an occurrence of span `5` in the mate is `9`. -/
theorem b20Mate_start {f : Lambda} (O : ProfileOcc b20Mate f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 9 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact b20Mate_span5 _ hc

/-- Each occurrence of `pairF` in the source has a child board. -/
theorem b20Src_childBoard_exists (hd : pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF})
    (O : ProfileOcc b20Partner pairF 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- The facts of the prime of the pair that do not involve the occurrences. -/
theorem b20_basic :
    Prime pairF ∧ (∀ u ∈ pairF.vars, (u : ℕ) ≤ 5) ∧
      pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF} ∧
      b20Partner.schur ∉ Ideal.span {pairF} ∧ (5 : ℕ+) ∈ pairF.vars := by
  obtain ⟨S, -⟩ := b20_setting
  have h := b20_f_mate
  have hf : Prime (compProfile b20Mate_comp).schur := S.hf
  rw [h] at hf
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · have := S.hfs; rw [h] at this; exact this
  · have := S.hd; rw [h] at this; exact this
  · have := S.hMne; rw [h] at this; exact this
  · have := S.top_mem; rw [h] at this; exact this

/-- **The border data of the positive read at the pair**, from the source side and the named data
of the mate. -/
theorem b20_freeFirst {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc b20Partner pairF 5) (O₂ : ProfileOcc b20Mate pairF 5)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (σ : ℤˣ)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 W j / rhoRow 2 W (Fin.last 2)))
    (hWag : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span (compProfile b20Mate_comp))
        (Prof.properPaddedInverse (compProfile b20Mate_comp)) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span b20Mate + 1) (O₂.a 1 - 1) 5)
        (hpt : 3 + 2 ≤ O₂.a 1 - 1) (hps : 3 + 2 ≤ 5), B₂.L = Prof.properPaddedInverse b20Mate →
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
      coeff i (boardW (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 σ := by
  obtain ⟨hf, hfs, hd, hMne, hS5⟩ := b20_basic
  obtain ⟨cP, r, hfe, hc, hcL, hr⟩ := pairF_linear
  obtain ⟨c15, c18, k3, k6⟩ := b20Src_parentCuts
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have hst₂ : O₂.a 1 = 9 := b20Mate_start O₂ O₂.r_pos
  have hne : O₁.a 1 ≠ O₂.a 1 := by
    have h6 : O₁.a 1 = 6 := b20Src_start O₁ O₁.r_pos
    omega
  have hsa : 5 < O₂.a 1 := by omega
  have hP' := properDet_eq_of_schur_eq b20Schur.symm b20_xi_zero
  obtain ⟨LY0, CY0, IY0, h0⟩ := b20Src_childBoard_exists hd O₁ O₁.r_pos
  have hLY : ∀ (k : ℕ) (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LY0 :=
    fun k LY CY IY hk h => b20Src_childBoard_eq O₁ hk O₁.r_pos h h0
  obtain ⟨hT1, hT2, hgY⟩ := hEnd LY0 CY0 IY0 h0
  have hspanP : Prof.span (compProfile b20Mate_comp) = 5 := span_compProfile b20Mate_comp
  have hw0 : 0 < Prof.span (compProfile b20Mate_comp) := by omega
  have htop : (⟨Prof.span (compProfile b20Mate_comp), hw0⟩ : ℕ+) = (5 : ℕ+) :=
    PNat.eq hspanP
  have hPs : (compProfile b20Mate_comp).schur = pairF := b20_f_mate
  have hcut := b20Src_childCuts O₁ O₁.r_pos h0
  refine freeFirstBorderDataAt_of_cells_last (P₁ := b20Partner) (P₂ := b20Mate) (f := pairF)
    (s := 5) (p := 3) (w := 2) (a := 15) hf hfs (by norm_num) hd O₁ O₂ b20Schur.symm hMne hP' hsa
    (by norm_num) rfl hW0 hne E B1 σ (compProfile b20Mate_comp) hw0 (by rw [hPs]; exact hf)
    (cP := cP) (r := r)
    (by rw [hPs, htop]; exact hfe) hc (by rw [htop]; exact hcL) (by rw [htop]; exact hr)
    (by rw [hPs, htop]; exact hS5) 1 (by simp [hPs]) hspanP hB hT hρ hWag Hmate
    ⟨LY0, hT1, hT2, hLY, hcut, hcut, hgY⟩ (by rw [hsp]) c15 c18 k3 k6 hgramP ?_
  intro LYm hL
  have : LY0 = LYm := hL 0 LY0 CY0 IY0 O₁.r_pos h0
  subst this
  exact b20Src_hcap O₁ O₁.r_pos h0

end SkewRestorationClock.Cell
