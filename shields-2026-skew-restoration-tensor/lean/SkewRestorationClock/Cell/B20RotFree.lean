/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotFree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20RotSrc
import SkewRestorationClock.Cell.PairFLinear
import SkewRestorationClock.Cell.SourceLastCell

/-!
# The border data of the read `σ = -1` at the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`b20R_freeFirst` is `freeFirstBorderDataAt_of_cells_last` for the half-turn pair: the source
`b20PartnerR` (cell `[9, 14]`) and the mate `b20MateR` (cell `[6, 11]`, first opening `6 > s = 5`),
`p = 3`, `w = 2`, span `20`, the prime `pairF`.  The border data of the read `σ = -1` of
`(b20Partner, b20Mate)` is that of the read `σ = +1` of this pair.  As for `b20_freeFirst`, the
source side is produced and the mate side is supplied.


It witnesses that the border data of the read `σ = -1` has its source side produced at the pair. The
conclusion of the first-head argument at `b20Mate` is `b20Mate_firstHeadBetween_direct`
(`N20bFirstDirect`), by computation; the hypotheses of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

theorem b20R_minor_mate : bd toep (window (profRows b20MateR) 6 (6 + 5 + 1))
    (window (profCols b20MateR) 6 (6 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  have hr : window (profRows b20MateR) 6 (6 + 5 + 1) = {8, 10, 11} := by
    rw [b20MateR_rows]; decide +kernel
  have hc : window (profCols b20MateR) 6 (6 + 5 + 1) = {6, 8, 9} := by
    rw [b20MateR_cols]; decide +kernel
  rw [hr, hc]
  have h1 := Grid.bd_toep_shift ({2, 4, 5} : Finset ℕ) {0, 2, 3} (by decide) 6
  have h2 := bd_toep_reflect (N := 5) ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) (by decide)
  have e1 : Finset.image (fun x : ℕ => 5 - x) ({0, 1, 3} : Finset ℕ) = {2, 4, 5} := by decide
  have e2 : Finset.image (fun x : ℕ => 5 - x) ({2, 3, 5} : Finset ℕ) = {0, 2, 3} := by decide
  rw [← h2, e1, e2, ← h1]
  congr 1

theorem b20R_minor_partner : bd toep (window (profRows b20PartnerR) 9 (9 + 5 + 1))
    (window (profCols b20PartnerR) 9 (9 + 5 + 1)) = bd toep ({2, 3, 5} : Finset ℕ) {0, 1, 3} := by
  have hr : window (profRows b20PartnerR) 9 (9 + 5 + 1) = {11, 13, 14} := by
    rw [b20PartnerR_rows]; decide +kernel
  have hc : window (profCols b20PartnerR) 9 (9 + 5 + 1) = {9, 11, 12} := by
    rw [b20PartnerR_cols]; decide +kernel
  rw [hr, hc]
  have h1 := Grid.bd_toep_shift ({2, 4, 5} : Finset ℕ) {0, 2, 3} (by decide) 9
  have h2 := bd_toep_reflect (N := 5) ({2, 3, 5} : Finset ℕ) {0, 1, 3} (by decide) (by decide)
  have e1 : Finset.image (fun x : ℕ => 5 - x) ({0, 1, 3} : Finset ℕ) = {2, 4, 5} := by decide
  have e2 : Finset.image (fun x : ℕ => 5 - x) ({2, 3, 5} : Finset ℕ) = {0, 2, 3} := by decide
  rw [← h2, e1, e2, ← h1]
  congr 1

theorem b20R_f_mate : (compProfile b20MateR_comp).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (11 : ℕ) + 1 = 6 + 5 + 1 from rfl]
  exact b20R_minor_mate

theorem b20R_f_partner : (compProfile b20PartnerR_comp).schur = pairF := by
  rw [pairF_eq_minor, compProfile_schur, show (14 : ℕ) + 1 = 9 + 5 + 1 from rfl]
  exact b20R_minor_partner

/-- The opening of an occurrence of span `5` in the rotated mate is `6`. -/
theorem b20RMate_start {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 6 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact b20MateR_span5 _ hc

/-- Each occurrence of `pairF` in the source has a child board. -/
theorem b20RSrc_childBoard_exists (hd : pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF})
    (O : ProfileOcc b20PartnerR pairF 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- The facts of the prime of the pair that do not involve the occurrences. -/
theorem b20R_basic :
    Prime pairF ∧ (∀ u ∈ pairF.vars, (u : ℕ) ≤ 5) ∧
      pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF} ∧
      b20PartnerR.schur ∉ Ideal.span {pairF} ∧ (5 : ℕ+) ∈ pairF.vars := by
  have S := b20R_setting
  have h : (compProfile b20Mate_comp).schur = pairF := b20_f_mate
  have hf : Prime (compProfile b20Mate_comp).schur := S.hf
  rw [h] at hf
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · have := S.hfs; rw [h] at this; exact this
  · have := S.hd; rw [h] at this; exact this
  · have := S.hMne; rw [h] at this; exact this
  · have := S.top_mem; rw [h] at this; exact this

/-- **The border data of the positive read at the pair**, from the source side and the named data
of the mate. -/
theorem b20R_freeFirst {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (σ : ℤˣ)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 W j / rhoRow 2 W (Fin.last 2)))
    (hWag : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span (compProfile b20MateR_comp))
        (Prof.properPaddedInverse (compProfile b20MateR_comp)) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span b20MateR + 1) (O₂.a 1 - 1) 5)
        (hpt : 3 + 2 ≤ O₂.a 1 - 1) (hps : 3 + 2 ≤ 5), B₂.L = Prof.properPaddedInverse b20MateR →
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
      coeff i (boardW (Prof.span b20PartnerR) (Prof.properPaddedInverse b20PartnerR) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 σ := by
  obtain ⟨hf, hfs, hd, hMne, hS5⟩ := b20R_basic
  obtain ⟨cP, r, hfe, hc, hcL, hr⟩ := pairF_linear
  obtain ⟨c15, c18, k3, k6⟩ := b20RSrc_parentCuts
  have hsp : Prof.span b20PartnerR = 20 := b20PartnerR_span
  have hst₂ : O₂.a 1 = 6 := b20RMate_start O₂ O₂.r_pos
  have hne : O₁.a 1 ≠ O₂.a 1 := by
    have h9 : O₁.a 1 = 9 := b20RSrc_start O₁ O₁.r_pos
    omega
  have hsa : 5 < O₂.a 1 := by omega
  have hP' := b20R_setting.hP
  obtain ⟨LY0, CY0, IY0, h0⟩ := b20RSrc_childBoard_exists hd O₁ O₁.r_pos
  have hLY : ∀ (k : ℕ) (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LY0 :=
    fun k LY CY IY hk h => b20RSrc_childBoard_eq O₁ hk O₁.r_pos h h0
  obtain ⟨hT1, hT2, hgY⟩ := hEnd LY0 CY0 IY0 h0
  have hspanP : Prof.span (compProfile b20MateR_comp) = 5 := span_compProfile b20MateR_comp
  have hw0 : 0 < Prof.span (compProfile b20MateR_comp) := by omega
  have htop : (⟨Prof.span (compProfile b20MateR_comp), hw0⟩ : ℕ+) = (5 : ℕ+) :=
    PNat.eq hspanP
  have hPs : (compProfile b20MateR_comp).schur = pairF := b20R_f_mate
  have hcut := b20RSrc_childCuts O₁ O₁.r_pos h0
  refine freeFirstBorderDataAt_of_cells_last (P₁ := b20PartnerR) (P₂ := b20MateR) (f := pairF)
    (s := 5) (p := 3) (w := 2) (a := 15) hf hfs (by norm_num) hd O₁ O₂ b20R_setting.hM hMne hP' hsa
    (by norm_num) rfl hW0 hne E B1 σ (compProfile b20MateR_comp) hw0 (by rw [hPs]; exact hf)
    (cP := cP) (r := r)
    (by rw [hPs, htop]; exact hfe) hc (by rw [htop]; exact hcL) (by rw [htop]; exact hr)
    (by rw [hPs, htop]; exact hS5) 1 (by simp [hPs]) hspanP hB hT hρ hWag Hmate
    ⟨LY0, hT1, hT2, hLY, hcut, hcut, hgY⟩ (by rw [hsp]) c15 c18 k3 k6 hgramP ?_
  intro LYm hL
  have : LY0 = LYm := hL 0 LY0 CY0 IY0 O₁.r_pos h0
  subst this
  exact b20RSrc_hcap O₁ O₁.r_pos h0

end SkewRestorationClock.Cell
