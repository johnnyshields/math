/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Free.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.P4Cells
import SkewRestorationClock.Cell.P4Linear
import SkewRestorationClock.Cell.SourceLastCell

/-!
# The border data of the positive read at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`p4_freeFirst` is `freeFirstBorderDataAt_of_cells_last` for the source `p4Mate` and the mate
`p4Src` (`p = 4`, `w = 1`, span `17`, the prime `p4F` of span `5`, the end window `12`).  The
source side is produced; the data of the mate (`Hmate`, `hEnd`, the series `W`, the
letter-freeness) are the hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- Each occurrence of `p4F` in the source has a child board. -/
theorem p4M_childBoard_exists (hd : pderiv (5 : ℕ).toPNat' p4F ∉ Ideal.span {p4F})
    (O : ProfileOcc p4Mate p4F 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- The opening of an occurrence of span `5` in the mate is `8`. -/
theorem p4S_start {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 8 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact p4Src_span5 _ hc

/-- The facts of the prime of the pair that do not involve the occurrences. -/
theorem p4_basic :
    Prime p4F ∧ (∀ u ∈ p4F.vars, (u : ℕ) ≤ 5) ∧
      pderiv (5 : ℕ).toPNat' p4F ∉ Ideal.span {p4F} ∧
      p4Mate.schur ∉ Ideal.span {p4F} ∧ (5 : ℕ+) ∈ p4F.vars := by
  obtain ⟨S, -⟩ := p4_setting
  refine ⟨S.hf, S.hfs, S.hd, ?_, S.top_mem⟩
  have := S.hMne
  rw [p4Schur] at this
  exact this

/-- **The border data of the positive read at the `p = 4` pair**, from the source side and the
named data of the mate. -/
theorem p4_freeFirst {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc p4Mate p4F 5) (O₂ : ProfileOcc p4Src p4F 5)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 1 W) (B1 : ℤˣ → Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField)
    (σ : ℤˣ)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 1 W j / rhoRow 1 W (Fin.last 1)))
    (hWag : ∀ i, i ≤ 1 →
      coeff i (boardW (Prof.span (compProfile p4Src_comp))
        (Prof.properPaddedInverse (compProfile p4Src_comp)) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span p4Src + 1) (O₂.a 1 - 1) 5)
        (hpt : 4 + 1 ≤ O₂.a 1 - 1) (hps : 4 + 1 ≤ 5), B₂.L = Prof.properPaddedInverse p4Src →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow 1 W ⬝ᵥ x = 0 →
        B₂.headSum 4 1 hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (hEnd : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O₁.mate 0 LY CY IY →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 4 4 (1 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 4 4 (1 + 1) ∧
      (∀ i, i ≤ 1 → coeff i (boardW 5 LY jtSeries) = coeff i W))
    (hgramP : ∀ i, i ≤ 1 →
      coeff i (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt p4F S (O₂.mate.e 0) 4 E B1 σ := by
  obtain ⟨hf, hfs, hd, hMne, hS5⟩ := p4_basic
  obtain ⟨cP, r, hfe, hc, hcL, hr⟩ := p4F_linear
  obtain ⟨c12, c14, k4, k6⟩ := p4M_parentCuts
  have hsp : Prof.span p4Mate = 17 := p4Mate_span
  have hst₂ : O₂.a 1 = 8 := p4S_start O₂ O₂.r_pos
  have hne : O₁.a 1 ≠ O₂.a 1 := by
    have h4 : O₁.a 1 = 4 := p4M_start O₁ O₁.r_pos
    omega
  have hsa : 5 < O₂.a 1 := by omega
  have hP' : (jtMatrix (p4Mate.xi ∘ Fin.succ) (p4Mate.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (p4Src.xi ∘ Fin.succ) (p4Src.zeta ∘ Fin.castSucc)).det :=
    properDet_eq_of_schur_eq p4Schur.symm p4_xi_zero.symm
  obtain ⟨LY0, CY0, IY0, h0⟩ := p4M_childBoard_exists hd O₁ O₁.r_pos
  have hLY : ∀ (k : ℕ) (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LY0 :=
    fun k LY CY IY hk h => p4M_childBoard_eq O₁ hk O₁.r_pos h h0
  obtain ⟨hT1, hT2, hgY⟩ := hEnd LY0 CY0 IY0 h0
  have hspanP : Prof.span (compProfile p4Src_comp) = 5 := span_compProfile p4Src_comp
  have hw0 : 0 < Prof.span (compProfile p4Src_comp) := by omega
  have htop : (⟨Prof.span (compProfile p4Src_comp), hw0⟩ : ℕ+) = (5 : ℕ+) := PNat.eq hspanP
  have hcuts := p4M_childCuts O₁ O₁.r_pos h0
  have hfP : Prime (compProfile p4Src_comp).schur := by rw [p4Src_f]; exact hf
  refine freeFirstBorderDataAt_of_cells_last (P₁ := p4Mate) (P₂ := p4Src) (f := p4F)
    (s := 5) (p := 4) (w := 1) (a := 12) hf hfs (by norm_num) hd O₁ O₂ p4Schur.symm hMne hP' hsa
    (by norm_num) rfl hW0 hne E B1 σ (compProfile p4Src_comp) hw0 hfP (cP := cP) (r := r)
    (by rw [p4Src_f, htop]; exact hfe) hc (by rw [htop]; exact hcL) (by rw [htop]; exact hr)
    (by rw [p4Src_f, htop]; exact hS5) 1 (by rw [p4Src_f]; simp) hspanP hB hT hρ hWag Hmate
    ⟨LY0, hT1, hT2, hLY, hcuts.1, hcuts.2, hgY⟩ (by rw [hsp]) c12 c14 k4 k6 hgramP ?_
  intro LYm hL
  have : LY0 = LYm := hL 0 LY0 CY0 IY0 O₁.r_pos h0
  subst this
  exact p4M_hcap O₁ O₁.r_pos h0

end SkewRestorationClock.Cell
