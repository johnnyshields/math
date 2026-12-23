/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGen.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceLastSel
import SkewRestorationClock.Cell.CopyHmate
import SkewRestorationClock.Cell.MateHeads

/-!
# The border data of `eq:free-first` from the selections of the windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, `lem:windows`).

`freeFirstBorderDataAt_of_windows` is `freeFirstBorderDataAt_of_cells_last` for the read `σ = 1`
with the four head-level inputs replaced by statements about flags and cuts:

* `Hmate`, the head sum of the first mate border, is `hmate_first` with the initial heads of the
  mate board and of the common cell board `LYm` equal (`window_heads_of_sel`: the first `w + 1`
  rows and columns of the mate board and of `LYm`, and of their turns, have the same selection,
  and the cuts at `w + 1`);
* `hcell`, the terminal heads of `E` as the blocks of `LYm` and of its turn at `p`, is `hET` and
  the star duality `child_turn_head`;
* `hcap`, the initial head of the cell against the parent head at the end window `a`, is
  `hcap_of_sel`.

The inputs left are the cell board `LYm` with its two cuts, the identification of the first
children of the mate and of every child of the source with it, the end heads `E` as the heads of
`LYm`, the cuts and selections at the windows, the letter-freeness and the form of the cell prime.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial

/-- **The border data of the positive read, from the cuts and the selections of the windows.**
`LYm` is the board of the cell (`IsPaddedInverse`, cuts at `w + 1` and `p`, selection `CYm`,
`IYm`); `E` has the heads of `LYm` as `A_+`, `T_+`. -/
theorem freeFirstBorderDataAt_of_windows {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w a : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (hne : O₁.a 1 ≠ O₂.a 1)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    -- the board of the cell
    (LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CYm IYm : Finset (Fin (s + 1)))
    (hYm : IsPaddedInverse (mulMat s jtSeries) LYm CYm IYm) (h0m : (0 : Fin (s + 1)) ∉ CYm)
    (hlm : Fin.last s ∉ IYm) (cY1 : IsCut LYm (w + 1)) (cY2 : IsCut LYm p)
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LYm jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp s LYm jtSeries) 0 0 (w + 1))
    (hET : E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1))
    (hsrcCh : ∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LYm)
    (hmateCh : ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), IsChildBoard O₂.mate 0 LY CY IY → LY = LYm ∧ CY = CYm ∧ IY = IYm)
    -- the first windows of the mate board
    (hwm : w ≤ Prof.span P₂)
    (cM : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properCol P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CYm)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properRow P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IYm)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        (Finset.univ.image (Prof.properRow P₂)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IYm.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        (Finset.univ.image (Prof.properCol P₂)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CYm.map Fin.revPerm.toEmbedding)
    -- the end window of the parent of the source
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hw₁ : a + (w + 1) ≤ Prof.span P₁ + 1)
    (hlowC : ∀ c < w + 1,
      c ∈ posSet (Finset.univ.image (Prof.properCol P₁)) ↔ c ∈ posSet CYm)
    (hlowI : ∀ ρ < w + 1,
      ρ ∈ posSet (Finset.univ.image (Prof.properRow P₁)) ↔ ρ ∈ posSet IYm)
    (hI : winSel 0 w (by omega : 0 + (w + 1) ≤ s + 1) IYm ⊆
      winSel a w hw₁ (Finset.univ.image (Prof.properRow P₁)))
    (hC : winSel a w hw₁ (Finset.univ.image (Prof.properCol P₁)) ⊆
      insert 0 (winSel 0 w (by omega : 0 + (w + 1) ≤ s + 1) CYm)) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 1 := by
  have hturn : E.T (-1) = Operators.blk (projOp s (antiT LYm) jtSeries) p p (w + 1) := by
    have h1 := E.turn (-1)
    rw [neg_neg] at h1
    rw [h1, hEA, child_turn_head hsw hYm h0m hlm cY1 cY2, gram_congr hgramY]
  obtain ⟨LY0, CY0, IY0, hY0, hC0, hI0⟩ :=
    child_board_sel O₁.mate hs O₁.r_pos hd (O₁.mate_occ_eq O₁.r_pos)
  have hLY0 : LY0 = LYm := hsrcCh 0 LY0 CY0 IY0 O₁.r_pos ⟨hY0, hC0, hI0⟩
  have hL := Prof.isPaddedInverse_properPaddedInverse P₂
  have h0M := Prof.properPadded_zero_notMem P₂
  refine freeFirstBorderDataAt_of_cells_last (a := a) hf hfs hs hd O₁ O₂ hM hMne hP hsa hp hsw hW0
    hne E B1 1 P hw0 hfP hfe hc hcL hr hS ε hPf hspan hB hT hρ hWag ?_
    ⟨LYm, hET, hturn, hsrcCh, cY1, cY2, hgramY⟩ hmwa c1 c2 k1 k2 hgramP ?_
  · intro B₂ hpt hps hBL ⟨LY, CY, IY, hch, hBY⟩ x _
    obtain ⟨rfl, rfl, rfl⟩ := hmateCh LY CY IY hch
    have hw := window_heads_of_sel (p := p) hsw hwm hL h0M hYm h0m cY1 cY2 cM cMT hCF hIF hCT hIT
    have key := hmate_first E B₂ hpt hps hsw hYm h0m hlm cY1 cY2 hBY hgramY
      (by rw [hBL]; exact hEA.trans hw.1.symm) (by rw [hBL]; exact hw.1) B1 (by rw [hBL]; exact hB1)
    rw [key, Matrix.add_mulVec]
  · intro LYm' hL'
    have := hL' 0 LY0 CY0 IY0 O₁.r_pos ⟨hY0, hC0, hI0⟩
    rw [← this, hLY0]
    exact hcap_of_sel P₁ hYm h0m hw₁ (by omega) c1 c2 (by simpa using cY1) hlowC hlowI hI hC

end SkewRestorationClock.Cell
