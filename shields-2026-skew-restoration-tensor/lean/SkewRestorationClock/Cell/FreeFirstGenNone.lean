/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGenNone.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Cell.FreeFirstGenPrime
import SkewRestorationClock.Cell.CopyTerminal

/-!
# The two-free-heads case: from `eq:free-first` and the initial inclusion

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By the one-start argument and `lem:two-starts`, only the two free first heads
remain.  It suffices that the first internal head in one read lie between its actual caps.  The
terminal containment in that head follows from `eq:free-first` by the two tests [...] We prove the
other inclusion."

`admission_of_free_incl`: for a mate `Pm`, a cell `Q` with the windows of `lem:windows`
(`WindowsAgree p Q.cells Pm.cells`), the first internal head at `a`, the terminal window `b`, the
cuts of the proper board of the mate at `a`, `a + w + 1`, `b`, `eq:free-first` for the first head
(`hfree`: `B_a x = T x` on `R_0`) and the initial inclusion `Incl w a`, the cell admits a legal
mark.  The terminal inclusions are not inputs: they follow from `hfree`
(`terminal_col_in_head`, `terminal_row_out_head`).  `hfree` is the conclusion of
`freeFirst_at_of_border_data` applied to the border data of `freeFirstBorderDataAt_of_windows'`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial

/-- **`hnone` from `eq:free-first` and the initial inclusion.** -/
theorem admission_of_free_incl {n k : ℕ} (Pm : Profile n) (Q : Profile k) (hk : 1 ≤ k)
    {a b p w : ℕ} (hp : 2 ≤ p) (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span Pm)
    (hw0 : 0 + (w + 1) ≤ Prof.span Pm + 1) (hws : a + (w + 1) ≤ Prof.span Pm + 1)
    (ca : IsCut (Prof.properPaddedInverse Pm) a)
    (caw : IsCut (Prof.properPaddedInverse Pm) (a + (w + 1)))
    (cb : IsCut (Prof.properPaddedInverse Pm) b)
    (hinc : Incl w a hw0 hws (Finset.univ.image (Prof.properCol Pm))
      (Finset.univ.image (Prof.properRow Pm)))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) a a (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) b b
          (w + 1) *ᵥ x)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0 : IsCut (Prof.properPaddedInverse Q) (w + 1)) (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : WindowsAgree p Q.cells Pm.cells) :
    AdmitsLegalMark p w Q.cells :=
  admission_of_windows Pm Q hk hp hw hb hbm hw0 hws
    (firstHeadBetween_of_incl hbm (Prof.isPaddedInverse_properPaddedInverse Pm)
      (Prof.properPadded_zero_notMem Pm) (Prof.properPadded_last_notMem Pm) hw0 hws ca caw cb hinc
      hfree) hconn hspan c0 cp hWA

/-- **`eq:free-first` for the first head of the mate, from the windows** (the plus read): the first
head at `p` acts as the terminal head at `m - w` on `R_0`, for `W` the series of the cell board. -/
theorem hfree_of_windows {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w a : ℕ} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (hne : O₁.a 1 ≠ O₂.a 1)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree s.toPNat' (B1 1 i k)) (hT : ∀ τ i k, LetterFree s.toPNat' (E.T τ i k))
    (hρ : ∀ j, LetterFree s.toPNat' (rhoRow w W j / rhoRow w W (Fin.last w)))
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
      (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY → LY = LYm ∧ CY = CYm ∧ IY = IYm)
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
    ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  have hdata := freeFirstBorderDataAt_of_windows' hf hfs hs hd O₁ O₂ hM hMne hP hsa hp hsw hW0 hne
    E B1 P hw0 ε hPf hspan hB hT hρ hWag LYm CYm IYm hYm h0m hlm cY1 cY2 hgramY hEA hET hB1 hsrcCh
    hmateCh hwm cM cMT hCF hIF hCT hIT hmwa c1 c2 k1 k2 hgramP hw₁ hlowC hlowI hI hC
  have hlift := hlift_of_profileOcc hf O₂ hs hd
  have hff := freeFirst_at_of_border_data hf hW0 hlift E B1 1 hdata
  obtain ⟨-, -, -, hTT, -⟩ := terminal_blocks_of_sel hsw hwm
    (Prof.isPaddedInverse_properPaddedInverse P₂) (Prof.properPadded_zero_notMem P₂)
    (Prof.properPadded_last_notMem P₂) cM cMT hYm h0m hlm cY1 cY2 hCF hIF hCT hIT
  intro x hx
  have := hff x hx
  rw [hB1, hET, ← hTT] at this
  exact this

end SkewRestorationClock.Cell
