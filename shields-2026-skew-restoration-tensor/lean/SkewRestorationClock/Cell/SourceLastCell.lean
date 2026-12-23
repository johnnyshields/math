/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceLastCell.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceCompositeCell
import SkewRestorationClock.Cell.SourceEnd
import SkewRestorationClock.Cell.FreeFirstSource

/-!
# The last border of a source whose end window has a base-height cut pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`".

For the last border of the source (turned parent on the left, last child on the right) the head sum
is the block at `p` of the turned parent plus the terminal block of the child.  By star duality
(`blk_projOp_antiT_adj`, the parent cuts at the end window `a`) the first is the adjoint of the
parent head at `a`; by `child_turn_head` the turned terminal block of the child is the adjoint of
its initial block.  The two agree on `R_0` when the child initial head agrees with the parent head
at `a` off the first row (`hcap`).  No neutral head of a cell window, cap or translation is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino
  Matrix PowerSeries

/-- **`hsrc` for the last border of the source, from the cell.**  `Lp` is the parent board
(cuts `c1, c2` at the end window `a` and `k1, k2` of its turn), `LYm` the child board of the last
cell with `B.Y = LYm`; `E.T (±1)` are the terminal block of `LYm` and of its turn
(`hT1`, `hT2`).  `hcap`: the initial head of the child agrees with the parent head at `a` off the
first row. -/
theorem hsrc_last_cell {w m m' s p a t₁ : ℕ} {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) {Lp : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    {C I : Finset (Fin (m' + 1))} (hY : IsPaddedInverse (mulMat m' jtSeries) Lp C I)
    (h0 : (0 : Fin (m' + 1)) ∉ C) (hl : Fin.last m' ∉ I)
    (B : BorderHeads jtSeries m (m' + 1) t₁ s) (hpt : p + w ≤ t₁) (hps : p + w ≤ s)
    (hBL : B.L = antiT Lp) (hmwa : a + (w + 1) + p = m' + 1)
    (c1 : IsCut Lp a) (c2 : IsCut Lp (a + (w + 1))) (k1 : IsCut (antiT Lp) p)
    (k2 : IsCut (antiT Lp) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w → coeff i (boardW m' Lp jtSeries) = coeff i W)
    {LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hYm : IsPaddedInverse (mulMat s jtSeries) LYm CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hlY : Fin.last s ∉ IY) (hs : p + w = s) (cY1 : IsCut LYm (w + 1)) (cY2 : IsCut LYm p)
    (hBY : B.Y = LYm)
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LYm jtSeries) = coeff i W)
    (hcap : InitialCap (Operators.blk (projOp s LYm jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m' Lp jtSeries) a a (w + 1)))
    (hT1 : E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp s (antiT LYm) jtSeries) p p (w + 1)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  intro x hx
  have hU : constantCoeff (unitU m' Lp jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hY h0]; exact one_ne_zero
  have hY' := isPaddedInverse_antiT hY
  have hU' : constantCoeff (unitU m' (antiT Lp) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hY' (by
      intro h
      rw [mem_map_rev, Fin.rev_zero] at h
      exact hl h)]
    exact one_ne_zero
  have key := blk_projOp_antiT_adj (w := w) (m := m') (a := a) (a' := p) hmwa c1 c2 k1 k2 hU hU'
  have key' : Operators.blk (projOp m' (antiT Lp) jtSeries) p p (w + 1) =
      adj (gram w (boardW m' Lp jtSeries)) (Operators.blk (projOp m' Lp jtSeries) a a (w + 1)) := by
    unfold boardW wOf
    rw [← mul_assoc]
    exact key
  have hturn := child_turn_head hs hYm h0Y hlY cY1 cY2
  rw [headSum_eq, hBL, hBY, key', hT1, hT2, hturn, gram_congr hgramP, gram_congr hgramY,
    Matrix.add_mulVec, Matrix.add_mulVec]
  have hea := end_pair_action (W := W) _ _ hcap x hx
  rw [← hea]
  exact add_comm _ _

section Assembly

open MvPolynomial

/-- **The border data of the positive read: interior and last borders of the source from the
cell.**  The first border of the mate is matched with a border of the source of the first, interior
or last shape (`source_border_cases`).  `hne` excludes the first shape.  The interior shape is
`hsrc_interior_cell`; the last shape is `hsrc_last_cell` with the parent cuts at the end window
`a` and the cell board `LYm` of `hcell`. -/
theorem freeFirstBorderDataAt_of_cells_last {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w a : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (hne : O₁.a 1 ≠ O₂.a 1)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) s)
        (hpt : p + w ≤ O₂.a 1 - 1) (hps : p + w ≤ s), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (hcell : ∃ LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField,
      E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1) ∧
      E.T (-1) = Operators.blk (projOp s (antiT LYm) jtSeries) p p (w + 1) ∧
      (∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CY IY : Finset (Fin (s + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LYm) ∧
      IsCut LYm (w + 1) ∧ IsCut LYm p ∧
      (∀ i, i ≤ w → coeff i (boardW s LYm jtSeries) = coeff i W))
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hcap : ∀ LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField,
      (∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CY IY : Finset (Fin (s + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LYm) →
      InitialCap (Operators.blk (projOp s LYm jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a
          (w + 1))) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 σ := by
  obtain ⟨B₂, hB₂L, hch₂, hreg₂, hcases⟩ :=
    source_border_cases hf hfs hs hd O₁ O₂ hM hMne hP hsa
  obtain ⟨LYm, hT1, hT2, hLY, cY1, cY2, hgramY⟩ := hcell
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 O₂.r_pos; rwa [zero_add] at this
  have hpt₂ : p + w ≤ O₂.a 1 - 1 := by omega
  have hps : p + w ≤ s := by omega
  have hm1 : Prof.span P + 1 ≤ O₂.mate.e 0 := by omega
  have hd₂ : s ≤ O₂.mate.e 0 := by omega
  rcases hcases with ⟨B₁, ha1, -⟩ |
    ⟨B₁, ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩, hreg₁, hsm⟩ |
    ⟨B₁, hB₁L, ⟨k, LYk, CYk, IYk, hrk, hchk, hBY⟩, hreg₁, hsm⟩
  · exact absurd ha1 hne
  · have hl : LYl = LYm := hLY k LYl CYl IYl (by omega) hchl
    have hr' : LYr = LYm := hLY (k + 1) LYr CYr IYr hlt hchr
    have hsrc : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₁.headSum p w hps hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := fun x _ => by
      rw [hsrc_interior_cell E B₁ hps hps (hBL.trans hl) (by rw [hBY, hr']) hT1 hT2]
    exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hps hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx, hsrc, hB, hT, hρ, hWag⟩
  · have hl : LYk = LYm := hLY k LYk CYk IYk (by omega) hchk
    subst hl
    have hpt₁ : p + w ≤ O₂.mate.e 0 - s - 1 := by omega
    obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₁.mate (k := k) (by change k < O₁.r; omega) hchk
    have hsrc : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₁.headSum p w hpt₁ hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x :=
      hsrc_last_cell E (Prof.isPaddedInverse_properPaddedInverse P₁)
        (Prof.properPadded_zero_notMem P₁) (Prof.properPadded_last_notMem P₁) B₁ hpt₁ hps hB₁L
        hmwa c1 c2 k1 k2 hgramP hchk.1 h0Y hlY hsw cY1 cY2 hBY hgramY (hcap _ hLY) hT1 hT2
    exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx, hsrc, hB, hT, hρ, hWag⟩

end Assembly

end SkewRestorationClock.Cell
