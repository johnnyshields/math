/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceCell
import SkewRestorationClock.Cell.SourceStrip
import SkewRestorationClock.Cell.FreeFirstSource
import SkewRestorationClock.Cell.CopyPrime
import SkewRestorationClock.Cell.CopyEnds
import SkewRestorationClock.Cell.ChildStrip
import SkewRestorationClock.Strip.WordsCellCuts

/-!
# The head sum of the source border for a composite source `ω ∘ A`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

The row-strip versions (`hsrc_first_strip`, `hsrc_last_strip`, `hsrc_interior_strip`) are vacuous
(a row strip carries no occurrence of a prime of span `≥ p`).  Here the source is `ω.compose A` for
a connected outer `A` whose cells are components.  The facts of the row strip that are not known
for `A` are the fields of `CompositeCaps`; each is a hypothesis, with the module that proves the
row case.

Caveat (satisfiability).  `CompositeCaps` is false at the two-cell witness (chart-figure mark,
outer `(3,3,2)/(1)`, numerical evidence, not a Lean statement): the fields `translate` (the heads at
a cell start and a cell end differ in the first row) and `adj` fail there.  For a composite
`ω ∘ A` with cells at height `2` the parent board has the cuts at the outer ends of a cell
(`c p`, `(c + 1) p + w + 1`, from `heightB A (c - 1) = heightB A (c + 1) = 1`) but not at the inner
window ends, so `neutralHead ω A p a` at a cell window is not a head with both cuts.  The results
below that assume `CompositeCaps` (`hsrc_first_comp`, `hsrc_interior_comp`, `hsrc_last_comp`,
`CompCellData.heads`, `freeFirstBorderDataAt_of_comp_source`) therefore have contradictory
hypotheses at that witness and are not used.  What is established for composites is the equality of
consecutive child boards from the outer bits (`Strip.equalSourceCells_composite_of_onGrid`), the
grid positions of the occurrence starts (`Strip.occOnGrid_of_source_grid`) and the cuts at the
outer ends of a cell (`Strip.isCut_compose_private`, `isCut_compose_head`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Windows SkewRestorationClock.Domino Matrix PowerSeries

/-- **The neutral-head calculus of the source `ω ∘ A`, as named inputs.**  `Γ = 𝓗 · gammaPair`.
* `translate`: the neutral heads at the internal windows coincide (`NeutralTranslate`); row case
  proved by `Strip.neutralTranslate_strip` (`neutralHead_translate`); general `A` missing;
* `capA`: the neutral head at the window `a` agrees with the initial head off the first row
  (`capIdentification_strip_pair`, `.2.1`); row case proved by `Strip/WordsCap`; general `A`
  missing;
* `capB`: the same for the turned heads (`capIdentification_strip_pair`, `.1`); row case proved by
  `Strip/WordsCap`; general `A` missing;
* `adj`: the turned neutral head at `k` is the adjoint of the neutral head at `a`, `M = a + k`
  (`neutralHeadTurn_eq_adj`); row case proved by `Strip/WordsCap`; general `A` missing. -/
structure CompositeCaps (ω : MarkedInner) (A : Diagram) (p M : ℕ) (Γ : LambdaField⟦X⟧) : Prop where
  translate : ∀ a a', 1 ≤ a → a < M → 1 ≤ a' → a' < M →
    NeutralTranslate (neutralHead ω A p a) (neutralHead ω A p a')
  capA : ∀ a, 1 ≤ a → a < M → InitialCap (neutralHead ω A p 0) (neutralHead ω A p a)
  capB : ∀ k, 1 ≤ k → k < M →
    InitialCap (neutralHeadTurn ω A p 0) (neutralHeadTurn ω A p k)
  adj : ∀ a k, 1 ≤ a → 1 ≤ k → M = a + k →
    neutralHeadTurn ω A p k = adj (gram ω.width Γ) (neutralHead ω A p a)

section Heads

variable {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1)) {ω : MarkedInner}
  {A : Diagram} {p M : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p) (hPF : PF.cells = ω.compose A)
  (hspan : Prof.span PF = M * p + ω.width) (hS : PF.schur = PH.schur)
  (hm : Prof.span PH = Prof.span PF) {CH IH : Finset (Fin (Prof.span PF + 1))}
  (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
    IH)
  (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
  {Γ : LambdaField⟦X⟧} (caps : CompositeCaps ω A p M Γ)
  (hgm : Operators.gram ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) =
    Operators.gram ω.width Γ)
  (E : EndHeads LambdaField ω.width
    (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
  (hEA1 : E.A 1 = Operators.blk
    (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
  (hEA2 : E.A (-1) = Operators.blk
    (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
    (ω.width + 1))

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- The common initial sum of the mate and of the source composite. -/
theorem hsum_comp : E.A 1 + E.A (-1) =
    neutralHead ω A p 0 + neutralHeadTurn ω A p 0 := by
  have hpos : 0 < M := by omega
  have hcp : cellProfile (ω.compose A) = ⟨r + 1, PF⟩ := cellProfile_of_cells PF hPF
  rw [hEA1, hEA2, neutralHead_zero, neutralHeadTurn_zero, hcp]
  exact (Compensation.hsum_of_profiles' PF PH hm hS
    (by have := Nat.mul_pos hpos (by omega : 0 < p); omega) 0 (ω.width + 1)).symm

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`hsrc` for the first border of a composite source.**  As `hsrc_first_strip`, with the neutral
head calculus `caps` of the source as hypotheses. -/
theorem hsrc_first_comp {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (Prof.span PF + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s') (hs' : p + ω.width = s')
    (hBL : B.L = Prof.properPaddedInverse PF)
    {LY : Matrix (Fin (s' + 1)) (Fin (s' + 1)) LambdaField} {CY IY : Finset (Fin (s' + 1))}
    (hY : IsPaddedInverse (mulMat s' jtSeries) LY CY IY) (h0Y : (0 : Fin (s' + 1)) ∉ CY)
    (hlY : Fin.last s' ∉ IY) (c1 : IsCut LY (ω.width + 1)) (c2 : IsCut LY p)
    (hBY : B.Y = antiT LY)
    (hgram : ∀ i, i ≤ ω.width → coeff i (boardW s' LY jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 ≤ M)
    (hchild : ∀ i j, i ≠ 0 →
      Operators.blk (projOp s' LY jtSeries) 0 0 (ω.width + 1) i j = neutralHead ω A p ac i j) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hNblk : neutralHead ω A p 1 =
      Operators.blk (projOp (Prof.span PF) B.L jtSeries) p p (ω.width + 1) := by
    rw [hBL, neutralHead_eq_blk PF hPF p 1, one_mul]
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  refine hsrc_first hW0 E B hpt hps hs' hY h0Y hlY c1 c2 hBY hgram (neutralHead ω A p 0)
    (neutralHeadTurn ω A p 0) ?_ ?_ ?_ (hsum_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm
      E hEA1 hEA2)
  · intro i j hi
    rw [← hNblk, hchild i j hi, caps.capA ac hac1 (by omega) i j hi, caps.capA 1 le_rfl (by omega)
      i j hi]
  · rw [← hNblk]; exact caps.capA 1 le_rfl (by omega)
  · rw [← hNblk, hgm, ← caps.adj 1 (M - 1) le_rfl (by omega) (by omega)]
    exact caps.capB (M - 1) (by omega) (by omega)

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`hsrc` for an interior border of a composite source with equal cells.**  As
`hsrc_interior_strip`, with the caps `caps` of the source as hypotheses. -/
theorem hsrc_interior_comp {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (s' + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s') (hs' : p + ω.width = s')
    {CY IY : Finset (Fin (s' + 1))} (hY : IsPaddedInverse (mulMat s' jtSeries) B.L CY IY)
    (h0Y : (0 : Fin (s' + 1)) ∉ CY) (hlY : Fin.last s' ∉ IY) (c1 : IsCut B.L (ω.width + 1))
    (c2 : IsCut B.L p) (hBY : B.Y = antiT B.L)
    (hgram : ∀ i, i ≤ ω.width → coeff i (boardW s' B.L jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 ≤ M)
    (hchild : ∀ i j, i ≠ 0 →
      Operators.blk (projOp s' B.L jtSeries) 0 0 (ω.width + 1) i j = neutralHead ω A p ac i j)
    (hterm : ∀ x, rhoRow ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp s' B.L jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω A p ac *ᵥ x) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  refine hsrc_of_pair hW0 E (neutralHead ω A p ac) (neutralHead ω A p 0)
    (neutralHeadTurn ω A p 0) _ (caps.capA ac hac1 (by omega)) ?_
    (hsum_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2) ?_
  · rw [hgm, ← caps.adj ac (M - ac) hac1 (by omega) (by omega)]
    exact caps.capB (M - ac) (by omega) (by omega)
  · intro x hx
    have hcap : InitialCap (Operators.blk (projOp s' B.L jtSeries) 0 0 (ω.width + 1))
        (neutralHead ω A p ac) := fun i j hi => (hchild i j hi).symm
    rw [headSum_eq, hBY, child_turn_head hs' hY h0Y hlY c1 c2, gram_congr hgram,
      Matrix.add_mulVec, end_pair_action _ _ hcap x hx, hterm x hx, Matrix.add_mulVec]

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`hsrc` for the last border of a composite source** (turned read).  As `hsrc_last_strip`;
`hc1`, `hc2` are the cuts of the source board at the reflected window `(M - 1) p` (row case proved
by `strip_cuts_PF`; general `A` missing). -/
theorem hsrc_last_comp {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (Prof.span PF + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s')
    (hBL : B.L = antiT (Prof.properPaddedInverse PF))
    (hc1 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p))
    (hc2 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p + (ω.width + 1)))
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (hterm : ∀ x, rhoRow ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp s' B.Y jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω A p (M - 1) *ᵥ x) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  have hNblk : neutralHead ω A p (M - 1) = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ((M - 1) * p)
      ((M - 1) * p) (ω.width + 1) := neutralHead_eq_blk PF hPF p (M - 1)
  have hLp := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hL', h0', hl'⟩ := Ribbon.board_antiT hLp (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hU : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hLp (Prof.properPadded_zero_notMem PF)]; exact one_ne_zero
  have hU' : constantCoeff
      (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    have := hL'
    rw [← toep_eq_mulMat_gen] at this
    rw [Domino.constantCoeff_unitU (by rwa [toep_eq_mulMat_gen] at this) h0']
    exact one_ne_zero
  have hmwa : (M - 1) * p + (ω.width + 1) + p = Prof.span PF + 1 := by
    rw [hspan]
    have : M * p = (M - 1) * p + p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have k1 : IsCut (antiT (Prof.properPaddedInverse PF)) p :=
    isCut_antiT_of _ (by
      rw [show Prof.span PF + 1 - p = (M - 1) * p + (ω.width + 1) by omega]; exact hc2)
  have k2 : IsCut (antiT (Prof.properPaddedInverse PF)) (p + (ω.width + 1)) :=
    isCut_antiT_of _ (by
      rw [show Prof.span PF + 1 - (p + (ω.width + 1)) = (M - 1) * p by omega]; exact hc1)
  have key := blk_projOp_antiT_adj (w := ω.width) (m := Prof.span PF) (a := (M - 1) * p)
    (a' := p) hmwa hc1 hc2 k1 k2 hU hU'
  have key' : Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
      p p (ω.width + 1) = adj (Operators.gram ω.width
        (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        ((M - 1) * p) ((M - 1) * p) (ω.width + 1)) := by
    unfold boardW wOf
    rw [← mul_assoc]
    exact key
  refine hsrc_of_pair hW0 E (neutralHead ω A p (M - 1)) (neutralHead ω A p 0)
    (neutralHeadTurn ω A p 0) _ (caps.capA (M - 1) (by omega) (by omega)) ?_
    (hsum_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2) ?_
  · rw [hgm, ← caps.adj (M - 1) 1 (by omega) le_rfl (by omega)]
    exact caps.capB 1 le_rfl (by omega)
  · intro x hx
    rw [headSum_eq, hBL, key', gram_congr hgramP, hNblk, Matrix.add_mulVec, hterm x hx,
      ← hNblk, Matrix.add_mulVec]
    exact add_comm _ _

end Heads

/-- **The cell-level data of a child board of a source occurrence in `ω ∘ A`.**  `cell` is the
profile `P` of the cell with the heights `H_K(w) = H_K(p - 1) = 1` ("the cuts of `K`",
`lem:admit-test`); the child board is its proper padded inverse.  The two cuts of the child board
and the cut of the proper cell inverse at `g + p` are derived from it (`CompCellData.cuts`,
`isCut_properPadded_generic`, `hcut_of_child_cut`). -/
structure CompCellData {r : ℕ} (PF : Profile (r + 1)) (ω : MarkedInner) (p M : ℕ)
    (Wm : LambdaField⟦X⟧)
    (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField) (ac : ℕ) :
    Prop where
  ac1 : 1 ≤ ac
  acM : ac + 1 < M
  gram : ∀ i, i ≤ ω.width → coeff i (boardW (p + ω.width) LY jtSeries) = coeff i Wm
  cell : ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = p + ω.width),
    heightB P.cells ω.width = 1 ∧ heightB P.cells (p - 1) = 1 ∧
      LY = (hs ▸ Prof.properPaddedInverse P :
        Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
  read : ∃ (C I : Finset (Fin (Prof.span PF + 1))) (g y : Fin (Prof.span PF + 1))
      (Wc : LambdaField⟦X⟧), (g : ℕ) = ac * p ∧ (y : ℕ) = g + (p + ω.width) ∧
    (∃ Rd : CellRead (jtSeries : LambdaField⟦X⟧) (Prof.properPaddedInverse PF) C I g y p ω.width Wc,
      (∀ i, i ≤ ω.width → coeff i Wc = coeff i Wm) ∧
      (∀ x z : Fin (p + ω.width + 1), LY x z =
        compInv (Prof.properPaddedInverse PF) g y
          ⟨g + x, by have := y.2; have := Rd.hy; have := x.2; omega⟩
          ⟨g + z, by have := y.2; have := Rd.hy; have := z.2; omega⟩))

/-- **The cuts of the child board from the heights of the cell.** -/
theorem CompCellData.cuts {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {p M : ℕ}
    {Wm : LambdaField⟦X⟧}
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField} {ac : ℕ}
    (hd : CompCellData PF ω p M Wm LY ac) (hp : 1 ≤ p) :
    IsCut LY (ω.width + 1) ∧ IsCut LY p := by
  obtain ⟨n, P, hs, hh1, hh2, hLY⟩ := hd.cell
  rw [hLY, isCut_cast hs _ _, isCut_cast hs _ _]
  exact ⟨Strip.isCut_properPadded_generic P (by omega) (by omega) (by simpa using hh1),
    Strip.isCut_properPadded_generic P hp (by omega) hh2⟩

/-- **The head blocks of a child board of a composite source from its cell data.** -/
theorem CompCellData.heads {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {A : Diagram}
    {p M : ℕ} (hPF : PF.cells = ω.compose A) (hspan : Prof.span PF = M * p + ω.width)
    {Γ : LambdaField⟦X⟧} (caps : CompositeCaps ω A p M Γ) {Wm : LambdaField⟦X⟧}
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField} {ac : ℕ}
    (hd : CompCellData PF ω p M Wm LY ac) (hp : 1 ≤ p) :
    (∀ i j : Fin (ω.width + 1), i ≠ 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) 0 0 (ω.width + 1) i j =
        neutralHead ω A p ac i j) ∧
    (∀ x : Fin (ω.width + 1) → LambdaField, rhoRow ω.width Wm ⬝ᵥ x = 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω A p ac *ᵥ x) := by
  obtain ⟨C, I, g, y, Wc, hg, hy, Rd, hW, hLY⟩ := hd.read
  have hcut := hcut_of_child_cut (p := p) hy hLY (hd.cuts hp).2
  have hmp : (ac + 1) * p ≤ M * p := Nat.mul_le_mul_right p hd.acM.le
  have hsucc : (ac + 1) * p = ac * p + p := Nat.succ_mul ac p
  have hyn := y.2
  have hy' := Rd.hy
  have hs1 : (g : ℕ) + ω.width < Prof.span PF + 1 := by omega
  have hs2 : (g : ℕ) + p + ω.width < Prof.span PF + 1 := by omega
  obtain ⟨ha, hb⟩ := child_heads_of_cellRead Rd hcut hs1 hs2 hLY
  have hN : ∀ a, neutralHead ω A p a = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (a * p) (a * p)
      (ω.width + 1) := fun a => neutralHead_eq_blk PF hPF p a
  refine ⟨fun i j hi => ?_, fun x hx => ?_⟩
  · rw [ha i j hi, hN ac, ← hg]
  · rw [hb x (by rw [rhoRow_congr hW]; exact hx), hg, ← hsucc, ← hN (ac + 1)]
    have hacM := hd.acM
    have := caps.translate (ac + 1) ac (by omega) hd.acM hd.ac1 (by omega)
    rw [Matrix.ext this]

/-- The zero column and the last row are not selected in the child board of an occurrence. -/
theorem ischild_zero_last_comp {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ} (hk : k < D.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) : (0 : Fin (s + 1)) ∉ CY ∧ Fin.last s ∉ IY := by
  refine ⟨fun h0 => ?_, fun hl => ?_⟩
  · have := (h.2.1 0 (by omega)).1 h0
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) (by omega) this.1.1
  · have := (h.2.2 s (by omega)).1 hl
    simp only [window, above, Finset.mem_filter] at this
    have hea := D.e_eq k hk
    rw [← hea] at this
    exact D.data.e_not_mem k (by omega) this.1.1

section Adaptors

variable {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1)) {ω : MarkedInner}
  {A : Diagram} {p M : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p) (hPF : PF.cells = ω.compose A)
  (hspan : Prof.span PF = M * p + ω.width) (hS : PF.schur = PH.schur)
  (hm : Prof.span PH = Prof.span PF) {CH IH : Finset (Fin (Prof.span PF + 1))}
  (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
    IH)
  (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
  {Γ : LambdaField⟦X⟧} (caps : CompositeCaps ω A p M Γ)
  (hgm : Operators.gram ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) =
    Operators.gram ω.width Γ)
  {f : Lambda} (St : Windows.Setting p ω.width (p + ω.width) f PF PH)
  (E : EndHeads LambdaField ω.width
    (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
  (hEA1 : E.A 1 = Operators.blk
    (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
  (hEA2 : E.A (-1) = Operators.blk
    (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
    (ω.width + 1))

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`Hfirst` for a composite source.** -/
theorem hfirst_comp
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, CompCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PF + 1) (St.O₁.a 1 - 1) (p + ω.width))
    (hpt : p + ω.width ≤ St.O₁.a 1 - 1) (hps : p + ω.width ≤ p + ω.width)
    (hBL : B₁.L = Prof.properPaddedInverse PF)
    (hch : ∃ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))),
      IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨LY, CY, IY, hc, hBY⟩ := hch
  obtain ⟨ac, hd⟩ := Hcells 0 St.O₁.r_pos LY CY IY hc
  obtain ⟨ha, -⟩ := hd.heads hPF hspan caps hp
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last_comp St.O₁.mate St.O₁.r_pos hc
  exact hsrc_first_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 B₁ hpt hps rfl
    hBL hc.1 h0Y hlY (hd.cuts hp).1 (hd.cuts hp).2 hBY hd.gram hd.ac1 hd.acM.le ha

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`Hinterior` for a composite source** (equal cells: `Hequal`; row case proved by
`Strip.equalSourceCells_of_onGrid`; general `A` missing). -/
theorem hinterior_comp
    (Hequal : ∀ k, k + 1 < St.O₁.r →
      ∀ (LYl LYr : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYl IYl CYr IYr : Finset (Fin (p + ω.width + 1))),
      IsChildBoard St.O₁.mate k LYl CYl IYl → IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr →
      LYl = LYr)
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, CompCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (p + ω.width + 1) (p + ω.width) (p + ω.width))
    (hpt : p + ω.width ≤ p + ω.width) (hps : p + ω.width ≤ p + ω.width)
    (hch : ∃ (k : ℕ) (LYl LYr : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYl IYl CYr IYr : Finset (Fin (p + ω.width + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hk, hchl, hchr, hBL, hBY⟩ := hch
  have hLR : LYl = LYr := Hequal k hk LYl LYr CYl IYl CYr IYr hchl hchr
  obtain ⟨ac, hd⟩ := Hcells k (by omega) LYl CYl IYl hchl
  obtain ⟨ha, hb⟩ := hd.heads hPF hspan caps hp
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last_comp St.O₁.mate (by change k < St.O₁.r; omega) hchl
  have hBYL : B₁.Y = antiT B₁.L := by rw [hBY, hBL, hLR]
  have hY : IsPaddedInverse (mulMat (p + ω.width) jtSeries) B₁.L CYl IYl := by
    rw [hBL]; exact hchl.1
  exact hsrc_interior_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 B₁ hpt hps
    rfl hY h0Y hlY (by rw [hBL]; exact (hd.cuts hp).1) (by rw [hBL]; exact (hd.cuts hp).2) hBYL
    (by rw [hBL]; exact hd.gram) hd.ac1 hd.acM.le (fun i j hi => by rw [hBL]; exact ha i j hi)
    (fun x hx => by rw [hBL]; exact hb x hx)

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **`Hlast` for a composite source.** -/
theorem hlast_comp
    (hc1 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p))
    (hc2 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p + (ω.width + 1)))
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, CompCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac)
    (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PF + 1)
      (St.O₂.mate.e 0 - (p + ω.width) - 1) (p + ω.width))
    (hpt : p + ω.width ≤ St.O₂.mate.e 0 - (p + ω.width) - 1) (hps : p + ω.width ≤ p + ω.width)
    (hBL : B₁.L = antiT (Prof.properPaddedInverse PF))
    (hch : ∃ (k : ℕ) (LYk : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYk IYk : Finset (Fin (p + ω.width + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B₁.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  obtain ⟨k, LYk, CYk, IYk, hr1, hchk, hBY⟩ := hch
  obtain ⟨ac, hd⟩ := Hcells k (by omega) LYk CYk IYk hchk
  obtain ⟨-, hb⟩ := hd.heads hPF hspan caps hp
  refine hsrc_last_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 B₁ hpt hps hBL
    hc1 hc2 hgramP (fun x hx => ?_)
  have hacM := hd.acM
  rw [hBY, hb x hx, Matrix.ext (caps.translate ac (M - 1) hd.ac1 (by omega) (by omega) (by omega))]

include hM hp hPF hspan hS hm hH h0 hlast caps hgm E hEA1 hEA2 in
/-- **The border data of `eq:free-first` for a composite source `ω ∘ A`, end to end.**  The source
`St.O₁` (occurrences of the prime in `ω.compose A`) and the mate `St.O₂` are in the vocabulary of
`Windows.Setting`.  Named inputs: `caps` (`CompositeCaps`: neutral-head calculus of the source; row
case proved in `Strip`, general `A` missing), `hgm` (`gram` of the mate board is that of `Γ`;
row case `gram_mate_eq_of_lowEnds`), `Hcells` (cell data of every child board of a source
occurrence), `Hequal` (equal cells), the cuts `hc1 hc2` of the source board at the reflected
window, `hgramP`, `Hmate` (`hmate_first`), letter-freeness, `hWag` and the mate cell `P`.
Non-vacuity needs a `ProfileOcc` and a `CellRead` for some `ω ∘ A`; no such instance has been
constructed. -/
theorem freeFirstBorderDataAt_of_comp_source {n' : ℕ} {S : ℕ+}
    (hsa : p + ω.width < St.O₂.a 1)
    (P : Profile n') (hw0 : 0 < Prof.span P) {cP rP : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * MvPolynomial.X (⟨Prof.span P, hw0⟩ : ℕ+) + rP) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hrP : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ rP.vars)
    (hSv : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspanP : Prof.span P = p + ω.width)
    (hB : ∀ i k, LetterFree S (Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1) i k))
    (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) j /
      rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (Fin.last ω.width)))
    (hWag : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span PH + 1) (St.O₂.a 1 - 1)
        (p + ω.width)) (hpt : p + ω.width ≤ St.O₂.a 1 - 1) (hps : p + ω.width ≤ p + ω.width),
      B₂.L = Prof.properPaddedInverse PH →
      (∃ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
        (CY IY : Finset (Fin (p + ω.width + 1))),
        IsChildBoard St.O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow ω.width
          (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
        B₂.headSum p ω.width hpt hps *ᵥ x =
          (fun _ : ℤˣ => Operators.blk
            (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p
            (ω.width + 1)) 1 *ᵥ x + E.T (-1) *ᵥ x)
    (Hequal : ∀ k, k + 1 < St.O₁.r →
      ∀ (LYl LYr : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CYl IYl CYr IYr : Finset (Fin (p + ω.width + 1))),
      IsChildBoard St.O₁.mate k LYl CYl IYl → IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr →
      LYl = LYr)
    (hc1 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p))
    (hc2 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p + (ω.width + 1)))
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (Hcells : ∀ k, k < St.O₁.r →
      ∀ (LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField)
      (CY IY : Finset (Fin (p + ω.width + 1))), IsChildBoard St.O₁.mate k LY CY IY →
      ∃ ac, CompCellData PF ω p M
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) LY ac) :
    FreeFirstBorderDataAt f S (St.O₂.mate.e 0) p E
      (fun _ => Operators.blk
        (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1)) 1 :=
  freeFirstBorderDataAt_of_setting St hsa rfl (constantCoeff_boardW_ne_zero hH h0 hlast) E
    (fun _ => Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1)) 1
    P hw0 hfP hfe hc hcL hrP hSv ε hPf hspanP hB hT hρ hWag Hmate
    (fun B₁ hpt hps hBL hch => hfirst_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm St E hEA1
      hEA2 Hcells B₁ hpt hps hBL hch)
    (fun B₁ hpt hps hch => hinterior_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm St E hEA1
      hEA2 Hequal Hcells B₁ hpt hps hch)
    (fun B₁ hpt hps hBL hch => hlast_comp PH hM hp hPF hspan hS hm hH h0 hlast caps hgm St E hEA1
      hEA2 hc1 hc2 hgramP Hcells B₁ hpt hps hBL hch)

end Adaptors

/-- **The cuts of the source board at the reflected window of the last cell, for `ω ∘ A`**: the
hypotheses `hc1`, `hc2` of `hsrc_last_comp` / `hlast_comp`, from the base height
`heightB A (M - 2) = 1` (`Strip.isCut_compose_private`) and the height of the last position
(`isCut_compose_head`, `Words.heightB_pred`). -/
theorem comp_cuts_last {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {s t p M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hspA : span A = M) (hM : 2 ≤ M) (hh : heightB A (M - 2) = 1)
    (hPF : PF.cells = ω.compose A) :
    IsCut (Prof.properPaddedInverse PF) ((M - 1) * p) ∧
      IsCut (Prof.properPaddedInverse PF) ((M - 1) * p + (ω.width + 1)) := by
  have h1 := Strip.isCut_compose_private hω hp hf hA (j := M - 2) (by omega) hh
  have h2 := Strip.isCut_compose_head hω hp hf hA (j := M - 1) (by omega) (by
    have := Words.heightB_pred hA
    rwa [hspA] at this)
  unfold bdL at *
  rw [cellProfile_of_cells PF hPF] at h1 h2
  rw [show M - 2 + 1 = M - 1 by omega] at h1
  refine ⟨h1, ?_⟩
  rwa [Nat.add_assoc] at h2

end SkewRestorationClock.Cell
