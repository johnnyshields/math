/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCompositeCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.BorderSource
import SkewRestorationClock.Cell.FreeFirstData
import SkewRestorationClock.Cell.CopyPair
import SkewRestorationClock.Cell.CopyGaugeCut
import SkewRestorationClock.Cell.CopyPrime
import SkewRestorationClock.Cell.CopyWindow

/-!
# The interior border of a composite source from the heads of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

For an interior border of the source (a child on each side) with equal cells, the head sum is the
sum of the two terminal heads of the cell: `T_+ + T_-` of the child board `LY`
(`child_turn_head`: the turned head at `p` is the adjoint of the initial head, and for a cell
`T_- = A_+^*`).  The end heads `E.T (±1)` of the mate are the terminal heads of the mate's own cell
(`hT_window` in the two reads).  When the two cells are the same diagram `K` (`lem:windows`) the
child boards agree and `headSum = E.T 1 + E.T (-1)` as matrices: no neutral head of the parent
and no cap is involved.

* `compInv_antiT`: the proper inverse of the reflected cell is the reflection of the proper inverse;
* `endT_turn_of_cellRead`: `E.T (-1)` is the terminal head of the turn of the child board, from a
  read of the mate's cell with the cut at `g + p`;
* `hsrc_interior_cell`: `headSum = E.T 1 + E.T (-1)` for an interior border of equal cells whose
  child board is the child board of the mate's cell.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid Matrix PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- **The proper inverse of the reflected cell is the reflection of the proper inverse.** -/
theorem compInv_antiT (L : Matrix (Fin n) (Fin n) K) (g y c i : Fin n) :
    compInv (antiT L) y.rev g.rev c i = compInv L g y i.rev c.rev := by
  have hmem : ∀ a b x : Fin n, x ∈ Finset.Icc a.rev b.rev ↔ x.rev ∈ Finset.Icc b a := by
    intro a b x
    simp only [Finset.mem_Icc, Fin.le_def, Fin.val_rev]
    have := a.2; have := b.2; have := x.2
    omega
  unfold compInv
  simp only [Matrix.of_apply]
  by_cases h : c ∈ Finset.Icc y.rev g.rev ∧ i ∈ Finset.Icc y.rev g.rev
  · have h' : i.rev ∈ Finset.Icc g y ∧ c.rev ∈ Finset.Icc g y :=
      ⟨(hmem y g i).1 h.2, (hmem y g c).1 h.1⟩
    simp only [h, h', and_self, ite_true]
    simp only [antiT_apply, Fin.rev_rev]
    ring
  · have h' : ¬ (i.rev ∈ Finset.Icc g y ∧ c.rev ∈ Finset.Icc g y) := fun hh =>
      h ⟨(hmem y g c).2 hh.2, (hmem y g i).2 hh.1⟩
    simp only [h, h', ite_false]

/-- **`E.T (-1)` is the terminal head of the turn of the child board.**  `R` is a read of the cell
`[g, y]` of the mate board with the cut of the proper cell inverse at `y.rev + p` in the turned read
(`hcutT`), `hT'` identifies the terminal head of `E` in the turned read with the proper block of the
cell (the hypothesis of `cell_blocks_pair`), and `LY` is the child board of the cell. -/
theorem endT_turn_of_cellRead {m : ℕ} [NeZero (m + 1)] {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧} (R : CellRead H L C I g y p w W)
    (E : EndHeads K w W) (hs2' : (y.rev : ℕ) + p + w < m + 1)
    (hT' : E.T (-1) = blk (properP H (antiT L) y.rev g.rev) ((y.rev : ℕ) + p) hs2')
    (hcutT : ∀ x z : Fin (m + 1), (x : ℕ) < y.rev + p → y.rev + p ≤ (z : ℕ) →
      compInv (antiT L) y.rev g.rev x z = 0)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) K}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩) :
    E.T (-1) = Operators.blk (projOp (p + w) (antiT LY) H) p p (w + 1) := by
  have hy := R.hy
  have hyn := y.2
  have hgn := g.2
  have hLY' : ∀ x z : Fin (p + w + 1), antiT LY x z =
      compInv (antiT L) y.rev g.rev ⟨y.rev + x, by have := x.2; simp only [Fin.val_rev]; omega⟩
        ⟨y.rev + z, by have := z.2; simp only [Fin.val_rev]; omega⟩ := by
    intro x z
    rw [antiT_apply, hLY, compInv_antiT]
    congr 1 <;> exact Fin.ext (by have := x.2; have := z.2; simp only [Fin.val_rev]; omega)
  rw [hT', (R.turn).terminal_block_eq_of_cut hcutT hs2']
  exact pCell_block_eq_projOp_block (R.turn).comp (R.turn).hy hLY' hs2'

section Interior

open MvPolynomial

/-- **A source border at an interior index matched with the first border of the mate.**  As
`source_border_cases`, when `hmid` excludes the first and last borders of the source. -/
theorem source_border_interior {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1)
    (hmid : ∀ i, i ≤ O₁.mate.r →
      O₁.mate.e i - O₁.mate.a i = O₂.mate.e 0 - O₂.mate.a 0 → 0 < i ∧ i < O₁.mate.r) :
    ∃ B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) s,
      B₂.L = Prof.properPaddedInverse P₂ ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) ∧
      (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₂.Z)) ∧
      (∃ B₁ : BorderHeads jtSeries (O₂.mate.e 0) (s + 1) s s,
          (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
              (CYl IYl CYr IYr : Finset (Fin (s + 1))),
            k + 1 < O₁.r ∧ IsChildBoard O₁.mate k LYl CYl IYl ∧
              IsChildBoard O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) ∧
          (∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries B₁.Z)) ∧
          SmallTo f s (gOf (O₂.mate.e 0) jtSeries B₁.Z - gOf (O₂.mate.e 0) jtSeries B₂.Z)) := by
  classical
  have hr₂ : 1 ≤ O₂.r := O₂.r_pos
  obtain ⟨-, hrel⟩ := profiles_match hf hfs hs hd O₁ O₂ hM hMne hP
  obtain ⟨i, hi₁, mb, hm1, hm2, L₁, L₂, C₁, I₁, C₂, I₂, hZ₁, hZ₂, hC₁, hI₁, hC₂, hI₂, hG⟩ :=
    Grid.mates_G_small_sel hf hfs O₁.mate O₂.mate hrel (j := 0) (by omega)
  have ha1 : O₁.mate.a 0 = 0 := O₁.flags.a_zero
  have ha2 : O₂.mate.a 0 = 0 := O₂.flags.a_zero
  have hmb : mb = O₂.mate.e 0 := by omega
  subst hmb
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 hr₂; rwa [zero_add] at this
  have hε₁ : ∀ j, j < O₁.mate.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e j =
      ((ε : ℤ) : Lambda) * f := fun j hj => ⟨_, (O₁.mate_occ_eq hj).choose_spec⟩
  -- regularity and smallness of `G` of the matched boards
  have hreg₁ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries L₁) := fun d hd' =>
    regSer_gOf_of_minor hf hZ₁
      (border_minor_ne O₁.mate hi₁ hm1 (padded_card_eq hZ₁) hC₁ hI₁) hd'
  have hreg₂ : ∀ d, d ≤ O₂.mate.e 0 → RegSer f d (gOf (O₂.mate.e 0) jtSeries L₂) := fun d hd' =>
    regSer_gOf_of_minor hf hZ₂
      (border_minor_ne O₂.mate (i := 0) (by omega) hm2 (padded_card_eq hZ₂) hC₂ hI₂) hd'
  have hsmall : SmallTo f s (gOf (O₂.mate.e 0) jtSeries L₁ - gOf (O₂.mate.e 0) jtSeries L₂) := by
    intro k hk
    rw [map_sub]
    exact hG k (by omega) (by omega)
  -- the mate side
  obtain ⟨B₂, hB₂L, hB₂C, hB₂I, hch₂⟩ := borderHeads_first_profile_at O₂ hs hd rfl
  have hBZ₂ : IsPaddedInverse (mulMat (O₂.mate.e 0) jtSeries) B₂.Z B₂.CZ B₂.IZ := by
    have := B₂.hZ; rwa [toep_eq_mulMat_gen] at this
  have hZ₂' : B₂.Z = L₂ := padded_eq_of_sel hBZ₂ hZ₂
    (fun x => ((hC₂ x.1 x.2).trans (by rw [ha2, zero_add]; exact (hB₂C x.1 x.2).symm)).symm)
    (fun x => ((hI₂ x.1 x.2).trans (by rw [ha2, zero_add]; exact (hB₂I x.1 x.2).symm)).symm)
  refine ⟨B₂, hB₂L, hch₂, fun d hd' => by rw [hZ₂']; exact hreg₂ d hd', ?_⟩
  have hsmall' : ∀ Z : Matrix (Fin (O₂.mate.e 0 + 1)) (Fin (O₂.mate.e 0 + 1)) LambdaField,
      (Z = L₁ ∨ Z = antiT L₁) →
      SmallTo f s (gOf (O₂.mate.e 0) jtSeries Z - gOf (O₂.mate.e 0) jtSeries B₂.Z) := by
    intro Z hZ
    rw [hZ₂']
    rcases hZ with rfl | rfl
    · exact hsmall
    · rw [gOf_antiT_eq]; exact hsmall
  have hreg' : ∀ Z : Matrix (Fin (O₂.mate.e 0 + 1)) (Fin (O₂.mate.e 0 + 1)) LambdaField,
      (Z = L₁ ∨ Z = antiT L₁) → ∀ d, d ≤ O₂.mate.e 0 →
        RegSer f d (gOf (O₂.mate.e 0) jtSeries Z) := by
    intro Z hZ d hd'
    rcases hZ with rfl | rfl
    · exact hreg₁ d hd'
    · rw [gOf_antiT_eq]; exact hreg₁ d hd'
  obtain ⟨hipos, hlt⟩ := hmid i hi₁ (by omega)
  -- an interior border
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨B₁, LYl, LYr, CYl, IYl, CYr, IYr, hBZ, hBL, hchl, hBY, hchr⟩ :=
    borderHeads_mid O₁.mate hs hd hε₁ (k := k) hlt hm1 hZ₁ hC₁ hI₁
  exact ⟨B₁, ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩,
    hreg' _ (Or.inl hBZ), hsmall' _ (Or.inl hBZ)⟩

/-- **The head sum of an interior source border is the common terminal sum, from the cell alone.**
The border `B` has equal child boards at both ends (`B.L = LYm`, `B.Y = antiT LYm`), and `E.T 1`,
`E.T (-1)` are the terminal heads of `LYm` and of its turn.  No neutral head, cap or parent board
enters. -/
theorem hsrc_interior_cell {w m s p t₁ : ℕ} {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) (B : BorderHeads jtSeries m (s + 1) t₁ s)
    (hpt : p + w ≤ t₁) (hps : p + w ≤ s)
    {LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    (hBL : B.L = LYm) (hBY : B.Y = antiT LYm)
    (hT1 : E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp s (antiT LYm) jtSeries) p p (w + 1)) :
    B.headSum p w hpt hps = E.T 1 + E.T (-1) := by
  rw [headSum_eq, hBL, hBY, hT1, hT2]

/-- **Interior source borders: the border data of the positive read from the cell.**  The source
`O₁` of the mate `O₂` (both of span `s = p + w`) has a border matched with the first border of the
mate; `hmid` asserts that every occurrence of the matching gap in the source is interior.  The
cell hypothesis `hcell` names one board `LYm` (the child board of the cell, equal across the
occurrences of the source by `lem:windows`) with `E.T 1` and `E.T (-1)` the head blocks at `p` of
its projection and of the projection of its turn.  `Hmate` is the head sum of the mate border. -/
theorem freeFirstBorderDataAt_of_cells {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (hmid : ∀ i, i ≤ O₁.mate.r →
      O₁.mate.e i - O₁.mate.a i = O₂.mate.e 0 - O₂.mate.a 0 → 0 < i ∧ i < O₁.mate.r)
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
      ∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CY IY : Finset (Fin (s + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LYm) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 σ := by
  obtain ⟨B₂, hB₂L, hch₂, hreg₂, B₁, ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩,
    hreg₁, hsm⟩ := source_border_interior hf hfs hs hd O₁ O₂ hM hMne hP hsa hmid
  obtain ⟨LYm, hT1, hT2, hLY⟩ := hcell
  have hl : LYl = LYm := hLY k LYl CYl IYl (by omega) hchl
  have hr' : LYr = LYm := hLY (k + 1) LYr CYr IYr hlt hchr
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 O₂.r_pos; rwa [zero_add] at this
  have hpt₂ : p + w ≤ O₂.a 1 - 1 := by omega
  have hps : p + w ≤ s := by omega
  have hm1 : Prof.span P + 1 ≤ O₂.mate.e 0 := by omega
  have hd₂ : s ≤ O₂.mate.e 0 := by omega
  have hsrc : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      B₁.headSum p w hps hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := fun x _ => by
    rw [hsrc_interior_cell E B₁ hps hps (hBL.trans hl) (by rw [hBY, hr']) hT1 hT2]
  exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hps hps hpt₂ hps
    (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
    ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx, hsrc, hB, hT, hρ, hWag⟩

end Interior

end SkewRestorationClock.Cell
