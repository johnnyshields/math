/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGenOne.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompUnitBlocks
import SkewRestorationClock.Cell.CaseInputs
import SkewRestorationClock.Cell.AdmissionCases

/-!
# The one-start case from the cell block, the free head and the opposite differences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), the paragraph after `lem:cell-blocks`: "If precisely one first head starts a
cell, its positive rows are initial by `eq:cell-blocks`.  The paired sum has the initial positive
rows by the source, so the free member has them too."

`OneStartCase E` asks for a family `B` of first heads with `CellBlocksEq` (for some `ℓ`, `b`), the
free head `B (-σ)` acting as `T_{-σ}` on `R_0`, and the paired sum with the initial positive rows.
Since `ℓ` and `b` are free and the Gram matrix is invertible, `CellBlocksEq` for `B` is the
statement that `B τ - A_τ` has zero rows `i ≥ 1` in both reads (`cellBlocksEq_of_rows_zero`).

* `oneStartCase_of_rows_zero`: the cell block in the read `σ` (`B σ - A_σ` has zero rows `i ≥ 1`),
  the free head `B (-σ)` (`eq:free-first`), and the opposite nonfirst differences of the two reads
  give `OneStartCase E`; the zero rows of `B (-σ) - A_{-σ}` are the opposite of those of
  `B σ - A_σ`.
* `blk_bigP_rows_zero`: for a cell read `R` and the heads of the cell board, `B σ - A_σ` has zero
  rows `i ≥ 1` at the start of the cell.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **`CellBlocksEq` from the zero rows.**  A family `B` with `(B τ - A_τ) i j = 0` for `i ≠ 0` in
both reads satisfies `CellBlocksEq` for a suitable `B2`, `ℓ`, `b`. -/
theorem cellBlocksEq_of_rows_zero {w : ℕ} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hW0 : constantCoeff W ≠ 0)
    (B : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ τ, ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, (B τ - E.A τ) i j = 0) :
    ∃ (B2 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (ℓ : Fin (w + 1) → LambdaField)
      (b : ℤˣ → Fin (w + 1) → LambdaField), CellBlocksEq E B B2 ℓ b := by
  have hG := isUnit_det_gram (w := w) hW0
  set G := Operators.gram w W with hGdef
  let r : ℤˣ → Fin (w + 1) → LambdaField := fun τ j => (B τ - E.A τ) 0 j
  refine ⟨fun σ => E.T σ + Matrix.vecMulVec (G⁻¹ *ᵥ r (-σ)) (rhoRow w W), 0,
    fun σ => G⁻¹ *ᵥ r (-σ), fun σ => ⟨?_, rfl⟩⟩
  have hr : readRow G 0 (fun σ => G⁻¹ *ᵥ r (-σ)) σ = r σ := by
    simp only [readRow, rowOf, neg_neg, zero_add]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  rw [hr]
  ext i j
  simp only [Matrix.vecMulVec_apply, e0, Matrix.add_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [Pi.single_eq_same, one_mul, r, Matrix.sub_apply]
    ring
  · have := hB σ i hi j
    simp only [Pi.single_apply, hi, if_false, zero_mul]
    rw [Matrix.sub_apply] at this
    linear_combination this

/-- **The one-start case from the zero rows of the cell read and the opposite differences.**
`B σ` is the first head of the read `σ` (a cell starts there), `B (-σ)` that of the free read. -/
theorem oneStartCase_of_rows_zero {w : ℕ} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hW0 : constantCoeff W ≠ 0)
    (B : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (σ : ℤˣ)
    (hcell : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, (B σ - E.A σ) i j = 0)
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B (-σ) *ᵥ x = E.T (-σ) *ᵥ x)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (B σ - E.A σ) i j + (B (-σ) - E.A (-σ)) i j = 0) :
    OneStartCase E := by
  have hneg : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, (B (-σ) - E.A (-σ)) i j = 0 := by
    intro i hi j
    have := hopp i hi j
    rw [hcell i hi j, zero_add] at this
    exact this
  obtain ⟨B2, ℓ, b, h⟩ := cellBlocksEq_of_rows_zero E hW0 B (fun τ i hi j => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rcases Int.units_eq_one_or τ with rfl | rfl
      · exact hcell i hi j
      · exact hneg i hi j
    · rcases Int.units_eq_one_or τ with rfl | rfl
      · simpa using hneg i hi j
      · exact hcell i hi j)
  exact ⟨B, B2, ℓ, b, σ, h, hfree, fun x => hsum_of_hopp E B σ hopp x⟩

/-- **The first head of a cell differs from the initial head by a first row.** -/
theorem blk_bigP_rows_zero {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧} (R : CellRead jtSeries L C I g y p w W)
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hs : (g : ℕ) + w < m + 1)
    (hA : A = blk (properP jtSeries L g y) (g : ℕ) hs) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, (blk (bigP jtSeries L) (g : ℕ) hs - A) i j = 0 := by
  intro i hi j
  rw [R.first_head_block hs, hA]
  simp [Matrix.vecMulVec_apply, e0, hi]

/-- **The one-start case, the plus read starting a cell at the first internal head.**  `R` is a
read of the cell `[g, y]` with `g = p`; `LY`, `E` as in `cellBlocksEq_of_board`; `B` is the first
head of the turned read (free).  `hfree` is `eq:free-first` for that head and `hopp` the opposite
nonfirst differences of the two first heads. -/
theorem oneStartCase_plus_of_board {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}
    (R : CellRead jtSeries L C I g y p w W) (hgp : (g : ℕ) = p) (E : EndHeads LambdaField w W)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField} {CY IY : Finset (Fin (p + w + 1))}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩)
    (hY : IsPaddedInverse (mulMat (p + w) jtSeries) LY CY IY) (h0 : (0 : Fin (p + w + 1)) ∉ CY)
    (hl : Fin.last (p + w) ∉ IY) (c2 : IsCut LY p)
    (hgram : ∀ i, i ≤ w → coeff i (boardW (p + w) LY jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp (p + w) LY jtSeries) 0 0 (w + 1))
    (hs1 : (g : ℕ) + w < m + 1) (hsp : p + w < m + 1)
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      blk (bigP jtSeries (antiT L)) p hsp *ᵥ x = E.T (-1) *ᵥ x)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) (g : ℕ) hs1 - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) p hsp - E.A (-1)) i j = 0) :
    OneStartCase E := by
  have hyn := y.2
  have hW0 : constantCoeff W ≠ 0 := by
    have := hgram 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    exact constantCoeff_boardW_ne_zero hY h0 hl
  have hcut := compInv_cut_of_isCut R.hy hLY c2
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine oneStartCase_of_rows_zero E hW0
    (fun τ => if τ = 1 then blk (bigP jtSeries L) (g : ℕ) hs1
      else blk (bigP jtSeries (antiT L)) p hsp)
    1 ?_ ?_ ?_
  · intro i hi j
    simp only [if_true]
    exact blk_bigP_rows_zero R hs1 (by rw [hEA, blk_properP_initial R hcut hs1 hLY]) i hi j
  · intro x hx
    simp only [hne, if_false]
    exact hfree x hx
  · intro i hi j
    simp only [if_true, hne, if_false]
    exact hopp i hi j

/-- **The one-start case, the turned read starting a cell at the first internal head.**  `R` is a
read of the cell `[g, y]` whose reflection starts at the first internal head of the turned read
(`y.rev = p`); `B` is the first head of the plus read (free). -/
theorem oneStartCase_minus_of_board {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}
    (R : CellRead jtSeries L C I g y p w W) (hyp : (y.rev : ℕ) = p) (E : EndHeads LambdaField w W)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField} {CY IY : Finset (Fin (p + w + 1))}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩)
    (hY : IsPaddedInverse (mulMat (p + w) jtSeries) LY CY IY) (h0 : (0 : Fin (p + w + 1)) ∉ CY)
    (hl : Fin.last (p + w) ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (hgram : ∀ i, i ≤ w → coeff i (boardW (p + w) LY jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp (p + w) LY jtSeries) 0 0 (w + 1))
    (hET : E.T 1 = Operators.blk (projOp (p + w) LY jtSeries) p p (w + 1))
    (hs1' : (y.rev : ℕ) + w < m + 1) (hsp : p + w < m + 1)
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 → blk (bigP jtSeries L) p hsp *ᵥ x = E.T 1 *ᵥ x)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries (antiT L)) (y.rev : ℕ) hs1' - E.A (-1)) i j +
        (blk (bigP jtSeries L) p hsp - E.A 1) i j = 0) :
    OneStartCase E := by
  have hyn := y.2
  have hW0 : constantCoeff W ≠ 0 := by
    have := hgram 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    exact constantCoeff_boardW_ne_zero hY h0 hl
  obtain ⟨hEA', -⟩ := endHeads_turn_heads rfl E hW0 hY h0 hl c1 c2 hgram hEA hET
  obtain ⟨hLY', hcutT⟩ := turn_board_of_board R.hy hLY c1
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine oneStartCase_of_rows_zero E hW0
    (fun τ => if τ = 1 then blk (bigP jtSeries L) p hsp
      else blk (bigP jtSeries (antiT L)) (y.rev : ℕ) hs1')
    (-1) ?_ ?_ ?_
  · intro i hi j
    simp only [hne, if_false]
    exact blk_bigP_rows_zero R.turn hs1' (by rw [hEA', blk_properP_initial R.turn hcutT hs1' hLY'])
      i hi j
  · intro x hx
    simp only [neg_neg, if_true]
    exact hfree x hx
  · intro i hi j
    simp only [neg_neg, if_true, hne, if_false]
    exact hopp i hi j

end SkewRestorationClock.Cell
