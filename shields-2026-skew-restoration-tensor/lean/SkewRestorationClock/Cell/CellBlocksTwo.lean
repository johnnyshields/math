/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellBlocksTwo.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyPair
import SkewRestorationClock.Cell.CellDot
import SkewRestorationClock.Cell.TwoStartsSource

/-!
# `eq:cell-blocks` and `eq:cell-dot` when the two reads start different cells

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `lem:two-starts`): "Write `P_σ = A_σ + e r_σ`, `Q_σ = T_σ + b_σ ρ`"
with a vector `b_σ` per read `σ`.

`cell_blocks_pair` treats one cell `[g, y]` and its reflection in the turned read, so both reads
start the same cell at the first internal head only if `y.rev = p`.  In general (`lem:two-starts`,
both first heads start cells) the plain read starts a cell `[g₁, y₁]` and the turned read the
reflection of another component `[g₂, y₂]`.

`cell_blocks_two`: for `R₁` at `[g₁, y₁]` and `R₂` at `[g₂, y₂]`, the heads of the plain read at
`g₁`, `g₁ + p` and of the turned read at `y₂.rev`, `y₂.rev + p` satisfy `CellBlocksEq` with
`b_+ = b(R₁, plain)`, `b_- = b(R₂, turned)` and `ℓ = ℓ(R₁)`, given the cross identities
`b(R₁, turned) = b(R₂, turned)`, `b(R₂, plain) = b(R₁, plain)` and `L[g₂, y₂] = L[g₁, y₁]` (the
two cells have the same function, hence the same monic `χ`).  `dot_b_two`: `eq:cell-dot` for both
reads, for the cells that start at the first internal head in their read (`g₁ = p`,
`y₂.rev = p`).  `startVariation_two`: `StartVariation` from these, with the fixedness inputs named.
`cell_blocks_pair` and `dot_b_pair` are the case of one cell read in both directions.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
  {g₁ y₁ g₂ y₂ : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧}

/-- **`eq:cell-blocks` for two cells**: the plain read starts the cell `R₁` and the turned read
the cell `R₂` (reflected). -/
theorem cell_blocks_two (R₁ : CellRead H L C I g₁ y₁ p w W) (R₂ : CellRead H L C I g₂ y₂ p w W)
    (E : EndHeads K w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP H L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP H L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hbm : bVec H (antiT L) y₁.rev g₁.rev p w = bVec H (antiT L) y₂.rev g₂.rev p w)
    (hbp : bVec H L g₂ y₂ p w = bVec H L g₁ y₁ p w)
    (hχ : L g₂ y₂ = L g₁ y₁) :
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      CellBlocksEq E Ba Ba1 (lVec L g₁ y₁ W p w)
          (fun σ => if σ = 1 then bVec H L g₁ y₁ p w
            else bVec H (antiT L) y₂.rev g₂.rev p w) ∧
        Ba 1 = blk (bigP H L) g₁ hs1 ∧ Ba (-1) = blk (bigP H (antiT L)) y₂.rev hs1' ∧
        Ba1 1 = blk (bigP H L) (g₁ + p) hs2 ∧
        Ba1 (-1) = blk (bigP H (antiT L)) (y₂.rev + p) hs2' := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hℓ : lVec L g₂ y₂ W p w = lVec L g₁ y₁ W p w := by
    funext j; simp [lVec, hχ]
  refine ⟨fun σ => if σ = 1 then blk (bigP H L) g₁ hs1 else blk (bigP H (antiT L)) y₂.rev hs1',
    fun σ => if σ = 1 then blk (bigP H L) (g₁ + p) hs2
      else blk (bigP H (antiT L)) (y₂.rev + p) hs2', ?_, by simp, by simp [hne], by simp,
    by simp [hne]⟩
  intro σ
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [if_true]
      rw [R₁.first_head_block hs1, hA, hbm]
      simp [readRow, rowOf, hne]
    · simp only [if_true]
      rw [R₁.last_head_block hs2, hT]
  · refine ⟨?_, ?_⟩
    · simp only [hne, if_false]
      rw [R₂.turn.first_head_block hs1', hA', lVec_turn, bVec_turn, hℓ, hbp]
      simp [readRow, rowOf]
    · simp only [hne, if_false]
      rw [R₂.turn.last_head_block hs2', hT']


section Dot

variable [CharZero K]

/-- **`eq:cell-dot` for two cells**: both reads start a cell at the first internal head. -/
theorem dot_b_two (R₁ : CellRead H L C I g₁ y₁ p w W) (R₂ : CellRead H L C I g₂ y₂ p w W)
    (E : EndHeads K w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP H L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP H L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hbm : bVec H (antiT L) y₁.rev g₁.rev p w = bVec H (antiT L) y₂.rev g₂.rev p w)
    (hbp : bVec H L g₂ y₂ p w = bVec H L g₁ y₁ p w) (hχ : L g₂ y₂ = L g₁ y₁)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p) (D : Derivation ℤ K K) (u : Fin (w + 1) → K)
    (hvar : IsVariation D (m + 1) H (X ^ p * ofVec w u))
    (hcut : IsCut L p) (hcut' : IsCut (antiT L) p) (hDχ : D (L g₁ y₁) = 0) {χ : K}
    (hχ' : χ⁻¹ = L g₁ y₁) :
    ∀ σ, dv D ((fun σ : ℤˣ => if σ = 1 then bVec H L g₁ y₁ p w
        else bVec H (antiT L) y₂.rev g₂.rev p w) σ) =
      χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) (lVec L g₁ y₁ W p w)
        (fun σ : ℤˣ => if σ = 1 then bVec H L g₁ y₁ p w
          else bVec H (antiT L) y₂.rev g₂.rev p w) σ ⬝ᵥ u) • e0 w) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨Ba, Ba1, hcell, h1, h2, -, -⟩ :=
    cell_blocks_two R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hbm hbp hχ
  intro σ
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact dot_b_of_read hcell 1 R₁ hg D u hvar hcut hs1 hs2 h1 (by simp) hT hDχ hχ'
  · have := dot_b_of_read hcell (-1) R₂.turn hg' D u hvar hcut' hs1' hs2' h2 (by simp [hne]) hT'
      (by simpa [antiT_apply, hχ] using hDχ) (χ := χ) (by simpa [antiT_apply, hχ] using hχ')
    exact this

/-- **`StartVariation` for the two cells.**  The data of the variation of `lem:two-starts` when the
plain read starts the cell `R₁` and the turned read the cell `R₂` at the first internal head: the
cell blocks (`cell_blocks_two`) and `eq:cell-dot` (`dot_b_two`) are derived.  The remaining named
inputs are the fixedness of the end heads, `ρ` and the gram matrix under the variation
(`hAF`, `hTF`, `hρF`, `hGF`: `D h_k = 0` for `k ≤ w < p`), the opposite nonfirst differences of the two readings
(`hopp`) and the paired edge sum with its constant derivative (`hcommon`, `hS`: the source heads
`A_σ + e g_σ` with fixed rows, `hS_of_source_fixed`). -/
theorem startVariation_two (R₁ : CellRead H L C I g₁ y₁ p w W)
    (R₂ : CellRead H L C I g₂ y₂ p w W) (E : EndHeads K w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP H L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP H L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP H (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hbm : bVec H (antiT L) y₁.rev g₁.rev p w = bVec H (antiT L) y₂.rev g₂.rev p w)
    (hbp : bVec H L g₂ y₂ p w = bVec H L g₁ y₁ p w) (hχ : L g₂ y₂ = L g₁ y₁)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p) (D : Derivation ℤ K K) {u : Fin (w + 1) → K}
    (hu : rhoRow w W ⬝ᵥ u = 0) (hvar : IsVariation D (m + 1) H (X ^ p * ofVec w u))
    (hcut : IsCut L p) (hcut' : IsCut (antiT L) p) {χ : K} (hχ0 : χ ≠ 0) (hχ' : χ⁻¹ = L g₁ y₁)
    (hDχ : D (L g₁ y₁) = 0) (hfu : FixedV D u) (hAF : ∀ σ, FixedM D (E.A σ))
    (hTF : ∀ σ, FixedM D (E.T σ)) (hρF : FixedV D (rhoRow w W)) (hGF : FixedM D (gram w W))
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP H L) (g₁ + p) hs2 - E.A 1) i j +
        (blk (bigP H (antiT L)) (y₂.rev + p) hs2' - E.A (-1)) i j = 0)
    (S : (Fin (w + 1) → K) → Fin (w + 1) → K)
    (hcommon : ∀ x, edV (blk (bigP H L) (g₁ + p) hs2) (blk (bigP H L) g₁ hs1)
        (blk (bigP H L) g₁ hs1) u x +
      edV (blk (bigP H (antiT L)) (y₂.rev + p) hs2') (blk (bigP H (antiT L)) y₂.rev hs1')
        (blk (bigP H (antiT L)) y₂.rev hs1') u x = S x)
    (hS : ∀ x, FixedV D x → InKe w (dv D (S x))) : Nonempty (StartVariation E u) := by
  obtain ⟨Ba, Ba1, hcell, h1, h2, h3, h4⟩ :=
    cell_blocks_two R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hbm hbp hχ
  have hd := dot_b_two R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hbm hbp hχ hg hg' D u hvar hcut
    hcut' hDχ hχ'
  have hDχ0 : D χ = 0 := by
    have h0 : D (χ⁻¹) = 0 := by rw [hχ']; exact hDχ
    have h1 : D (χ * χ⁻¹) = 0 := by rw [mul_inv_cancel₀ hχ0]; exact Derivation.map_one_eq_zero D
    rw [Derivation.leibniz, h0] at h1
    simp only [smul_eq_mul, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hχ0)
  refine ⟨startVariation_of_blocks E Ba Ba1 hcell D hu hχ0 hDχ0 hfu
    hAF hTF hρF hGF hd ?_ S ?_ hS⟩
  · intro i hi j
    rw [h3, h4]; exact hopp i hi j
  · intro x
    rw [h1, h2, h3, h4]; exact hcommon x

end Dot

end SkewRestorationClock.Cell
