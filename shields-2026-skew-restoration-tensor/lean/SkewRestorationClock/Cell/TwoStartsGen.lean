/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsGen.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsFixed
import SkewRestorationClock.Cell.TwoStartsLow
import SkewRestorationClock.Cell.TwoStartsSource

/-!
# `lem:two-starts` for two cell reads: the variation with the fixedness inputs discharged

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`).

`startVariation_of_cells`: if the plain read starts the cell `R₁` and the turned read starts the
cell `R₂` at the first internal head, with the cuts of the cells after `w` and before `p`, then for
every driver `u` of the kernel of `ρ` with entries in the low field there is a `StartVariation`.
Compared with `startVariation_two`, the following inputs are no longer arguments:

* `D χ = 0` (`dLgy_zero_of_cellRead`: the monic gradient `D χ = ρ(u) = 0`);
* the fixedness of the end heads, of `ρ` and of the Gram matrix (`fixed_cell_data`: they are
  rational in the letters through `h_w`);
* the cross identities of the two cells (`cross_of_shapes`, from the four selection equalities);
* the derivation (`exists_variation_free`).

The remaining named inputs are `hopp` (the opposite nonfirst differences of the two reads) and the
paired edge sum `hcommon`, `hS`.  Reductions to the source: `hopp_of_common_sum` (the common sum of
the two reads, `common_P_sum`, and the positive rows `A_σ + e g_σ` of the source heads at the last
window of the cell); `hS_of_source_heads` (the derivative of the source edge sum, with the source
heads `A_σ + e g_σ` of fixed first rows, lies in `𝕂 e`).  The equality `hcommon` of the mate's
edge sum with the source's is not derived: `edge_sum_all_at` requires the cut at `p + w + 1` (inside the
cell), which a cell does not provide (at `tsA` the height `hAt` at `5` is nonzero).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon Matrix PowerSeries Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}

/-- **`StartVariation` for two cell reads.** -/
theorem startVariation_of_cells (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₂ y₂ p w W)
    (E : EndHeads LambdaField w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP jtSeries L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP jtSeries L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hCY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    (hcut : IsCut L p) (hcut' : IsCut (antiT L) p)
    (hcA₁ : IsCut (compInv L g₁ y₁) (g₁ + (w + 1))) (hcT₁ : IsCut (compInv L g₁ y₁) (g₁ + p))
    (hcA₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + (w + 1)))
    (hcT₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + p))
    {u : Fin (w + 1) → LambdaField} (hF : LowVec (lowFree p m) u) (hu : rhoRow w W ⬝ᵥ u = 0)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) (g₁ + p) hs2 - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2' - E.A (-1)) i j = 0)
    (S : (Fin (w + 1) → LambdaField) → Fin (w + 1) → LambdaField)
    (hcommon : ∀ x, edV (blk (bigP jtSeries L) (g₁ + p) hs2) (blk (bigP jtSeries L) g₁ hs1)
        (blk (bigP jtSeries L) g₁ hs1) u x +
      edV (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2')
        (blk (bigP jtSeries (antiT L)) y₂.rev hs1')
        (blk (bigP jtSeries (antiT L)) y₂.rev hs1') u x = S x)
    (hS : ∀ D : DerOn LambdaField, (∀ x ∈ lowFree p m, D x = 0) → ∀ x, FixedV D x →
      InKe w (dv D (S x))) :
    Nonempty (StartVariation E u) := by
  have hp1 : 1 ≤ p := by have := R₁.hwp; omega
  obtain ⟨hbm, hbp, hχ⟩ := cross_of_shapes R₁ R₂ hCY hIY hCYt hIYt
  obtain ⟨D, hvar, hD⟩ := exists_variation_free (m + 1) p (X ^ p * ofVec w u)
    (fun k hk => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]) hp1
  simp only [Nat.add_sub_cancel] at hD
  obtain ⟨a1, a2, a3, a4⟩ := fixed_cell_data R₁ hcA₁ hcT₁ hs1 hs2 m D hD
  obtain ⟨b1, b2, b3, b4⟩ := fixed_cell_data R₂.turn hcA₂ hcT₂ hs1' hs2' m D hD
  refine startVariation_two R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hbm hbp hχ hg hg' D hu hvar
    hcut hcut' (χ := (L g₁ y₁)⁻¹) (inv_ne_zero R₁.comp.ne) (inv_inv _)
    (dLgy_zero_of_cellRead R₁ D hvar hu) (fun i => hD _ (hF i)) ?_ ?_ a3 a4 hopp S hcommon
    (hS D hD)
  · intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [hA]; exact a1
    · rw [hA']; exact b1
  · intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [hT]; exact a2
    · rw [hT']; exact b2

/-- **`hopp` from the source** (`lem:paired`, the common sum of the two reads, and the positive rows
of the source heads).  The sum of the two reads' principal blocks of the mate at a window `a` is
that of the source (`common_P_sum`: no cut is needed); the source blocks at `a` have the initial positive
rows, `A_σ + e g_σ` (the neutral inclusion in the source).  Then the nonfirst differences
`P_σ(a) - A_σ` of the two reads are opposite.  Here `a = g₁ + p = y₂.rev + p` is the window of
the last head of the cell. -/
theorem hopp_of_common_sum (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (E : EndHeads LambdaField w W) {a : ℕ}
    (hs2 : (g₁ : ℕ) + p + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (ha : (g₁ : ℕ) + p = a) (ha' : (y₂.rev : ℕ) + p = a)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (g2 : ℤˣ → Fin (w + 1) → LambdaField)
    (h2 : Operators.blk (projOp m LF jtSeries) a a (w + 1) =
      E.A 1 + Matrix.vecMulVec (e0 w) (g2 1))
    (h2' : Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) =
      E.A (-1) + Matrix.vecMulVec (e0 w) (g2 (-1))) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) (g₁ + p) hs2 - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2' - E.A (-1)) i j = 0 := by
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F R₁.zero_not_col hlastF
    (by simpa using R₁.last_not_row) hH0 hχ (exists_letter_derivation m) (exists_variation m)
  have hblk : Operators.blk (projOp m L jtSeries) a a (w + 1) +
      Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1) =
      Operators.blk (projOp m LF jtSeries) a a (w + 1) +
        Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) := by
    rw [← blk_add, ← blk_add, hsum]
  intro i hi j
  have h := congrFun (congrFun hblk i) j
  rw [h2, h2'] at h
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply, if_neg hi,
    zero_mul, add_zero] at h
  simp only [cellBlk_eq_blk_gen, bigP_eq_projOp, ha, ha', Matrix.sub_apply]
  linear_combination h

/-- **`hS` from the source heads** (`lem:strip`, the neutral inclusion): the source heads at the
windows `p` and `2 p` have the initial positive rows, `A_σ + e g_σ`, with `A_σ` and the first rows
`g_σ` fixed by the variation; then the derivative of the source edge sum, at a fixed driver and a
fixed input, lies in `𝕂 e`. -/
theorem hS_of_source_heads (E : EndHeads LambdaField w W)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (g1 g2 : ℤˣ → Fin (w + 1) → LambdaField)
    (h1 : Operators.blk (projOp m LF jtSeries) p p (w + 1) =
      E.A 1 + Matrix.vecMulVec (e0 w) (g1 1))
    (h1' : Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1) =
      E.A (-1) + Matrix.vecMulVec (e0 w) (g1 (-1)))
    (h2 : Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1) =
      E.A 1 + Matrix.vecMulVec (e0 w) (g2 1))
    (h2' : Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1) =
      E.A (-1) + Matrix.vecMulVec (e0 w) (g2 (-1)))
    (D : DerOn LambdaField) (hA : ∀ σ, FixedM D (E.A σ)) (hg1 : ∀ σ, FixedV D (g1 σ))
    (hg2 : ∀ σ, FixedV D (g2 σ)) {u : Fin (w + 1) → LambdaField} (hu : FixedV D u)
    (x : Fin (w + 1) → LambdaField) (hx : FixedV D x) :
    InKe w (dv D
      (edV (Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1))
          (Operators.blk (projOp m LF jtSeries) p p (w + 1))
          (Operators.blk (projOp m LF jtSeries) p p (w + 1)) u x +
        edV (Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1))
          (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1))
          (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1)) u x)) := by
  rw [h1, h1', h2, h2']
  exact hS_of_source_fixed E.A g1 g2 hA hg1 hg2 hu x hx

end SkewRestorationClock.Cell
