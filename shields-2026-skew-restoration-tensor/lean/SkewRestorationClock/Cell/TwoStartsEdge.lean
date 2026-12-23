/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsEdge.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.EdgeSumPoly
import SkewRestorationClock.Cell.TwoStartsGen

/-!
# `hcommon` of `lem:two-starts` from the cuts before `J_1` and after `J_2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "On `J_2 × J_1` the derivative of the whole projection is [...] Only
the cuts before `J_1` and after `J_2` are used: both shifts start at least at `p`."

`hcommon_of_source`: for the two cells of `startVariation_of_cells` starting at the first internal
head (`g₁ = y₂.rev = p`), the sum over the two mate reads of the edge expressions
`edV (P(2p)) (P(p)) (P(p)) u x` equals the same sum for a source `LF` of the same terminal value, for
every driver `u` and input `x`.  The cuts of the mate are those of the components (`CompData`:
`cutL`, `cutR`, and of the turned read), none inside the cell; the source needs `EdgeCutSet3`: its cuts
at `p` and at `2 p + w + 1` in both reads.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon Matrix PowerSeries Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}

/-- A component of a padded inverse gives the cuts of the board before and after it. -/
theorem isCut_of_compData
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g₁ y₁) :
    IsCut L (g₁ : ℕ) ∧ IsCut L ((y₁ : ℕ) + 1) := by
  refine ⟨fun k l hk hl => ?_, fun k l hk hl => ?_⟩
  · unfold Operators.ext
    split_ifs with hkl
    · exact h.cutL ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ (Fin.mk_lt_mk.mpr hk) (Fin.mk_le_mk.mpr hl)
    · rfl
  · unfold Operators.ext
    split_ifs with hkl
    · exact h.cutR ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    · rfl

/-- **`hcommon` from the source** (`eq:edge` summed over the two reads), with the cuts before `J_1`
and after `J_2` only. -/
theorem hcommon_of_source (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₂ y₂ p w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (cF : EdgeCutSet3 LF w p p) (cG : EdgeCutSet3 (antiT LF) w p p) (hp : 1 ≤ p)
    (u x : Fin (w + 1) → LambdaField) :
    edV (blk (bigP jtSeries L) (g₁ + p) hs2) (blk (bigP jtSeries L) g₁ hs1)
        (blk (bigP jtSeries L) g₁ hs1) u x +
      edV (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2')
        (blk (bigP jtSeries (antiT L)) y₂.rev hs1') (blk (bigP jtSeries (antiT L)) y₂.rev hs1') u x =
    edV (Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1))
        (Operators.blk (projOp m LF jtSeries) p p (w + 1))
        (Operators.blk (projOp m LF jtSeries) p p (w + 1)) u x +
      edV (Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1))
        (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1))
        (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1)) u x := by
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  have hy1 := R₁.hy
  have hy2 := R₂.turn.hy
  have hwa : p + p + (w + 1) ≤ m + 1 := by have := y₁.2; omega
  have hws : p + (w + 1) ≤ m + 1 := by omega
  obtain ⟨k1, k2⟩ := isCut_of_compData R₁.comp
  obtain ⟨k3, k4⟩ := isCut_of_compData R₂.turn.comp
  have e1 : (g₁ : ℕ) = p := hg
  have e2 : (y₁ : ℕ) + 1 = p + p + (w + 1) := by omega
  have e3 : ((y₂.rev : ℕ)) = p := hg'
  have e4 : ((g₂.rev : ℕ)) + 1 = p + p + (w + 1) := by
    omega
  have cH : EdgeCutSet3 L w p p := ⟨by rw [← e1]; exact k1, by rw [← e1]; exact k1,
    by rw [← e2]; exact k2⟩
  have cK : EdgeCutSet3 (antiT L) w p p := ⟨by rw [← e3]; exact k3, by rw [← e3]; exact k3,
    by rw [← e4]; exact k4⟩
  have h := edge_sum_all_poly (s := p) (a := p) hF hH h0F R₁.zero_not_col hlastF
    (by simpa using R₁.last_not_row) hχ hws hwa cF cG cH cK hp (exists_variation m) (ofVec w u)
  have h' := congrArg (fun M => M *ᵥ x) h
  simp only [Matrix.add_mulVec, edgeGen_mulVec] at h'
  simp only [cellBlk_eq_blk_gen, bigP_eq_projOp, hg, hg']
  exact h'

end SkewRestorationClock.Cell
