/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairActual.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairFirstRow
import SkewRestorationClock.Operators.HeadsSpanEnter
import SkewRestorationClock.Operators.SpanHeadIncl

/-!
# The paired sums of the actual heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "The paired sum at every internal index similarly differs from
`A + B` by a multiple of `E_0`".

For two boards `LF`, `LH` of `M_𝓗` with the common sum, cut at every head window `i p`, the
principal
projection blocks `B_i^+`, `B_i^-` of the mate (`blk (projOp m LH jtSeries) (i p) (i p) (w + 1)` and
the same for `antiT LH`) have the star duality `B_{M-i}^+ = (B_i^-)^*` for the Gram matrix of
`W = H U U'` (`blk_projOp_adj_antiT`).  `paired_sum_first_row_blk`: the paired sum at a window `s`
differs from the initial paired sum in the first row only (the deviations `Y` of `lem_enter_mate`
cancel).  `hpair_actual` combines this with `pair_first_row`: if the plus block at one internal
index
`s₀` and the minus block at `M - s₀` differ from the initial blocks in the first row only (`Y = 0`
there: `lem_span_head_incl`, `lem_span_head_incl_minus`), the paired sum at every internal index is
`A + A^* + μ E_0` for the reference `A = B_{s₀}^+ - c E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- **The paired sum at a window differs from the initial paired sum in the first row only.** -/
theorem paired_sum_first_row_blk {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    ∃ r : Fin (w + 1) → LambdaField,
      blk (projOp m LH jtSeries) s s (w + 1) + blk (projOp m (antiT LH) jtSeries) s s (w + 1) =
        blk (projOp m LH jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) r := by
  obtain ⟨Y, -, hp, hm, -, -⟩ := lem_enter_mate hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1
    cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have he : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
    rw [coeffVec_one_eq_single]; rfl
  rw [he] at hp hm
  refine ⟨fun b => blk (projOp m LH jtSeries) s s (w + 1) 0 b +
    blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0 b, ?_⟩
  have h1 : blk (projOp m LH jtSeries) s s (w + 1) = blk (projOp m LH jtSeries) 0 0 (w + 1) +
      Matrix.vecMulVec (e0 w) (blk (projOp m LH jtSeries) s s (w + 1) 0) +
      (1 : LambdaField) • Y := by
    rw [add_assoc]; exact sub_eq_iff_eq_add'.mp hp
  have h2 : blk (projOp m (antiT LH) jtSeries) s s (w + 1) =
      blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) +
      Matrix.vecMulVec (e0 w) (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) +
      (-1 : LambdaField) • Y := by
    rw [add_assoc]; exact sub_eq_iff_eq_add'.mp hm
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  ext a b
  simp [Matrix.vecMulVec_apply]
  ring

/-- **`hpair` on the actual boards.** -/
theorem hpair_actual {m w M p : ℕ} (hmM : m = M * p + w) (hp : 1 ≤ p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ m + 1)
    (hcutF : ∀ i, 1 ≤ i → i < M → IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧
      IsCut (antiT LF) (i * p) ∧ IsCut (antiT LF) (i * p + (w + 1)))
    (hcutH : ∀ i, 1 ≤ i → i < M → IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
      IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧ IsCut LH (w + 1) ∧
      IsCut (antiT LH) (w + 1))
    (hincl : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i < M),
      Incl w (i * p) (by omega) (hwin i h2) CF IF ∧
      Incl w (i * p) (by omega) (hwin i h2) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (c : LambdaField) {r₁ r₂ : Fin (w + 1) → LambdaField}
    (hC : blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
        blk (projOp m LH jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₁)
    (hD : blk (projOp m (antiT LH) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
        blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂) :
    ∀ i, 1 ≤ i → i < M → ∃ μ : LambdaField,
      blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) +
        blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1) =
      (blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) - c • E0 w
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) +
        adj (gram w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) - c • E0 w
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) +
        μ • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  refine pair_first_row (M := M) hW (blk (projOp m LH jtSeries) 0 0 (w + 1))
    (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (fun i => blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (fun i => blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1)) ?_ ?_ hs1 hs2 c hC hD
  · intro i hi1 hi2
    have hmwa : i * p + (w + 1) + (M - i) * p = m + 1 := by
      have : (M - i) * p + i * p = M * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    obtain ⟨c1, c2, k1, k2⟩ := hcutH i hi1 hi2
    obtain ⟨d1, d2, l1, l2⟩ := hcutH (M - i) (by omega) (by omega)
    exact blk_projOp_adj_antiT hmwa d1 d2 l1 l2 k1 k2 hU hU'
  · intro i hi1 hi2
    have hsp : 1 ≤ i * p := Nat.mul_pos hi1 hp
    obtain ⟨c1, c2, g1, g2⟩ := hcutF i hi1 hi2
    obtain ⟨d1, d2, k1, k2⟩ := hcutH i hi1 hi2
    obtain ⟨f0, g0, d0, k0⟩ := hcut0
    obtain ⟨i1, i3⟩ := hincl i hi1 hi2
    exact paired_sum_first_row_blk hF hH h0F h0H hlastF hlastH hχ (hwin i hi2) c1 c2 f0 g1 g2 g0
      d1 d2 d0 k1 k2 k0 i1.1 i1.2 i3.1 i3.2 hsp hvar

end SkewRestorationClock.Operators
