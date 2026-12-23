/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/EdgeSumPoly.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeEdgeBoard

/-!
# The paired edge sum with only the cuts before `J_1` and after `J_2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "Only the cuts before \(J_1\) and after \(J_2\) are used: both shifts
start at least at \(p\)."

`edge_sum_common_at` asks for the four cuts at `s`, `s + w + 1`, `a`, `a + s + w + 1`.  The cut at the
end of the first head `s + w + 1` is used only to identify the multiplier `Z` of `z^{-s} P (z^s u)`
on the window with the action of the principal block `B_s`; for a driver `u` of degree at most `w` the
columns beyond the window do not enter (`zmat_eq_act_blk_poly`).  So the cut at `s + w + 1` is not
needed, and the cuts are those of `EdgeCutSet3`: at `s`, `a` and `a + s + w + 1`.

* `zmat_eq_act_blk_poly`: `Z = M_{B_s u}` for `u` of degree at most `w`, no cut at the end of the window;
* `edge_block_alg_poly`: the edge block `[J_{a+s}, J_a]` of the motion is `edgeGen` of the principal
  blocks;
* `edge_sum_all_poly`: the paired sum over the two reads of `edgeGen` is common to mate and source,
  for every input `u`, with the three cuts.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Boards

variable {m w s a : ℕ}

/-- **`Z` is the action of the principal block, for a driver of degree at most `w`.** -/
theorem zmat_eq_act_blk_poly {K' : Type*} [Field K'] (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hu : ∀ k, w < k → coeff k u = 0) (hw : s + (w + 1) ≤ m + 1) :
    Zmat P u s (w + 1) = mulMat w (act (blk P s s (w + 1)) u) := by
  classical
  ext i j
  simp only [Zmat, mulMat_apply, Matrix.of_apply]
  split_ifs with hji
  · set n := (i : ℕ) - j with hn
    have hnw : n < w + 1 := by have := i.2; omega
    have hnm : n + s < m + 1 := by omega
    rw [act, coeff_ofVec_of_lt _ hnw, show (i : ℕ) - j + s = n + s from rfl]
    unfold drive
    rw [coeff_ofVec_of_lt _ hnm]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (winEmb s w hw) Finset.univ))
      (fun k _ hk => ?_), Finset.sum_image (fun a _ b _ h => winEmb_injective s w hw h)]
    · refine Finset.sum_congr rfl fun k' _ => ?_
      rw [blk_apply_win P hw, coeff_X_pow_mul', if_pos (by simp [winEmb])]
      congr 2
      · apply Fin.ext; simp [winEmb]; omega
      · simp [winEmb]
    · by_cases h1 : s ≤ (k : ℕ)
      · have h2 : s + (w + 1) ≤ (k : ℕ) := by
          by_contra h2
          exact hk (Finset.mem_image.mpr ⟨⟨(k : ℕ) - s, by omega⟩, Finset.mem_univ _,
            Fin.ext (by simp [winEmb]; omega)⟩)
        rw [coeff_X_pow_mul', if_pos h1, hu _ (by omega), mul_zero]
      · rw [coeff_X_pow_mul', if_neg h1, mul_zero]
  · rfl

/-- The three cuts of a board used by the edge from the window `a` to the window `a + s`, with the
first head at `s`: before `J_1`, before `J_2` and after `J_2`. -/
structure EdgeCutSet3 (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (w s a : ℕ) : Prop where
  s_cut : IsCut L s
  a_cut : IsCut L a
  a_end : IsCut L (a + s + (w + 1))

theorem edgeCutsPoly {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (u : LambdaField⟦X⟧)
    (h : EdgeCutSet3 L w s a) :
    EdgeCuts (projOp m L jtSeries) u s (w + 1) a :=
  edgeCuts_of_cutAt _ u s (w + 1) a (cutAt_projOp_of_isCut L jtSeries h.s_cut)
    (cutAt_projOp_of_isCut L jtSeries h.a_cut) (cutAt_projOp_of_isCut L jtSeries h.a_end)

/-- **The edge block of the motion with the three cuts.** -/
theorem edge_block_alg_poly {K' : Type*} [Field K'] (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hu : ∀ k, w < k → coeff k u = 0)
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (hc : EdgeCuts P u s (w + 1) a) :
    blk (motionExpr P u s) (a + s) a (w + 1) =
      edgeGen (blk P (a + s) (a + s) (w + 1)) (blk P a a (w + 1)) (blk P s s (w + 1)) u := by
  have e1 := edge_block P u hc hwa
  have hZs := zmat_eq_act_blk_poly (w := w) P u hu hws
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [e1, hZs, hT]
  rfl

/-- **The paired sum of the edge expressions at the window `a` is common to mate and source.** -/
theorem edge_sum_common_poly {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3 LF w s a) (cG : EdgeCutSet3 (antiT LF) w s a)
    (cH : EdgeCutSet3 LH w s a) (cK : EdgeCutSet3 (antiT LH) w s a)
    {D1 : DerL} {u : LambdaField⟦X⟧} (hu : ∀ k, w < k → coeff k u = 0)
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u)) :
    edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u =
    edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain a1 := edgeCutsPoly (w := w) (s := s) (a := a) u cF
  obtain b1 := edgeCutsPoly (w := w) (s := s) (a := a) u cG
  obtain c1 := edgeCutsPoly (w := w) (s := s) (a := a) u cH
  obtain d1 := edgeCutsPoly (w := w) (s := s) (a := a) u cK
  have mF : matD D1 (projOp m LF jtSeries) = motionExpr (projOp m LF jtSeries) u s :=
    motion_of_board hF h0F hlastF hD1
  have mG : matD D1 (projOp m (antiT LF) jtSeries) =
      motionExpr (projOp m (antiT LF) jtSeries) u s := motion_of_board hF' h0F' hlF' hD1
  have mH : matD D1 (projOp m LH jtSeries) = motionExpr (projOp m LH jtSeries) u s :=
    motion_of_board hH h0H hlastH hD1
  have mK : matD D1 (projOp m (antiT LH) jtSeries) =
      motionExpr (projOp m (antiT LH) jtSeries) u s := motion_of_board hH' h0H' hlH' hD1
  have key : blk (motionExpr (projOp m LH jtSeries) u s) (a + s) a (w + 1) +
        blk (motionExpr (projOp m (antiT LH) jtSeries) u s) (a + s) a (w + 1) =
      blk (motionExpr (projOp m LF jtSeries) u s) (a + s) a (w + 1) +
        blk (motionExpr (projOp m (antiT LF) jtSeries) u s) (a + s) a (w + 1) := by
    rw [← mH, ← mK, ← mF, ← mG, ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  rwa [edge_block_alg_poly _ u hu hws hwa c1, edge_block_alg_poly _ u hu hws hwa d1,
    edge_block_alg_poly _ u hu hws hwa a1, edge_block_alg_poly _ u hu hws hwa b1] at key

/-- **The paired sum of the edge expressions at the window `a` is common to mate and source, for
every input.** -/
theorem edge_sum_all_poly {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3 LF w s a) (cG : EdgeCutSet3 (antiT LF) w s a)
    (cH : EdgeCutSet3 LH w s a) (cK : EdgeCutSet3 (antiT LH) w s a)
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u : LambdaField⟦X⟧) :
    edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u =
    edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u := by
  set Q : LambdaField⟦X⟧ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun u =>
    (edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u) -
    (edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u) with hQ
  have h := vanish_of_monomials (w := w) Q
    (fun a b => by simp only [hQ, edgeGen_add]; abel)
    (fun c a => by simp only [hQ, edgeGen_smul, smul_add, smul_sub])
    (fun a b hab => by simp only [hQ, edgeGen_congr _ _ _ hab])
    (fun k hk => by
      obtain ⟨D1, hD1⟩ := hvar (s + k) (by omega) (by omega)
      have := edge_sum_common_poly hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK
        (u := (X : LambdaField⟦X⟧) ^ k) (hu := fun l hl => by rw [PowerSeries.coeff_X_pow, if_neg (by omega)]) (D1 := D1) (by rw [← pow_add]; exact hD1)
      simp only [hQ, this, sub_self]) u
  exact sub_eq_zero.mp h


end Boards

end SkewRestorationClock.Cell
