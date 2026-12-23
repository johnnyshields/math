/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/EdgeRowsBoards.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.EdgeRows
import SkewRestorationClock.Cell.EdgeSumPoly
import SkewRestorationClock.Cell.CaseInputs
import SkewRestorationClock.Cell.FreeEdgeBoard

/-!
# `eq:free-edge` from the boards, with the receiving cut only in the rows `1, …, w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "The sender's before-cut and the receiver's no-later-input positive rows suffice,
even on the stopping edge."

`EdgeCutSet3W L w s a`: the cuts of `L` at `s` and at `a` (before the sender and before the
first head), and the rows `1, …, w` of the receiving window `a + s` have no input beyond it, as
a statement on the projection.  `EdgeCutSet3.toW`: the three cuts of `EdgeCutSet3` give it.
`free_edge_of_boards_row` is `free_edge_of_boards` for these cut sets (four boards); its conclusion is
`InKe`, an identity modulo `𝕂 e`, which is insensitive to the first row.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem RowEq.add'' {ℓ : ℕ} {K : Type*} [Field K] {X Y X' Y' : Matrix (Fin ℓ) (Fin ℓ) K}
    (h : RowEq X X') (h' : RowEq Y Y') : RowEq (X + Y) (X' + Y') := fun i hi j => by
  simp only [Matrix.add_apply, h i hi j, h' i hi j]

section Boards

variable {m w s a : ℕ}

/-- The cuts of a board for the edge from the window `a` to the window `a + s`, with the row
condition on the receiving window only in the rows `1, …, w`. -/
structure EdgeCutSet3W (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (w s a : ℕ) : Prop where
  s_cut : IsCut L s
  a_cut : IsCut L a
  a_rows : ∀ i k, a + s + 1 ≤ i → i < a + s + (w + 1) → a + s + (w + 1) ≤ k →
    ext (projOp m L jtSeries) i k = 0

theorem EdgeCutSet3.toW {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : EdgeCutSet3 L w s a) : EdgeCutSet3W L w s a :=
  ⟨h.s_cut, h.a_cut, fun i k h1 h2 h3 => (edgeCutsPoly (w := w) (s := s) (a := a) 0 h).row i k
    (by omega) h2 h3⟩

theorem edgeCutsPolyW {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (u : LambdaField⟦X⟧)
    (h : EdgeCutSet3W L w s a) : EdgeCutsW (projOp m L jtSeries) u s (w + 1) a := by
  have hs := cutAt_projOp_of_isCut L jtSeries h.s_cut
  have ha := cutAt_projOp_of_isCut L jtSeries h.a_cut
  refine ⟨fun n hn => ?_, fun k l hal hla hka => ?_, h.a_rows⟩
  · by_cases hnm : n < m + 1
    · unfold drive
      rw [coeff_ofVec_of_lt _ hnm]
      simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ℕ) < s
      · rw [coeff_lt_shift_mul u s hj, mul_zero]
      · rw [hs ⟨n, hnm⟩ j hn (by omega), zero_mul]
    · unfold drive
      rw [coeff_ofVec_of_not_lt _ hnm]
  · unfold Operators.ext
    split_ifs with hh
    · exact ha ⟨k, hh.1⟩ ⟨l, hh.2⟩ hka hal
    · rfl

/-- **The edge block of the motion in the rows `1, …, w` of the receiving window.** -/
theorem edge_block_alg_row {K' : Type*} [Field K'] (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hu : ∀ k, w < k → coeff k u = 0)
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (hc : EdgeCutsW P u s (w + 1) a) :
    RowEq (blk (motionExpr P u s) (a + s) a (w + 1))
      (edgeGen (blk P (a + s) (a + s) (w + 1)) (blk P a a (w + 1)) (blk P s s (w + 1)) u) := by
  have e1 := edge_block_row hc hwa
  have hZs := zmat_eq_act_blk_poly (w := w) P u hu hws
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [hZs, hT] at e1
  exact e1

/-- **The paired sum of the edge expressions is common to mate and source, in the rows
`1, …, w`.** -/
theorem edge_sum_common_row {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3W LF w s a) (cG : EdgeCutSet3W (antiT LF) w s a)
    (cH : EdgeCutSet3W LH w s a) (cK : EdgeCutSet3W (antiT LH) w s a)
    {D1 : DerL} {u : LambdaField⟦X⟧} (hu : ∀ k, w < k → coeff k u = 0)
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u)) :
    RowEq (edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u)
    (edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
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
  have rF := edge_block_alg_row _ u hu hws hwa (edgeCutsPolyW u cF)
  have rG := edge_block_alg_row _ u hu hws hwa (edgeCutsPolyW u cG)
  have rH := edge_block_alg_row _ u hu hws hwa (edgeCutsPolyW u cH)
  have rK := edge_block_alg_row _ u hu hws hwa (edgeCutsPolyW u cK)
  exact (rH.add'' rK).symm'.symm'.symm'.trans' (by rw [key]; exact (rF.add'' rG))


/-- The matrix with its first row zeroed. -/
def rowMask {ℓ : ℕ} {K : Type*} [Field K] (M : Matrix (Fin ℓ) (Fin ℓ) K) : Matrix (Fin ℓ) (Fin ℓ) K :=
  Matrix.of fun i j => if (i : ℕ) = 0 then 0 else M i j

theorem rowMask_add {ℓ : ℕ} {K : Type*} [Field K] (M N : Matrix (Fin ℓ) (Fin ℓ) K) :
    rowMask (M + N) = rowMask M + rowMask N := by
  ext i j; simp only [rowMask, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem rowMask_sub {ℓ : ℕ} {K : Type*} [Field K] (M N : Matrix (Fin ℓ) (Fin ℓ) K) :
    rowMask (M - N) = rowMask M - rowMask N := by
  ext i j; simp only [rowMask, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem rowMask_smul {ℓ : ℕ} {K : Type*} [Field K] (c : K) (M : Matrix (Fin ℓ) (Fin ℓ) K) :
    rowMask (c • M) = c • rowMask M := by
  ext i j; simp only [rowMask, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem rowEq_iff_rowMask {ℓ : ℕ} {K : Type*} [Field K] {M N : Matrix (Fin ℓ) (Fin ℓ) K} :
    RowEq M N ↔ rowMask M = rowMask N := by
  constructor
  · intro h; ext i j
    simp only [rowMask, Matrix.of_apply]
    split_ifs with hi
    · rfl
    · exact h i hi j
  · intro h i hi j
    have := congrFun (congrFun h i) j
    simpa [rowMask, hi] using this

theorem rowMask_sub_eq_zero {ℓ : ℕ} {K : Type*} [Field K] {M N : Matrix (Fin ℓ) (Fin ℓ) K}
    (h : RowEq M N) : rowMask (M - N) = 0 := by
  ext i j
  simp only [rowMask, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply]
  split_ifs with hi
  · rfl
  · rw [h i hi j, sub_self]

theorem rowEq_of_rowMask_sub {ℓ : ℕ} {K : Type*} [Field K] {M N : Matrix (Fin ℓ) (Fin ℓ) K}
    (h : rowMask (M - N) = 0) : RowEq M N := fun i hi j => by
  have := congrFun (congrFun h i) j
  simpa [rowMask, hi, sub_eq_zero] using this

theorem inKe_mulVec_of_rowEq {w : ℕ} {M N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (h : RowEq M N) (x : Fin (w + 1) → LambdaField) : InKe w ((M - N) *ᵥ x) :=
  inKe_of_rows_zero _ (fun i hi j => by
    simp only [Matrix.sub_apply, h i (fun e => hi (Fin.ext e)) j, sub_self]) x

/-- **Reduction to monomials, in the rows `1, …, w`.**  Two additive homogeneous maps of series to
matrices that depend only on the coefficients of degree at most `w` agree in all rows but the first
when they do on `z^k`, `k ≤ w`. -/
theorem rowEq_of_monomials {w : ℕ} (F G : LambdaField⟦X⟧ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hFa : ∀ a b, F (a + b) = F a + F b) (hFs : ∀ (c : LambdaField) a, F (c • a) = c • F a)
    (hFc : ∀ u v : LambdaField⟦X⟧, (∀ n ≤ w, coeff n u = coeff n v) → F u = F v)
    (hGa : ∀ a b, G (a + b) = G a + G b) (hGs : ∀ (c : LambdaField) a, G (c • a) = c • G a)
    (hGc : ∀ u v : LambdaField⟦X⟧, (∀ n ≤ w, coeff n u = coeff n v) → G u = G v)
    (hmono : ∀ k, k ≤ w → RowEq (F ((X : LambdaField⟦X⟧) ^ k)) (G ((X : LambdaField⟦X⟧) ^ k)))
    (u : LambdaField⟦X⟧) : RowEq (F u) (G u) := by
  have h := vanish_of_monomials (w := w) (fun u => rowMask (F u - G u))
    (fun a b => by
      simp only [hFa, hGa]
      rw [← rowMask_add]
      congr 1; abel)
    (fun c a => by
      simp only [hFs, hGs, ← smul_sub]
      rw [rowMask_smul])
    (fun a b hab => by simp only [hFc a b hab, hGc a b hab])
    (fun k hk => rowMask_sub_eq_zero (hmono k hk)) u
  exact rowEq_of_rowMask_sub h

/-- **The paired sum of the edge expressions is common to mate and source in the rows
`1, …, w`, for every input.** -/
theorem edge_sum_all_row {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3W LF w s a) (cG : EdgeCutSet3W (antiT LF) w s a)
    (cH : EdgeCutSet3W LH w s a) (cK : EdgeCutSet3W (antiT LH) w s a)
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u : LambdaField⟦X⟧) :
    RowEq (edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u)
    (edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u) := by
  refine rowEq_of_monomials (w := w)
    (fun u => edgeGen (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u)
    (fun u => edgeGen (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeGen (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u)
    (fun a b => by simp only [edgeGen_add]; abel)
    (fun c a => by simp only [edgeGen_smul, smul_add])
    (fun a b hab => by simp only [edgeGen_congr _ _ _ hab])
    (fun a b => by simp only [edgeGen_add]; abel)
    (fun c a => by simp only [edgeGen_smul, smul_add])
    (fun a b hab => by simp only [edgeGen_congr _ _ _ hab])
    (fun k hk => ?_) u
  obtain ⟨D1, hD1⟩ := hvar (s + k) (by omega) (by omega)
  have hmono : ∀ n, w < n → coeff n ((X : LambdaField⟦X⟧) ^ k) = 0 := fun n hn => by
    rw [coeff_X_pow]; simp only [ite_eq_right_iff]; intro h; omega
  exact edge_sum_common_row hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK
    (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) hmono (by rw [← pow_add]; exact hD1)

/-- **`eq:free-edge` from the boards, with the receiving cut only in the rows `1, …, w`.** -/
theorem free_edge_of_boards_row {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3W LF w s a) (cG : EdgeCutSet3W (antiT LF) w s a)
    (cH : EdgeCutSet3W LH w s a) (cK : EdgeCutSet3W (antiT LH) w s a) (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (Ap Am Xn Xc X1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1 gm1 : Fin (w + 1) → LambdaField)
    (hmPn : blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) =
      Ap + Matrix.vecMulVec (e0 w) fpn + Xn)
    (hmPc : blk (projOp m LH jtSeries) a a (w + 1) = Ap + Matrix.vecMulVec (e0 w) fpc + Xc)
    (hmP1 : blk (projOp m LH jtSeries) s s (w + 1) = Ap + Matrix.vecMulVec (e0 w) fp1 + X1)
    (hmMn : blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fmn - Xn)
    (hmMc : blk (projOp m (antiT LH) jtSeries) a a (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fmc - Xc)
    (hmM1 : blk (projOp m (antiT LH) jtSeries) s s (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fm1 - X1)
    (hsPn : blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1) = Ap + Matrix.vecMulVec (e0 w) gpn)
    (hsPc : blk (projOp m LF jtSeries) a a (w + 1) = Ap + Matrix.vecMulVec (e0 w) gpc)
    (hsP1 : blk (projOp m LF jtSeries) s s (w + 1) = Ap + Matrix.vecMulVec (e0 w) gp1)
    (hsMn : blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1) =
      Am + Matrix.vecMulVec (e0 w) gmn)
    (hsMc : blk (projOp m (antiT LF) jtSeries) a a (w + 1) = Am + Matrix.vecMulVec (e0 w) gmc)
    (hsM1 : blk (projOp m (antiT LF) jtSeries) s s (w + 1) = Am + Matrix.vecMulVec (e0 w) gm1)
    (hn : fpn + fmn = gpn + gmn) (hc : fpc + fmc = gpc + gmc) (h1 : fp1 + fm1 = gp1 + gm1)
    (u x : Fin (w + 1) → LambdaField) :
    InKe w (freeEdge (Ap - Am) X1 Xc Xn u x ((fp1 - fm1) ⬝ᵥ u) ((fpc - fmc) ⬝ᵥ x)) := by
  have hsum := edge_sum_all_row hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK hs1 hvar
    (ofVec w u)
  have hz : InKe w ((edV (Ap + Matrix.vecMulVec (e0 w) fpn + Xn)
        (Ap + Matrix.vecMulVec (e0 w) fpc + Xc) (Ap + Matrix.vecMulVec (e0 w) fp1 + X1) u x
      + edV (Am + Matrix.vecMulVec (e0 w) fmn - Xn) (Am + Matrix.vecMulVec (e0 w) fmc - Xc)
        (Am + Matrix.vecMulVec (e0 w) fm1 - X1) u x)
      - (edV (Ap + Matrix.vecMulVec (e0 w) gpn) (Ap + Matrix.vecMulVec (e0 w) gpc)
          (Ap + Matrix.vecMulVec (e0 w) gp1) u x
        + edV (Am + Matrix.vecMulVec (e0 w) gmn) (Am + Matrix.vecMulVec (e0 w) gmc)
          (Am + Matrix.vecMulVec (e0 w) gm1) u x)) := by
    have hD := inKe_mulVec_of_rowEq hsum x
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, edgeGen_mulVec, hmPn, hmPc, hmP1, hmMn, hmMc,
      hmM1, hsPn, hsPc, hsP1, hsMn, hsMc, hsM1] at hD
    exact hD
  have hE := free_edge_expansion Ap Am Xn Xc X1 fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1 gm1
    hn hc h1 u x
  have := inKe_sub hE hz
  rwa [add_sub_cancel_left] at this

end Boards

end SkewRestorationClock.Cell
