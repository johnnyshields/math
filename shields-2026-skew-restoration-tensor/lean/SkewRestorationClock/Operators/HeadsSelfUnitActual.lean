/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfUnitActual.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSelfUnit
import SkewRestorationClock.Operators.HeadsPairSum
import SkewRestorationClock.Operators.LowDerivative
import SkewRestorationClock.Operators.HeadsSelfConst
import SkewRestorationClock.Operators.EnterObserved
import SkewRestorationClock.Operators.StarDuality

/-!
# The inputs of `selfExpr_one_of_idem` from the first column of the reference

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, unit case): "Since `Ce, C^*e ∈ 𝕂e` by the first-row comparison,
`A² ≡ A`, `B² ≡ B` and `De ∈ 𝕂e`."

Let `P` be an idempotent block with `P e ∈ K e` and with adjoint `Q = P^*`, `Q e ∈ K e`.  Then
`ρ P ∈ K ρ` (`rhoP_of_adj_e`), and the reference `A = P - c E_0` satisfies `A² ≡ A` modulo `K E_0`
(`refSq_of_idem`) and `A e ∈ K e`.  So the inputs `hA`, `hAe`, `hBe` of `selfExpr_one_of_idem` hold
for the
reference `A = P - c E_0` and `B = Q - c E_0`, given that `P`, `Q` and the heads at `i` are
idempotent.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **`ρ P ∈ K ρ` from `P^* e ∈ K e`.** -/
theorem rhoP_of_adj_e (hW : constantCoeff W ≠ 0) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q : K)
    (hq : adj (gram w W) P *ᵥ e0 w = q • e0 w) :
    rhoRow w W ᵥ* P = q • rhoRow w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set G := gram w W with hG
  have hGe : G *ᵥ e0 w = rhoRow w W := by
    ext i
    have h1 : rhoRow w W = fun j => G 0 j := rhoRow_eq_gram W
    simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
    rw [← Matrix.transpose_apply G i 0, hsym]
  have h1 : G⁻¹ *ᵥ (P.transpose *ᵥ (G *ᵥ e0 w)) = q • e0 w := by
    rw [← hq]; unfold adj
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : P.transpose *ᵥ (G *ᵥ e0 w) = q • (G *ᵥ e0 w) := by
    have := congrArg (fun v => G *ᵥ v) h1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
    exact this
  rw [hGe] at h2
  ext j
  have := congrFun h2 j
  simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using this

/-- **`A² ≡ A` modulo `K E_0` for `A = P - c E_0`.** -/
theorem refSq_of_idem (hW : constantCoeff W ≠ 0) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (p q : K) (hPP : P * P = P) (hPe : P *ᵥ e0 w = p • e0 w)
    (hQe : adj (gram w W) P *ᵥ e0 w = q • e0 w) (c : K) :
    ∃ c' : K, (P - c • E0 w W) * (P - c • E0 w W) = (P - c • E0 w W) + c' • E0 w W := by
  have hrho := rhoP_of_adj_e hW P q hQe
  have h1 : P * E0 w W = p • E0 w W := by
    unfold E0
    rw [Matrix.mul_vecMulVec, hPe, Matrix.smul_vecMulVec]
  have h2 : E0 w W * P = q • E0 w W := by
    unfold E0
    rw [Matrix.vecMulVec_mul, hrho, Matrix.vecMulVec_smul]
  have h3 : E0 w W * E0 w W = (rhoRow w W ⬝ᵥ e0 w) • E0 w W := by
    unfold E0
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  refine ⟨c - c * p - c * q + c * c * (rhoRow w W ⬝ᵥ e0 w), ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPP, h1, h2, h3,
    smul_smul]
  module

/-- **`A e ∈ K e` for `A = P - c E_0`.** -/
theorem refCol_of_col (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (p : K)
    (hPe : P *ᵥ e0 w = p • e0 w) (c : K) :
    ∃ s : K, (P - c • E0 w W) *ᵥ e0 w = s • e0 w := by
  refine ⟨p - c * (rhoRow w W ⬝ᵥ e0 w), ?_⟩
  rw [Matrix.sub_mulVec, hPe, Matrix.smul_mulVec, E0_mulVec]
  simp only [rhoLin_apply]
  module

/-- **`eq:self` at the constant driver on the actual boards.**  The reference `A = P - c E_0` with
`P` the
plus block at `a`, its adjoint is the minus block `Q` at `a'`, the heads at the index `i` are the
actual
blocks at the window `s` with both corners zero; `P e ∈ K e` and `Q e ∈ K e` are the first-column
inputs
(`selfExpr_one_of_idem` takes the idempotence of the heads from `blk_idem_board`). -/
theorem selfExpr_one_actual {m w a a' s M i : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (k0 : IsCut (antiT L) (w + 1)) (c : LambdaField)
    (hws : s + (w + 1) ≤ m + 1)
    (cs1 : IsCut L s) (cs2 : IsCut L (s + (w + 1)))
    (ks1 : IsCut (antiT L) s) (ks2 : IsCut (antiT L) (s + (w + 1)))
    (S : HeadSplit w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) M)
    (hSA : S.A = blk (projOp m L jtSeries) a a (w + 1) -
      c • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
    (hSBp : S.Bp i = blk (projOp m L jtSeries) s s (w + 1))
    (hSBm : S.Bm i = blk (projOp m (antiT L) jtSeries) s s (w + 1))
    (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0) (p q : LambdaField)
    (hPe : blk (projOp m L jtSeries) a a (w + 1) *ᵥ e0 w = p • e0 w)
    (hQe : blk (projOp m (antiT L) jtSeries) a' a' (w + 1) *ᵥ e0 w = q • e0 w) :
    ∃ c' : LambdaField, selfExpr S i 1 =
      c' • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) := by
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hdual := blk_projOp_antiT_adj (w := w) hmwa (L := L) c1 c2 k1 k2 hU hU'
  have hPP := (blk_idem_board hL h0 (by omega : a + (w + 1) ≤ m + 1) c1 c2 c0).1
  have hQe' : adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
      (blk (projOp m L jtSeries) a a (w + 1)) *ᵥ e0 w = q • e0 w := by rw [← hdual]; exact hQe
  have hSB : S.B = adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries)) S.A :=
    rfl
  have e0c : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
    rw [coeffVec_one_eq_single]; rfl
  refine selfExpr_one_of_idem hW S i hP0 hM0 ?_ ?_ ?_ ?_ ?_
  · obtain ⟨c', hc'⟩ := refSq_of_idem hW _ p q hPP hPe hQe' c
    exact ⟨c', by rw [hSA]; exact hc'⟩
  · refine ⟨0, ?_⟩
    rw [hSBp, zero_smul, add_zero]
    exact (blk_idem_board hL h0 hws cs1 cs2 c0).1
  · refine ⟨0, ?_⟩
    rw [hSBm, zero_smul, add_zero]
    exact (blk_idem_board hL' h0' hws ks1 ks2 k0).1
  · obtain ⟨s', hs'⟩ := refCol_of_col (W := jtSeries * unitU m L jtSeries * unitU m (antiT L)
        jtSeries)
      (blk (projOp m L jtSeries) a a (w + 1)) p hPe c
    exact ⟨s', act_eq_smul_one _ _ _ (by rw [e0c, hSA]; exact hs')⟩
  · obtain ⟨s', hs'⟩ := refCol_of_col (W := jtSeries * unitU m L jtSeries * unitU m (antiT L)
        jtSeries)
      (blk (projOp m (antiT L) jtSeries) a' a' (w + 1)) q hQe c
    refine ⟨s', act_eq_smul_one _ _ _ ?_⟩
    rw [e0c, hSB, hSA, adj_sub, adj_smul, adj_E0 hW, ← hdual]
    exact hs'

end SkewRestorationClock.Operators
