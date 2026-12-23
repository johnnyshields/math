/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsEdgePair.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.EnterObserved
import SkewRestorationClock.Operators.HeadsTransverse
import SkewRestorationClock.Ribbon.CutsToEdge

/-!
# The paired edge value is common to mate and source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "the paired value is common to the boards".

`edge_pair_common`: for the windows `[a, a + w]`, `[a + s, a + s + w]` and the driver window
`[s, s + w]`, the sum over the two readings of the edge block `B_k T (1 - B_j) + Z B_j - B_k Z`
(`edgeBlock`, `B_j`, `B_k` the principal projection blocks at `a`, `a + s`, `Z = M_{B_s u}`) is the
same for the mate and for the source, for every input `u`.  The sum of the projections is common
(`common_P_sum`), the motion of each projection is `eq:motion`, and its block from the window `a`
to the window `a + s` is `eq:edge` (`edge_block`); linearity in `u` reduces to `u = z^k`.  The
transfer to a reference edge value is not part of this statement.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- The four boards `LF`, `antiT LF`, `LH`, `antiT LH` are cut at `d`. -/
def Cuts4 {m : ℕ} (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (d : ℕ) : Prop :=
  IsCut LF d ∧ IsCut (antiT LF) d ∧ IsCut LH d ∧ IsCut (antiT LH) d

section Edge

variable {m w a s : ℕ}

theorem edge_block_at {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (u : LambdaField⟦X⟧)
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1)
    (cs : IsCut L s) (cs' : IsCut L (s + (w + 1))) (ca : IsCut L a)
    (cb : IsCut L (a + s + (w + 1))) :
    blk (motionExpr (projOp m L jtSeries) u s) (a + s) a (w + 1) =
      edgeBlock (blk (projOp m L jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m L jtSeries) a a (w + 1)) (mulMat w (act (blk (projOp m L jtSeries) s s (w +
        1)) u))
        (mulMat w u) := by
  have hc : EdgeCuts (projOp m L jtSeries) u s (w + 1) a :=
    edgeCuts_of_cutAt _ u s (w + 1) a (cutAt_projOp_of_isCut L jtSeries cs)
      (cutAt_projOp_of_isCut L jtSeries ca) (cutAt_projOp_of_isCut L jtSeries cb)
  have e1 := edge_block (projOp m L jtSeries) u hc hws
  have d2 := cutAt_projOp_of_isCut L jtSeries cs'
  have hZs := zmat_eq_act_blk (w := w) (projOp m L jtSeries) u (s := s) hs' (fun i k h1 h2 h3 => by
    unfold Operators.ext
    split_ifs with h
    · exact d2 ⟨i, h.1⟩ ⟨k, h.2⟩ (by simpa using h2) (by simpa using h3)
    · rfl)
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [e1, hZs, hT]
  rfl

/-- The edge block with the driver `Z = M_{B_d u}`. -/
noncomputable def edgeBlockU {K : Type*} [Field K] (Bk Bj Bd : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (u : K⟦X⟧) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  edgeBlock Bk Bj (mulMat w (act Bd u)) (mulMat w u)

theorem edgeBlockU_add {K : Type*} [Field K] (Bk Bj Bd : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (u v : K⟦X⟧) : edgeBlockU Bk Bj Bd (u + v) = edgeBlockU Bk Bj Bd u + edgeBlockU Bk Bj Bd v := by
  unfold edgeBlockU edgeBlock
  rw [act_add_right, mulMat_add, mulMat_add]
  noncomm_ring

theorem edgeBlockU_smul {K : Type*} [Field K] (Bk Bj Bd : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (c : K) (u : K⟦X⟧) : edgeBlockU Bk Bj Bd (c • u) = c • edgeBlockU Bk Bj Bd u := by
  unfold edgeBlockU edgeBlock
  rw [act_smul_right, mulMat_smul, mulMat_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

theorem edgeBlockU_congr {K : Type*} [Field K] (Bk Bj Bd : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {u v : K⟦X⟧} (h : ∀ n ≤ w, coeff n u = coeff n v) :
    edgeBlockU Bk Bj Bd u = edgeBlockU Bk Bj Bd v := by
  have h1 : mulMat w u = mulMat w v := mulMat_congr h
  have h2 : coeffVec w u = coeffVec w v := by ext i; simp [coeffVec_apply, h i (by omega)]
  unfold edgeBlockU edgeBlock act
  rw [h1, h2]

/-- **The paired edge block is common to mate and source**, for an input whose shifted series has a
variation. -/
theorem edge_pair_common_var {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1)
    (c1 : Cuts4 LF LH s) (c2 : Cuts4 LF LH (s + (w + 1))) (c3 : Cuts4 LF LH a)
    (c4 : Cuts4 LF LH (a + s + (w + 1)))
    {D1 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u)) :
    edgeBlockU (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u =
    edgeBlockU (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u := by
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
  unfold edgeBlockU
  rwa [edge_block_at u hws hs' c1.2.2.1 c2.2.2.1 c3.2.2.1 c4.2.2.1,
    edge_block_at u hws hs' c1.2.2.2 c2.2.2.2 c3.2.2.2 c4.2.2.2,
    edge_block_at u hws hs' c1.1 c2.1 c3.1 c4.1,
    edge_block_at u hws hs' c1.2.1 c2.2.1 c3.2.1 c4.2.1] at key

/-- **The paired edge block is common to mate and source, for every input.**  `1 ≤ s`; `s + w ≤ m`;
variations of `z^k` exist for `1 ≤ k ≤ m`. -/
theorem edge_pair_common {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (c1 : Cuts4 LF LH s) (c2 : Cuts4 LF LH (s + (w + 1))) (c3 : Cuts4 LF LH a)
    (c4 : Cuts4 LF LH (a + s + (w + 1)))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u : LambdaField⟦X⟧) :
    edgeBlockU (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u =
    edgeBlockU (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u := by
  set Q : LambdaField⟦X⟧ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun u =>
    (edgeBlockU (blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LH jtSeries) a a (w + 1)) (blk (projOp m LH jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u) -
    (edgeBlockU (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m LF jtSeries) s s (w + 1)) u +
      edgeBlockU (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u) with hQ
  have h := vanish_of_monomials (w := w) Q
    (fun x y => by simp only [hQ, edgeBlockU_add]; abel)
    (fun c x => by simp only [hQ, edgeBlockU_smul, smul_add, smul_sub])
    (fun x y hxy => by simp only [hQ, edgeBlockU_congr _ _ _ hxy])
    (fun k hk => by
      obtain ⟨D1, hD1⟩ := hvar (s + k) (by omega) (by omega)
      have := edge_pair_common_var hF hH h0F h0H hlastF hlastH hχ hws hs' c1 c2 c3 c4
        (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) (by rw [← _root_.pow_add]; exact hD1)
      simp only [hQ, this, sub_self]) u
  exact sub_eq_zero.mp h

end Edge

end SkewRestorationClock.Operators
