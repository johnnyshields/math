/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/EnterPaired.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.EnterHyps
import SkewRestorationClock.Ribbon.EdgeCommon
import SkewRestorationClock.Ribbon.CutsToEdge

/-!
# The entering derivative is the edge block minus the self block

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`): "Subtract the self derivative of `B^σ` from the derivative entering from `0`
in `eq:edge`.  With `B = B^σ`, `A = A^σ` this gives `(B M_u - M_{B u})(B - A) - [B, M_{(B-A)u}]`."

`entering_eq_edge_sub_self` is the algebraic identity behind that sentence: with the edge multiplier
`Z_edge = M_{B u}` and the multiplier `Z_0 = M_{A u}` of the self block,
`entering B (B - A) u = (B T (1 - A) + Z_edge A - B Z_edge) - (B T (1 - B) + Z_0 B - B Z_0)`, where the
first bracket is `edge_block` (the block `[J_t, J_0]` of the motion with input `z^{t p} u`) and the second
the block `[J_t, J_t]` of the motion with input `u`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {w : ℕ}

/-- **The convention of `entering` matches the edge formula exactly.** -/
theorem entering_eq_edge_sub_self (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    entering B (B - A) u =
      (B * mulMat w u * (1 - A) + mulMat w (act B u) * A - B * mulMat w (act B u)) -
        (B * mulMat w u * (1 - B) + mulMat w (act A u) * B - B * mulMat w (act A u)) := by
  unfold entering
  rw [act_sub, mulMat_sub]
  noncomm_ring

section Z

variable {K' : Type*} [Field K'] {m : ℕ}

/-- **The multiplier of the edge is the multiplier of the action of the head.**  If the rows of the
window `[s, s + w]` have no entry beyond the window (`hrow`, the cut at the end of the window), the
Toeplitz matrix `Z` of `z^{-s} P (z^s u)` on the window is the multiplication by `B u`, `B` the
principal block at `s`. -/
theorem zmat_eq_act_blk (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K') (u : K'⟦X⟧) {s : ℕ}
    (hw : s + (w + 1) ≤ m + 1)
    (hrow : ∀ i k : ℕ, s ≤ i → i < s + (w + 1) → s + (w + 1) ≤ k → ext P i k = 0) :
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
    -- reindex the sum
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (winEmb s w hw) Finset.univ))
      (fun k _ hk => ?_), Finset.sum_image (fun a _ b _ h => winEmb_injective s w hw h)]
    · refine Finset.sum_congr rfl fun k' _ => ?_
      rw [blk_apply_win P hw, coeff_X_pow_mul', if_pos (by simp [winEmb])]
      congr 2
      · apply Fin.ext; simp [winEmb]; omega
      · simp [winEmb]
    · -- the terms outside the window vanish
      by_cases h1 : s ≤ (k : ℕ)
      · have h2 : s + (w + 1) ≤ (k : ℕ) := by
          by_contra h2
          exact hk (Finset.mem_image.mpr ⟨⟨(k : ℕ) - s, by omega⟩, Finset.mem_univ _,
            Fin.ext (by simp [winEmb]; omega)⟩)
        have h3 : P ⟨n + s, hnm⟩ k = 0 := by
          have := hrow (n + s) k (by omega) (by omega) h2
          rwa [show ext P (n + s) (k : ℕ) = P ⟨n + s, hnm⟩ k from ext_fin P ⟨n + s, hnm⟩ k] at this
        rw [h3, zero_mul]
      · rw [coeff_X_pow_mul', if_neg h1, mul_zero]
  · rfl

end Z

section Reading

variable {K' : Type*} [Field K'] {m : ℕ}

/-- **The entering derivative of a reading is the edge block minus the self block of the motion.** -/
theorem entering_eq_motion_blocks {D1 D0 : Derivation ℤ K' K'} {u : K'⟦X⟧} {s : ℕ}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K'}
    (h : EdgeReading D1 D0 u s (w + 1) 0 P) (hw : s + (w + 1) ≤ m + 1) :
    entering (blk P s s (w + 1)) (blk P s s (w + 1) - blk P 0 0 (w + 1)) u =
      blk (motionExpr P u s) (0 + s) 0 (w + 1) - blk (motionExpr P u 0) s s (w + 1) := by
  have e1 := edge_block P u h.cut (by omega : 0 + s + (w + 1) ≤ m + 1)
  have e2 := edge_block P u h.cut1 (by omega : 0 + s + 0 + (w + 1) ≤ m + 1)
  simp only [zero_add, add_zero] at e1 e2 ⊢
  have hZs := zmat_eq_act_blk (w := w) P u (s := s) hw (fun i k h1 h2 h3 => h.cut.row i k (by omega)
    (by omega) (by omega))
  have hZ0 := zmat_eq_act_blk (w := w) P u (s := 0) (by omega) (fun i k h1 h2 h3 =>
    h.cut0.row i k (by omega) (by omega) (by omega))
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [e1, e2, hZs, hZ0, hT, entering_eq_edge_sub_self]

end Reading

/-- Derivations of the field `LambdaField`, with the instance path of `IsVariation`. -/
abbrev DerL : Type :=
  @Derivation ℤ LambdaField LambdaField Int.instCommSemiring Field.toSemifield.toCommSemiring
    Field.toSemifield.toAddCommMonoid (Ring.toIntAlgebra LambdaField) Semiring.toModule
    (AddCommGroup.toIntModule LambdaField)

theorem entering_zero_right {K' : Type*} [Field K'] {w : ℕ} (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K')
    (u : K'⟦X⟧) : entering B 0 u = 0 := by
  unfold entering
  have h : act (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K') u = 0 := by
    ext n
    by_cases hn : n < w + 1
    · simp [act, coeff_ofVec_of_lt _ hn]
    · simp [act, coeff_ofVec_of_not_lt _ hn]
  rw [h]
  have h0 : mulMat w (0 : K'⟦X⟧) = 0 := by ext i j; simp [mulMat_apply]
  rw [h0]
  simp

/-- A matrix with zero rows `i ≥ 1` is `e ⊗ (first row)`. -/
theorem eq_vecMulVec_of_rows {K' : Type*} [Field K'] {w : ℕ}
    (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (h : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, N i j = 0) :
    N = Matrix.vecMulVec (coeffVec w (1 : K'⟦X⟧)) (N 0) := by
  ext i j
  rw [coeffVec_one_eq_single]
  by_cases hi : i = 0
  · subst hi; simp [Matrix.vecMulVec]
  · simp [Matrix.vecMulVec, hi, h i hi j]

/-- **`hpair` of `lem:enter` for one input.**  For inputs `z^s u` and `u` with variations `D1`, `D0`,
the paired entering derivative of the mate's heads at the window `s` against the initial window
vanishes: it is the sum of the edge blocks minus the self blocks of the motion of the two readings,
common to mate and source (`common_P_sum` differentiated), and for the source, where the head differs
from the initial one in the first row only, each reading's entering derivative is zero. -/
theorem paired_entering_of_variations {m w s : ℕ}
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
    {D1 D0 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u))
    (hD0 : IsVariation D0 m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u)) :
    entering (blk (projOp m LH jtSeries) s s (w + 1))
        (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
      entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u = 0 := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  -- the edge readings of the four boards
  have mk : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField},
      CutAt (projOp m L jtSeries) s → CutAt (projOp m L jtSeries) (s + (w + 1)) →
      CutAt (projOp m L jtSeries) (w + 1) →
      EdgeCuts (projOp m L jtSeries) u s (w + 1) 0 ∧ EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0 ∧
        EdgeCuts (projOp m L jtSeries) u 0 (w + 1) (0 + s) := by
    intro L c1 c2 c0
    have z : CutAt (projOp m L jtSeries) 0 := fun a b ha hb => absurd ha (Nat.not_lt_zero _)
    refine ⟨edgeCuts_of_cutAt _ u s (w + 1) 0 c1 z (by simpa using c2),
      edgeCuts_of_cutAt _ u 0 (w + 1) 0 z z (by simpa using c0),
      edgeCuts_of_cutAt _ u 0 (w + 1) (0 + s) z (by simpa using c1) (by simpa using c2)⟩
  obtain ⟨a1, a2, a3⟩ := mk (L := LF) (cutAt_projOp_of_isCut LF jtSeries cF1)
    (cutAt_projOp_of_isCut LF jtSeries cF2) (cutAt_projOp_of_isCut LF jtSeries cF0)
  obtain ⟨b1, b2, b3⟩ := mk (L := antiT LF) (cutAt_projOp_of_isCut _ jtSeries cG1)
    (cutAt_projOp_of_isCut _ jtSeries cG2) (cutAt_projOp_of_isCut _ jtSeries cG0)
  obtain ⟨c1, c2, c3⟩ := mk (L := LH) (cutAt_projOp_of_isCut LH jtSeries cH1)
    (cutAt_projOp_of_isCut LH jtSeries cH2) (cutAt_projOp_of_isCut LH jtSeries cH0)
  obtain ⟨d1, d2, d3⟩ := mk (L := antiT LH) (cutAt_projOp_of_isCut _ jtSeries cK1)
    (cutAt_projOp_of_isCut _ jtSeries cK2) (cutAt_projOp_of_isCut _ jtSeries cK0)
  have rF := edgeReading_plus hF h0F hlastF hD1 hD0 a1 a2 a3
  have rG := edgeReading_minus hF h0F hlastF hD1 hD0 b1 b2 b3
  have rH := edgeReading_plus hH h0H hlastH hD1 hD0 c1 c2 c3
  have rK := edgeReading_minus hH h0H hlastH hD1 hD0 d1 d2 d3
  rw [entering_eq_motion_blocks rH hws, entering_eq_motion_blocks rK hws]
  -- the sums of the motion blocks are common
  have key : ∀ (D : DerL) (f : ℕ) (c c' : ℕ),
      matD D (projOp m LF jtSeries) = motionExpr (projOp m LF jtSeries) u f →
      matD D (projOp m (antiT LF) jtSeries) = motionExpr (projOp m (antiT LF) jtSeries) u f →
      matD D (projOp m LH jtSeries) = motionExpr (projOp m LH jtSeries) u f →
      matD D (projOp m (antiT LH) jtSeries) = motionExpr (projOp m (antiT LH) jtSeries) u f →
      blk (motionExpr (projOp m LH jtSeries) u f) c c' (w + 1) +
          blk (motionExpr (projOp m (antiT LH) jtSeries) u f) c c' (w + 1) =
        blk (motionExpr (projOp m LF jtSeries) u f) c c' (w + 1) +
          blk (motionExpr (projOp m (antiT LF) jtSeries) u f) c c' (w + 1) := by
    intro D f c c' m1 m2 m3 m4
    rw [← m1, ← m2, ← m3, ← m4, ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  have k1 := key D1 s (0 + s) 0 rF.mot1 rG.mot1 rH.mot1 rK.mot1
  have k0 := key D0 0 s s rF.mot0 rG.mot0 rH.mot0 rK.mot0
  -- the source: the entering derivatives vanish
  have srcZero : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I'},
      IsPaddedInverse (mulMat m jtSeries) L C I → IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I' →
      0 ∉ C → 0 ∉ C' → IsCut L s → IsCut L (s + (w + 1)) → IsCut L (w + 1) →
      ((Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
        Finset.univ.filter fun j => winEmb s w hws j ∈ I) →
      ((Finset.univ.filter fun j => winEmb s w hws j ∈ C) ⊆
        insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) →
      entering (blk (projOp m L jtSeries) s s (w + 1))
        (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) u = 0 := by
    intro L C I C' I' hL hL' h0 h0' c1 c2 c0 hI hC
    have hr := proj_blk_row_eq hL hL' h0 h0' hws c1 c2 c0 hI hC
    have := eq_vecMulVec_of_rows (blk (projOp m L jtSeries) s s (w + 1) -
      blk (projOp m L jtSeries) 0 0 (w + 1)) (fun i hi j => by
        rw [Matrix.sub_apply, hr i hi j, sub_self])
    rw [this]
    have h2 := entering_split (blk (projOp m L jtSeries) s s (w + 1)) 0
      (((blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) 0)) 1 u
    rw [smul_zero, add_zero] at h2
    rw [h2, entering_zero_right, smul_zero]
  have sF := srcZero hF hF' h0F h0F' cF1 cF2 cF0 hIp hCp
  have sG := srcZero (L := antiT LF) (C' := CF) (I' := IF) hF' (by rw [antiT_antiT]; exact hF) h0F'
    h0F cG1 cG2 cG0 hIm hCm
  rw [entering_eq_motion_blocks rF hws] at sF
  rw [entering_eq_motion_blocks rG hws] at sG
  rw [sub_eq_zero] at sF sG
  rw [sub_add_sub_comm, k1, k0, sF, sG, sub_self]

section Linear

variable {K' : Type*} [Field K'] {w : ℕ}

theorem act_add_right (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (u v : K'⟦X⟧) :
    act B (u + v) = act B u + act B v := by
  ext n
  by_cases h : n < w + 1
  · simp only [act, coeff_ofVec_of_lt _ h, map_add]
    have : coeffVec w (u + v) = coeffVec w u + coeffVec w v := by ext i; simp [coeffVec_apply]
    rw [this, Matrix.mulVec_add]; rfl
  · simp [act, coeff_ofVec_of_not_lt _ h]

theorem act_smul_right (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (c : K') (u : K'⟦X⟧) :
    act B (c • u) = c • act B u := by
  ext n
  by_cases h : n < w + 1
  · simp only [act, coeff_ofVec_of_lt _ h, map_smul]
    have : coeffVec w (c • u) = c • coeffVec w u := by ext i; simp [coeffVec_apply]
    rw [this, Matrix.mulVec_smul]; rfl
  · simp [act, coeff_ofVec_of_not_lt _ h]

theorem entering_add_right (B N : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (u v : K'⟦X⟧) :
    entering B N (u + v) = entering B N u + entering B N v := by
  unfold entering
  rw [act_add_right, act_add_right, mulMat_add, mulMat_add, mulMat_add]
  noncomm_ring

theorem entering_smul_right (B N : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (c : K') (u : K'⟦X⟧) :
    entering B N (c • u) = c • entering B N u := by
  unfold entering
  rw [act_smul_right, act_smul_right, mulMat_smul, mulMat_smul, mulMat_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.sub_mul]

theorem entering_congr (B N : Matrix (Fin (w + 1)) (Fin (w + 1)) K') {u v : K'⟦X⟧}
    (h : ∀ n ≤ w, coeff n u = coeff n v) : entering B N u = entering B N v := by
  have h1 : mulMat w u = mulMat w v := mulMat_congr h
  have h2 : coeffVec w u = coeffVec w v := by ext i; simp [coeffVec_apply, h i (by omega)]
  unfold entering act
  rw [h1, h2]

end Linear

theorem paired_entering_of_order_one {m w s : ℕ}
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
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u : LambdaField⟦X⟧) (hu : constantCoeff u = 0) :
    entering (blk (projOp m LH jtSeries) s s (w + 1))
        (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
      entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u = 0 := by
  set Q : LambdaField⟦X⟧ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun u =>
    entering (blk (projOp m LH jtSeries) s s (w + 1))
        (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
      entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u with hQ
  have hQadd : ∀ a b, Q (a + b) = Q a + Q b := fun a b => by
    simp only [hQ, entering_add_right]; abel
  have hQsmul : ∀ (c : LambdaField) a, Q (c • a) = c • Q a := fun c a => by
    simp only [hQ, entering_smul_right, smul_add]
  have hmono : ∀ k, 1 ≤ k → k ≤ w → Q ((X : LambdaField⟦X⟧) ^ k) = 0 := by
    intro k hk1 hkw
    obtain ⟨D1, hD1⟩ := hvar (s + k) (by omega) (by omega)
    obtain ⟨D0, hD0⟩ := hvar k hk1 (by omega)
    exact paired_entering_of_variations hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
      cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) (D0 := D0)
      (by rw [← pow_add]; exact hD1) (by rw [pow_zero, one_mul]; exact hD0)
  have hsum : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ k ≤ w) →
      Q (∑ k ∈ S, (coeff k u) • (X : LambdaField⟦X⟧) ^ k) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have : Q 0 = 0 := by
        have h := hQadd 0 0
        rw [add_zero] at h
        have h2 : Q 0 - Q 0 = Q 0 + Q 0 - Q 0 := by rw [← h]
        simpa using h2.symm
      simpa using this
    | insert a S ha ih =>
      intro hS
      rw [Finset.sum_insert ha, hQadd, hQsmul, hmono a (hS a (Finset.mem_insert_self _ _)).1
        (hS a (Finset.mem_insert_self _ _)).2, ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))]
      simp
  have hcoef : ∀ n ≤ w, coeff n u =
      coeff n (∑ k ∈ Finset.Icc 1 w, (coeff k u) • (X : LambdaField⟦X⟧) ^ k) := by
    intro n hn
    rw [map_sum]
    simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h0 : n = 0
    · subst h0; simp [hu]
    · simp [Finset.mem_Icc, h0, hn]
  have hcongr : Q u = Q (∑ k ∈ Finset.Icc 1 w, (coeff k u) • (X : LambdaField⟦X⟧) ^ k) := by
    simp only [hQ]
    rw [entering_congr _ _ hcoef, entering_congr _ _ hcoef]
  rw [show (0 : Matrix _ _ _) = 0 from rfl]
  exact hcongr.trans (hsum _ (fun k hk => by simpa using hk))

end SkewRestorationClock.Operators
