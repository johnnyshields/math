/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeEdgeBoard.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.FreeEdge
import SkewRestorationClock.Operators.EnterObserved

/-!
# `eq:free-edge` from the boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): "Use the driver `z^p u` [...] In one read the expression is
`B_{j+1} M_u (1 - B_j) x + (B_1 u)(B_j x) - B_{j+1}(x B_1 u)`. [...] On the mate, expansion of the
summed difference [...] gives `eq:free-edge`."

* `edge_sum_common_at`: for the windows `a` and `a + s` and the first head at `s` of the boards of a
  source `F` and a mate `H` with the same terminal Schur complement, the sum over the two readings
  of the edge expression `edgeGen` is common to mate and source (`eq:edge` summed, at an arbitrary
  window `a`; `Operators.edge_sum_common` is the window `a = 0`).
* `edgeGen_mulVec`: the expression on a vector is `edV`.
* `free_edge_of_boards`: with the head decompositions `B_j^± = A_± + e f_j^± ± X_j` of the mate and
  `S_j^± = A_± + e g_j^±` of the source, the identity `eq:free-edge` (`InKe (freeEdge ...)`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Gen

variable {K : Type*} [Field K] {w : ℕ}

/-- The edge expression `B' T (1 - B) + Z B - B' Z` with `T = M_u`, `Z = M_{B_1 u}`. -/
noncomputable def edgeGen (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  B' * mulMat w u * (1 - B) + mulMat w (act B1 u) * B - B' * mulMat w (act B1 u)

theorem edgeGen_mulVec (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : Fin (w + 1) → K) :
    edgeGen B' B B1 (ofVec w u) *ᵥ x = edV B' B B1 u x := by
  have hB : act B1 (ofVec w u) = ofVec w (B1 *ᵥ u) := by simp [act]
  simp only [edgeGen, hB, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.one_mulVec]
  rfl

theorem edgeGen_add (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u v : K⟦X⟧) :
    edgeGen B' B B1 (u + v) = edgeGen B' B B1 u + edgeGen B' B B1 v := by
  unfold edgeGen
  rw [act_add_right, mulMat_add, mulMat_add]
  noncomm_ring

theorem edgeGen_smul (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K) (u : K⟦X⟧) :
    edgeGen B' B B1 (c • u) = c • edgeGen B' B B1 u := by
  unfold edgeGen
  rw [act_smul_right, mulMat_smul, mulMat_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

theorem edgeGen_congr (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {u v : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n u = coeff n v) : edgeGen B' B B1 u = edgeGen B' B B1 v := by
  have h1 : mulMat w u = mulMat w v := mulMat_congr h
  have h2 : coeffVec w u = coeffVec w v := by ext i; simp [coeffVec_apply, h i (by omega)]
  unfold edgeGen act
  rw [h1, h2]

end Gen

section Boards

variable {m w s a : ℕ}

/-- The four cuts of a board used by the edge from the window `a` to the window `a + s`, with the
first head at `s`. -/
structure EdgeCutSet (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (w s a : ℕ) : Prop where
  s_cut : IsCut L s
  s_end : IsCut L (s + (w + 1))
  a_cut : IsCut L a
  a_end : IsCut L (a + s + (w + 1))

/-- **The edge block of the motion at an arbitrary window** (`eq:edge`). -/
theorem edge_block_alg_at {K' : Type*} [Field K'] (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (hc : EdgeCuts P u s (w + 1) a) (hc0 : EdgeCuts P u s (w + 1) 0) :
    blk (motionExpr P u s) (a + s) a (w + 1) =
      edgeGen (blk P (a + s) (a + s) (w + 1)) (blk P a a (w + 1)) (blk P s s (w + 1)) u := by
  have e1 := edge_block P u hc hwa
  have hZs := zmat_eq_act_blk (w := w) P u (s := s) hws (fun i k h1 h2 h3 =>
    hc0.row i k (by omega) (by omega) (by omega))
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [e1, hZs, hT]
  rfl

theorem edgeCutsAt {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (u : LambdaField⟦X⟧)
    (h : EdgeCutSet L w s a) :
    EdgeCuts (projOp m L jtSeries) u s (w + 1) a ∧
      EdgeCuts (projOp m L jtSeries) u s (w + 1) 0 := by
  have z : CutAt (projOp m L jtSeries) 0 := fun a b ha hb => absurd ha (Nat.not_lt_zero _)
  have d1 := cutAt_projOp_of_isCut L jtSeries h.s_cut
  have d2 := cutAt_projOp_of_isCut L jtSeries h.s_end
  have d3 := cutAt_projOp_of_isCut L jtSeries h.a_cut
  have d4 := cutAt_projOp_of_isCut L jtSeries h.a_end
  exact ⟨edgeCuts_of_cutAt _ u s (w + 1) a d1 d3 d4,
    edgeCuts_of_cutAt _ u s (w + 1) 0 d1 z (by simpa using d2)⟩

/-- **The paired sum of the edge expressions at the window `a` is common to mate and source.** -/
theorem edge_sum_common_at {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet LF w s a) (cG : EdgeCutSet (antiT LF) w s a)
    (cH : EdgeCutSet LH w s a) (cK : EdgeCutSet (antiT LH) w s a)
    {D1 : DerL} {u : LambdaField⟦X⟧}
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
  obtain ⟨a1, a0⟩ := edgeCutsAt (w := w) (s := s) (a := a) u cF
  obtain ⟨b1, b0⟩ := edgeCutsAt (w := w) (s := s) (a := a) u cG
  obtain ⟨c1, c0⟩ := edgeCutsAt (w := w) (s := s) (a := a) u cH
  obtain ⟨d1, d0⟩ := edgeCutsAt (w := w) (s := s) (a := a) u cK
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
  rwa [edge_block_alg_at _ u hws hwa c1 c0, edge_block_alg_at _ u hws hwa d1 d0,
    edge_block_alg_at _ u hws hwa a1 a0, edge_block_alg_at _ u hws hwa b1 b0] at key

/-- **The paired sum of the edge expressions at the window `a` is common to mate and source, for
every input.** -/
theorem edge_sum_all_at {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet LF w s a) (cG : EdgeCutSet (antiT LF) w s a)
    (cH : EdgeCutSet LH w s a) (cK : EdgeCutSet (antiT LH) w s a)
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
      have := edge_sum_common_at hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK
        (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) (by rw [← pow_add]; exact hD1)
      simp only [hQ, this, sub_self]) u
  exact sub_eq_zero.mp h

/-- **`eq:free-edge` from the boards.**  Let the mate heads at the windows `a + s`, `a`, `s` of the
two readings be `A_± + e f^± ± X` (`hmP`, `hmM`) and the source heads `A_± + e g^±` (`hsP`, `hsM`),
the sums `f^+ + f^-`, `g^+ + g^-` equal (`hfg`: the paired sum of the first rows is the source
value).  Then `eq:free-edge` holds as `InKe (freeEdge ...)`. -/
theorem free_edge_of_boards {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet LF w s a) (cG : EdgeCutSet (antiT LF) w s a)
    (cH : EdgeCutSet LH w s a) (cK : EdgeCutSet (antiT LH) w s a) (hs1 : 1 ≤ s)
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
  have hsum := edge_sum_all_at hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK hs1 hvar
    (ofVec w u)
  have hv := congrArg (fun M => M *ᵥ x) hsum
  simp only [Matrix.add_mulVec, edgeGen_mulVec, hmPn, hmPc, hmP1, hmMn, hmMc, hmM1, hsPn, hsPc,
    hsP1, hsMn, hsMc, hsM1] at hv
  have := free_edge_expansion Ap Am Xn Xc X1 fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1 gm1
    hn hc h1 u x
  rw [hv, sub_self, zero_add] at this
  exact this

theorem dot_mono {K : Type*} [Field K] {w : ℕ} (f : Fin (w + 1) → K) {i : ℕ} (hi : i ≤ w) :
    f ⬝ᵥ mono w i = f ⟨i, by omega⟩ := by
  simp only [dotProduct, mono, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (w + 1))]
  · simp
  · intro l _ hl
    have : (l : ℕ) ≠ i := fun h => hl (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end Boards

end SkewRestorationClock.Cell
