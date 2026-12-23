/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeEdge.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.Statements

/-!
# The expansion behind `eq:free-edge`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): "In one read the expression is
`B_{j+1} M_u (1 - B_j) x + (B_1 u)(B_j x) - B_{j+1}(x B_1 u)`. [...] On the mate, expansion of the
summed difference, with overall sign reversed, gives `eq:free-edge`."

`edV B' B B1 u x` is that expression.  For the mate heads `B_j^± = A_± + e f_j^± ± X_j` and the
source heads `S_j^± = A_± + e g_j^±` with equal sums `f_j^+ + f_j^- = g_j^+ + g_j^-`, the sum of the
two readings on the mate minus that on the source is, modulo `𝕂 e`, minus `freeEdge`
(`free_edge_expansion`).  So the identity `eq:free-edge` is the statement that the summed edge
expressions of mate and source agree.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

theorem rm_add_right (a b c : Fin (w + 1) → K) : rm a (b + c) = rm a b + rm a c := by
  simp [rm, Matrix.mulVec_add]

theorem rm_sub_right (a b c : Fin (w + 1) → K) : rm a (b - c) = rm a b - rm a c := by
  simp [rm, Matrix.mulVec_sub]

theorem rm_smul_right (a b : Fin (w + 1) → K) (c : K) : rm a (c • b) = c • rm a b := by
  simp [rm, Matrix.mulVec_smul]

theorem rm_add_left (a b c : Fin (w + 1) → K) : rm (a + b) c = rm a c + rm b c := by
  rw [rm_comm, rm_add_right, rm_comm c a, rm_comm c b]

theorem rm_sub_left (a b c : Fin (w + 1) → K) : rm (a - b) c = rm a c - rm b c := by
  rw [rm_comm, rm_sub_right, rm_comm c a, rm_comm c b]

theorem rm_smul_left (a b : Fin (w + 1) → K) (c : K) : rm (c • a) b = c • rm a b := by
  rw [rm_comm, rm_smul_right, rm_comm]

theorem rm_e0_right (a : Fin (w + 1) → K) : rm a (e0 w) = a := by
  unfold rm
  rw [mulMat_mulVec_e0, coeffVec_ofVec]

theorem rm_e0_left (a : Fin (w + 1) → K) : rm (e0 w) a = a := by
  rw [rm_comm, rm_e0_right]

theorem vecMulVec_mulVec' (a b v : Fin (w + 1) → K) :
    (Matrix.vecMulVec a b) *ᵥ v = (b ⬝ᵥ v) • a := by
  simp [Matrix.vecMulVec_mulVec]

/-- The edge expression `B' M_u (1 - B) x + (B_1 u)(B x) - B'(x B_1 u)`. -/
noncomputable def edV (B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : Fin (w + 1) → K) :
    Fin (w + 1) → K :=
  B' *ᵥ rm u (x - B *ᵥ x) + rm (B1 *ᵥ u) (B *ᵥ x) - B' *ᵥ rm (B1 *ᵥ u) x

theorem piQ_e0 : piQ K w (e0 w) = 0 := (piQ_eq_zero_iff _).mpr ⟨1, by simp⟩

/-- **The expansion of `eq:free-edge`.**  Mate heads `B_c^± = A_± + e f_c^± ± X_c` at the
windows `c ∈ {n, c, 1}` (`n` the next window, `c` the current one, `1` the first internal one) and
source heads `S_c^± = A_± + e g_c^±` with `f_c^+ + f_c^- = g_c^+ + g_c^-`.  Then
`(edV^+ + edV^-)(mate) - (edV^+ + edV^-)(source) + freeEdge ∈ 𝕂 e`, with `D = A_+ - A_-`,
`r_1(u) = (f_1^+ - f_1^-) u`, `r_c(x) = (f_c^+ - f_c^-) x`. -/
theorem free_edge_expansion (Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Xn Xc X1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1
      gm1 : Fin (w + 1) → K)
    (hn : fpn + fmn = gpn + gmn) (hc : fpc + fmc = gpc + gmc) (h1 : fp1 + fm1 = gp1 + gm1)
    (u x : Fin (w + 1) → K) :
    InKe w
      ((edV (Ap + Matrix.vecMulVec (e0 w) fpn + Xn) (Ap + Matrix.vecMulVec (e0 w) fpc + Xc)
          (Ap + Matrix.vecMulVec (e0 w) fp1 + X1) u x
        + edV (Am + Matrix.vecMulVec (e0 w) fmn - Xn) (Am + Matrix.vecMulVec (e0 w) fmc - Xc)
          (Am + Matrix.vecMulVec (e0 w) fm1 - X1) u x)
        - (edV (Ap + Matrix.vecMulVec (e0 w) gpn) (Ap + Matrix.vecMulVec (e0 w) gpc)
            (Ap + Matrix.vecMulVec (e0 w) gp1) u x
          + edV (Am + Matrix.vecMulVec (e0 w) gmn) (Am + Matrix.vecMulVec (e0 w) gmc)
            (Am + Matrix.vecMulVec (e0 w) gm1) u x)
        + freeEdge (Ap - Am) X1 Xc Xn u x ((fp1 - fm1) ⬝ᵥ u) ((fpc - fmc) ⬝ᵥ x)) := by
  rw [← piQ_eq_zero_iff]
  have hg1 : gm1 = fp1 + fm1 - gp1 := by rw [h1]; abel
  have hgc : gmc = fpc + fmc - gpc := by rw [hc]; abel
  have hgn : gmn = fpn + fmn - gpn := by rw [hn]; abel
  rw [hg1, hgc, hgn]
  have c1 := rm_comm x (Ap *ᵥ u)
  have c2 := rm_comm x (Am *ᵥ u)
  have c3 := rm_comm x (X1 *ᵥ u)
  have c4 := rm_comm (Xc *ᵥ x) u
  have c5 := rm_comm (Xc *ᵥ x) (Ap *ᵥ u)
  have c6 := rm_comm (Xc *ᵥ x) (Am *ᵥ u)
  have c7 := rm_comm (Xc *ᵥ x) (X1 *ᵥ u)
  simp only [edV, freeEdge, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, vecMulVec_mulVec', rm_add_right, rm_sub_right,
    rm_smul_right, rm_add_left, rm_sub_left, rm_smul_left, rm_e0_right, rm_e0_left, map_add,
    map_sub, map_smul, piQ_e0, smul_zero, add_zero, sub_dotProduct, c1, c2, c3, c4, c5, c6, c7]
  module

end SkewRestorationClock.Cell
