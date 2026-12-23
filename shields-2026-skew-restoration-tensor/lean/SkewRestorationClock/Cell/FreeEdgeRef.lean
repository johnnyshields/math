/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeEdgeRef.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeEdge
import SkewRestorationClock.Cell.CaseInputs
import SkewRestorationClock.Cell.FreeStop

/-!
# `eq:free-edge` with the source's own reference

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`sec:cell`,
`lem:free-stop`): "On the source only first-row modifications occur, and their sender term cancels the
multiplication by the actual first response modulo constants"; "Subtract the derivative of the initial
square with low input `u`".

`edV_ref_congr`: the edge expression of heads `B + e a`, `B + e b`, `B + e c` that differ from a
reference `B` only in the first row equals, modulo `𝕂 e`, the expression `edV B B B` of the reference
alone.  So the source side of the summed identity depends only on the references `N_±` of the source, not
on the first rows.  `free_edge_expansion_ref` is `free_edge_expansion` with the source references
`Bp`, `Bm` arbitrary and the one input `hS0`: the summed expression of the references of the source
equals that of the references `Ap`, `Am` of the mate modulo `𝕂 e`, the derivative of the initial square
(common to source and mate by the paired sum at the window `0`).  It replaces the identification
`N_σ = A_σ` of the references off the first row.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

theorem inKe_add' {v v' : Fin (w + 1) → K} (h : InKe w v) (h' : InKe w v') : InKe w (v + v') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [add_smul]⟩

/-- **The edge expression modulo `𝕂 e` depends on the heads only through their reference.** -/
theorem edV_ref_congr (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b c u x : Fin (w + 1) → K) :
    InKe w (edV (B + Matrix.vecMulVec (e0 w) a) (B + Matrix.vecMulVec (e0 w) b)
        (B + Matrix.vecMulVec (e0 w) c) u x - edV B B B u x) := by
  rw [← piQ_eq_zero_iff]
  have c1 := rm_comm x (B *ᵥ u)
  simp only [edV, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, vecMulVec_mulVec', rm_add_right, rm_sub_right, rm_smul_right, rm_add_left,
    rm_sub_left, rm_smul_left, rm_e0_right, rm_e0_left, map_add, map_sub, map_smul, piQ_e0,
    smul_zero, add_zero, sub_dotProduct, c1]
  module

/-- **`free_edge_expansion` with the references of the source arbitrary.**  The source heads are
`Bp + e g`, `Bm + e g'` at the three windows; `hS0` says that the summed expression of the references
`Bp`, `Bm` of the source is that of the references `Ap`, `Am` of the mate, modulo `𝕂 e`. -/
theorem free_edge_expansion_ref (Ap Am Bp Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Xn Xc X1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1
      gm1 : Fin (w + 1) → K)
    (hn : fpn + fmn = gpn + gmn) (hc : fpc + fmc = gpc + gmc) (h1 : fp1 + fm1 = gp1 + gm1)
    (u x : Fin (w + 1) → K)
    (hS0 : InKe w ((edV Bp Bp Bp u x + edV Bm Bm Bm u x) - (edV Ap Ap Ap u x + edV Am Am Am u x))) :
    InKe w
      ((edV (Ap + Matrix.vecMulVec (e0 w) fpn + Xn) (Ap + Matrix.vecMulVec (e0 w) fpc + Xc)
          (Ap + Matrix.vecMulVec (e0 w) fp1 + X1) u x
        + edV (Am + Matrix.vecMulVec (e0 w) fmn - Xn) (Am + Matrix.vecMulVec (e0 w) fmc - Xc)
          (Am + Matrix.vecMulVec (e0 w) fm1 - X1) u x)
        - (edV (Bp + Matrix.vecMulVec (e0 w) gpn) (Bp + Matrix.vecMulVec (e0 w) gpc)
            (Bp + Matrix.vecMulVec (e0 w) gp1) u x
          + edV (Bm + Matrix.vecMulVec (e0 w) gmn) (Bm + Matrix.vecMulVec (e0 w) gmc)
            (Bm + Matrix.vecMulVec (e0 w) gm1) u x)
        + freeEdge (Ap - Am) X1 Xc Xn u x ((fp1 - fm1) ⬝ᵥ u) ((fpc - fmc) ⬝ᵥ x)) := by
  have hE := free_edge_expansion Ap Am Xn Xc X1 fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1 gm1
    hn hc h1 u x
  -- the source in the references of the mate and in its own references
  have hA1 := edV_ref_congr Ap gpn gpc gp1 u x
  have hA2 := edV_ref_congr Am gmn gmc gm1 u x
  have hB1 := edV_ref_congr Bp gpn gpc gp1 u x
  have hB2 := edV_ref_congr Bm gmn gmc gm1 u x
  have key := inKe_sub (inKe_sub (inKe_add' hE (inKe_add' hA1 hA2)) hS0) (inKe_add' hB1 hB2)
  convert key using 1
  abel

end SkewRestorationClock.Cell
