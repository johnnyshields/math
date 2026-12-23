-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/SpliceRotation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/SpliceRotation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/SpliceRotation.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.FixedCap

/-!
# The rotation of a splice, and the fixed-cap exit at gcd one

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the case `d = 1`):
"The supplied splice equality and whole rotation give
\(s_{B\triangleleft J}=s_{J\triangleleft B}=s_{(J\triangleleft B)^*}=s_{B\triangleleft J^*}\),
\(s_J=s_{J^*}\).  These are the two observations of fixed-cap rigidity ... It follows that
\(J=J^*\)."

* `rotN D`: the half-turn of a normalized beta diagram, normalized again: row `i` is
  `ξ_0 - ζ_{rev i}`, column `i` is `ξ_0 - ξ_{rev i}`.
* `schur_rotN`: the half-turn preserves the skew Schur function (the Jacobi--Trudi matrix is
  transposed and reindexed by `rev` on both sides).
* `rotN_splice_row`, `rotN_splice_col`, `schur_splice_rotN`: the splice-rotation identity
  `(K ◁ B)^* = B^* ◁ K^*`, entrywise and at the level of functions.
* `fixed_cap_exit`: with a connected normalized cap `D` fixed by the half-turn and a connected
  normalized `J`, the equality `s_{D ◁ J} = s_{J ◁ D}` forces `J = J^*`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.FixedCap

namespace BetaRotation

variable {n k b : ℕ}

/-- The half-turn of a normalized beta diagram, normalized again. -/
def rotN (D : BetaDiagram (n + 1)) : BetaDiagram (n + 1) where
  row i := D.row 0 - D.col i.rev
  col i := D.row 0 - D.row i.rev
  row_strictAnti := by
    intro i j hij
    have : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have := D.col_strictAnti this
    simp only
    omega
  col_strictAnti := by
    intro i j hij
    have : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have := D.row_strictAnti this
    simp only
    omega
  row_nonempty i := by
    have := D.row_nonempty i.rev
    omega

theorem rotN_norm (D : BetaDiagram (n + 1)) : IsNorm (rotN D) := by
  change D.row 0 - D.row (Fin.last n).rev = 0
  rw [Fin.rev_last]; ring

theorem rotN_connected (D : BetaDiagram (n + 1)) (hD : D.Connected) : (rotN D).Connected := by
  refine ⟨by omega, fun i hi => ?_⟩
  change D.row 0 - D.row i.rev ≤ D.row 0 - D.col (⟨i.val + 1, hi⟩ : Fin (n + 1)).rev
  have e : (⟨i.val + 1, hi⟩ : Fin (n + 1)).rev = ⟨i.rev.val - 1, by
      simp only [Fin.val_rev]; omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hr : (⟨i.rev.val - 1, by simp only [Fin.val_rev]; omega⟩ : Fin (n + 1)).val + 1 < n + 1 := by
    simp only [Fin.val_rev]; omega
  have := hD.2 ⟨i.rev.val - 1, by simp only [Fin.val_rev]; omega⟩ hr
  have e2 : (⟨(⟨i.rev.val - 1, by simp only [Fin.val_rev]; omega⟩ : Fin (n + 1)).val + 1, hr⟩ :
      Fin (n + 1)) = i.rev := by
    ext; simp only [Fin.val_rev]; omega
  rw [e2] at this
  rw [e]
  omega

/-- **The half-turn preserves the skew Schur function.** -/
theorem schur_rotN (D : BetaDiagram (n + 1)) : (rotN D).schur = D.schur := by
  unfold BetaDiagram.schur
  have hM : (rotN D).matrix = (D.matrix.transpose).submatrix Fin.revPerm Fin.revPerm := by
    refine Matrix.ext fun i j => ?_
    simp only [BetaDiagram.matrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Fin.revPerm_apply]
    change complete ((D.row 0 - D.col i.rev) - (D.row 0 - D.row j.rev)) = _
    congr 1; ring
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-! ### The splice-rotation identity -/

theorem rotN_splice_row (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
    (hB : IsNorm B) (i : Fin (k + b + 1)) :
    (rotN (splice K B hK hB)).row i =
      (splice (rotN B) (rotN K) (rotN_norm B) (rotN_norm K)).row (Fin.cast (by omega) i) := by
  change (spliceRow K B 0) - spliceCol K B i.rev =
    spliceRow (rotN B) (rotN K) (Fin.cast (by omega) i)
  rw [spliceRow_top K B 0 (by simp)]
  have hK0 : K.col (Fin.last k) = 0 := hK
  by_cases h : i.val < b + 1
  · rw [spliceRow_top _ _ _ (by simpa using h), spliceCol_bot K B _ (by simp only [Fin.val_rev]; omega)]
    change B.row 0 + K.row 0 - B.col _ = (K.row 0 - K.col (0 : Fin (k + 1)).rev) +
      (B.row 0 - B.col _)
    have e1 : (0 : Fin (k + 1)).rev = Fin.last k := by ext; simp
    have e2 : (⟨i.rev.val - k, by simp only [Fin.val_rev]; omega⟩ : Fin (b + 1)) =
        (⟨(Fin.cast (by omega) i : Fin (b + k + 1)).val, by simpa using h⟩ : Fin (b + 1)).rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast]; omega
    rw [e1, hK0, e2]; ring
  · rw [spliceRow_bot _ _ _ (by simpa using h), spliceCol_top K B _ (by simp only [Fin.val_rev]; omega)]
    change B.row 0 + K.row 0 - (B.row 0 + K.col _) = K.row 0 - K.col _
    have e2 : (⟨i.rev.val, by simp only [Fin.val_rev]; omega⟩ : Fin (k + 1)) =
        (⟨(Fin.cast (by omega) i : Fin (b + k + 1)).val - b, by simp; omega⟩ : Fin (k + 1)).rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast]; omega
    rw [e2]; ring

theorem rotN_splice_col (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
    (hB : IsNorm B) (i : Fin (k + b + 1)) :
    (rotN (splice K B hK hB)).col i =
      (splice (rotN B) (rotN K) (rotN_norm B) (rotN_norm K)).col (Fin.cast (by omega) i) := by
  change (spliceRow K B 0) - spliceRow K B i.rev =
    spliceCol (rotN B) (rotN K) (Fin.cast (by omega) i)
  rw [spliceRow_top K B 0 (by simp)]
  by_cases h : i.val < b
  · rw [spliceCol_top _ _ _ (by simpa using h), spliceRow_bot K B _ (by simp only [Fin.val_rev]; omega)]
    change B.row 0 + K.row 0 - B.row _ = (K.row 0 - K.col (0 : Fin (k + 1)).rev) +
      (B.row 0 - B.row _)
    have e1 : (0 : Fin (k + 1)).rev = Fin.last k := by ext; simp
    have hK0 : K.col (Fin.last k) = 0 := hK
    have e2 : (⟨i.rev.val - k, by simp only [Fin.val_rev]; omega⟩ : Fin (b + 1)) =
        (⟨(Fin.cast (by omega) i : Fin (b + k + 1)).val, by simp; omega⟩ : Fin (b + 1)).rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast]; omega
    rw [e1, hK0, e2]; ring
  · rw [spliceCol_bot _ _ _ (by simpa using h), spliceRow_top K B _ (by simp only [Fin.val_rev]; omega)]
    change B.row 0 + K.row 0 - (B.row 0 + K.row _) = K.row 0 - K.row _
    have e2 : (⟨i.rev.val, by simp only [Fin.val_rev]; omega⟩ : Fin (k + 1)) =
        (⟨(Fin.cast (by omega) i : Fin (b + k + 1)).val - b, by simp; omega⟩ : Fin (k + 1)).rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast]; omega
    rw [e2]; ring

/-- **The splice-rotation identity**, on functions: `s_{(K ◁ B)^*} = s_{B^* ◁ K^*}`. -/
theorem schur_splice_rotN (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
    (hB : IsNorm B) :
    (splice K B hK hB).schur = (splice (rotN B) (rotN K) (rotN_norm B) (rotN_norm K)).schur := by
  rw [← schur_rotN (splice K B hK hB)]
  unfold BetaDiagram.schur
  have e : k + b + 1 = b + k + 1 := by omega
  have hM : (rotN (splice K B hK hB)).matrix =
      (splice (rotN B) (rotN K) (rotN_norm B) (rotN_norm K)).matrix.submatrix (finCongr e)
        (finCongr e) := by
    refine Matrix.ext fun i j => ?_
    simp only [BetaDiagram.matrix, Matrix.of_apply, Matrix.submatrix_apply, finCongr_apply]
    rw [rotN_splice_row, rotN_splice_col]
  rw [hM, Matrix.det_submatrix_equiv_self]

/-! ### The exit -/

/-- **The fixed-cap exit at `d = 1`.**  Let `D` be a connected normalized cap fixed by the
half-turn and `J` a connected normalized diagram with `s_{D ◁ J} = s_{J ◁ D}`.  Then `J` is fixed
by the half-turn. -/
theorem fixed_cap_exit {d : ℕ} (D : BetaDiagram (d + 1)) (hD : IsNorm D) (hDc : D.Connected)
    (hrot : rotN D = D) (J : BetaDiagram (n + 1)) (hJ : IsNorm J) (hJc : J.Connected)
    (hs : (splice D J hD hJ).schur = (splice J D hJ hD).schur) : rotN J = J := by
  have hsub : ∀ (D' : BetaDiagram (d + 1)) (h' : IsNorm D'), D' = D →
      (splice D' (rotN J) h' (rotN_norm J)).schur = (splice D (rotN J) hD (rotN_norm J)).schur := by
    intro D' h' e; subst e; rfl
  have h2 : (splice D J hD hJ).schur = (splice D (rotN J) hD (rotN_norm J)).schur := by
    rw [hs, schur_splice_rotN J D hJ hD]
    exact hsub _ _ hrot
  obtain ⟨-, hheq⟩ := fixed_cap_rigidity_unconditional D hD hDc J (rotN J) hJ (rotN_norm J) hJc
    (rotN_connected J hJc) (schur_rotN J).symm h2
  exact (eq_of_heq hheq).symm

end BetaRotation

end SkewRibbonRecognition
