/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsKerEdge
import SkewRestorationBash.Exit.CellsPredWindow

/-!
# The entering equation of a run: the algebra of the tested edge

Four reads with paired window sums at the target grid and at the first grid, and the same tested
predecessor vector in the mate and the source of each direction, give an equation in the mate-minus-
source differences.
-/

open scoped Matrix

namespace SkewRestorationBash

section Algebra

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The tested edge response of a read: `B T a + B W v − W a`. -/
def testedEdge (T B W : Matrix (Fin d) (Fin d) R) (v a : Fin d → R) : Fin d → R :=
  B *ᵥ (T *ᵥ a) + B *ᵥ (W *ᵥ v) - W *ᵥ a

/-- The entering equation: with `X = B_H − B_F`, `ΔW = W_H − W_F`, `D_B = B_F − B_rF`,
`D_W = W_F − W_rF` and `δ = a − ā`, the difference of the tested edges of the mate pair and the
source pair is the left side below. -/
theorem entering_algebra (T B₁ B₂ B₃ B₄ W₁ W₂ W₃ W₄ : Matrix (Fin d) (Fin d) R)
    (v a b : Fin d → R)
    (hB : B₁ + B₂ = B₃ + B₄) (hW : W₁ + W₂ = W₃ + W₄)
    (h : testedEdge T B₁ W₁ v a + testedEdge T B₂ W₂ v b =
      testedEdge T B₃ W₃ v a + testedEdge T B₄ W₄ v b) :
    (B₁ - B₃) *ᵥ (T *ᵥ (a - b)) + (B₃ - B₄) *ᵥ ((W₁ - W₃) *ᵥ v) +
      (B₁ - B₃) *ᵥ ((W₃ - W₄) *ᵥ v) + (2 : R) • ((B₁ - B₃) *ᵥ ((W₁ - W₃) *ᵥ v)) -
      (W₁ - W₃) *ᵥ (a - b) = 0 := by
  have e2 : B₂ = B₃ + B₄ - B₁ := eq_sub_of_add_eq' hB
  have f2 : W₂ = W₃ + W₄ - W₁ := eq_sub_of_add_eq' hW
  subst e2 f2
  unfold testedEdge at h
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
    two_smul] at h ⊢
  rw [← sub_eq_zero] at h
  rw [← h]
  abel

end Algebra

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- `pathEdge` applied to a vector is the tested edge of the predecessor image. -/
theorem pathEdge_mulVec {d : ℕ} (T W A B : Matrix (Fin d) (Fin d) CohField) (v : Fin d → CohField) :
    pathEdge T W A B *ᵥ v = testedEdge T B W v (A *ᵥ v) := by
  rw [pathEdge_eq_form]
  unfold testedEdge
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- The entering equation from the four tested edges, abstractly. -/
theorem enter_abstract {d : ℕ} (T AH ArH AF ArF BH BrH BF BrF WH WrH WF WrF :
    Matrix (Fin d) (Fin d) CohField) (v : Fin d → CohField)
    (hB : BH + BrH = BF + BrF) (hW : WH + WrH = WF + WrF)
    (hN : AH *ᵥ v = AF *ᵥ v) (hO : ArH *ᵥ v = ArF *ᵥ v)
    (hE : (pathEdge T WH AH BH + pathEdge T WrH ArH BrH) *ᵥ v =
      (pathEdge T WF AF BF + pathEdge T WrF ArF BrF) *ᵥ v) :
    (BH - BF) *ᵥ (T *ᵥ (AH *ᵥ v - ArH *ᵥ v)) + (BF - BrF) *ᵥ ((WH - WF) *ᵥ v) +
      (BH - BF) *ᵥ ((WF - WrF) *ᵥ v) + (2 : CohField) • ((BH - BF) *ᵥ ((WH - WF) *ᵥ v)) -
      (WH - WF) *ᵥ (AH *ᵥ v - ArH *ᵥ v) = 0 := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, pathEdge_mulVec, pathEdge_mulVec, pathEdge_mulVec,
    pathEdge_mulVec, ← hN, ← hO] at hE
  exact entering_algebra T BH BrH BF BrF WH WrH WF WrF v (AH *ᵥ v) (ArH *ᵥ v) hB hW hE

/-- **The entering equation of a run from the tested edge.**  Given the equality of the edge
responses of the mate pair and the source pair on a vector `v` that the predecessor windows of each
direction agree on, the equation in the differences `X = B_H − B_F`, the first connection defect, the
source differences and `δ = a − ā`.  The target grid `1 + t` and the first grid are any grids of
the head, with no order between `1` and `t`. -/
theorem cells_entering_of_edge {F H : Diagram} {n p w t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1))
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (v : Fin (w + 1) → CohField)
    (hpredN : headWin hHT p w t *ᵥ v = headWin hFT p w t *ᵥ v)
    (hpredO : headWin hHrT p w t *ᵥ v = headWin hFrT p w t *ᵥ v)
    (hbase : ∀ k : Fin (w + 1),
      ((pathEdge (ordinaryStrideShift CohField (w + 1) a.val)
            (connMat fun j => headWin hHT p w 1 j a) (headWin hHT p w t) (headWin hHT p w (1 + t)) +
          pathEdge (ordinaryStrideShift CohField (w + 1) a.val)
            (connMat fun j => headWin hHrT p w 1 j a) (headWin hHrT p w t)
            (headWin hHrT p w (1 + t))) *ᵥ v) k =
        ((pathEdge (ordinaryStrideShift CohField (w + 1) a.val)
            (connMat fun j => headWin hFT p w 1 j a) (headWin hFT p w t) (headWin hFT p w (1 + t)) +
          pathEdge (ordinaryStrideShift CohField (w + 1) a.val)
            (connMat fun j => headWin hFrT p w 1 j a) (headWin hFrT p w t)
            (headWin hFrT p w (1 + t))) *ᵥ v) k) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let B := fun (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) =>
      headWin hD p w (1 + t)
    (B H hHT - B F hFT) *ᵥ (T *ᵥ (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v)) +
        (B F hFT - B (rotate F) hFrT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v) +
        (B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hFT p w 1 - headWin hFrT p w 1) j a)) *ᵥ v) +
        (2 : CohField) • ((B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v)) -
        (connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ
          (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v) = 0 := by
  intro T B
  have hpair1 := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT (i := 1 + t) (p := p) (w := w)
    (by simpa using hm)
  have hpair2 := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT (i := 1) (p := p) (w := w)
    (by simpa using hs)
  have hWsum : (connMat fun j => headWin hHT p w 1 j a) + (connMat fun j => headWin hHrT p w 1 j a) =
      (connMat fun j => headWin hFT p w 1 j a) + (connMat fun j => headWin hFrT p w 1 j a) := by
    have e1 := (connMat_add (fun j => headWin hHT p w 1 j a) (fun j => headWin hHrT p w 1 j a)).symm
    have e2 := (connMat_add (fun j => headWin hFT p w 1 j a) (fun j => headWin hFrT p w 1 j a)).symm
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => connMat fun j => M j a)
      hpair2
  have key := enter_abstract T (headWin hHT p w t) (headWin hHrT p w t) (headWin hFT p w t)
    (headWin hFrT p w t) (headWin hHT p w (1 + t)) (headWin hHrT p w (1 + t))
    (headWin hFT p w (1 + t)) (headWin hFrT p w (1 + t))
    (connMat fun j => headWin hHT p w 1 j a) (connMat fun j => headWin hHrT p w 1 j a)
    (connMat fun j => headWin hFT p w 1 j a) (connMat fun j => headWin hFrT p w 1 j a) v
    hpair1 hWsum hpredN hpredO (funext hbase)
  have e : ∀ A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      connMat (fun j => (A - B) j a) = connMat (fun j => A j a) - connMat (fun j => B j a) :=
    fun A B => connMat_sub _ _
  simp only [e]
  exact key

/-- **The entering equation of a run, exact form.**  At grid `t ≥ 2` the cell of each read that ends
in the head interval is crossed by the cut before `t p` only through its start row; with the
predecessor windows of the mate and the source agreeing on the kernel `v` in each direction, the
tested edges give the equation in the differences `X = B_H − B_F` at the target `1 + t`, the first
connection defect `ΔW`, the source differences `D_B`, `D_W` and `δ = a − ā`. -/
theorem cells_entering_edge {F H : Diagram} {n p w t c₀ : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hp : 0 < p) (ht : 2 ≤ t) (hc₀ : c₀ < t * p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (htw : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (v : Fin (w + 1) → CohField)
    (vH : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vHr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vF : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vFr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (hpredN : headWin hHT p w t *ᵥ v = headWin hFT p w t *ᵥ v)
    (hpredO : headWin hHrT p w t *ᵥ v = headWin hFrT p w t *ᵥ v) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let B := fun (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) =>
      headWin hD p w (1 + t)
    (B H hHT - B F hFT) *ᵥ (T *ᵥ (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v)) +
        (B F hFT - B (rotate F) hFrT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v) +
        (B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hFT p w 1 - headWin hFrT p w 1) j a)) *ᵥ v) +
        (2 : CohField) • ((B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v)) -
        (connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ
          (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v) = 0 := by
  intro T B
  have hst : 1 * p < t * p := Nat.mul_lt_mul_of_pos_right (show 1 < t by omega) hp
  exact cells_entering_of_edge hF hH hwhole hFT hFrT hHT hHrT a hs hm v hpredN hpredO
    (cells_edge_sum_ker hF hH hwhole hFT hFrT hHT hHrT a (s := 1) (t := t) (c₀ := c₀)
      (by simpa using hp) hc₀ hs htw hm cH cHr cF cFr
      (fun x z h1 h2 => cutExc_zero cH x z (c := 1 * p) (by simp) h1 h2 (by omega))
      (fun x z h1 h2 => cutExc_zero cHr x z (c := 1 * p) (by simp) h1 h2 (by omega))
      (fun x z h1 h2 => cutExc_zero cF x z (c := 1 * p) (by simp) h1 h2 (by omega))
      (fun x z h1 h2 => cutExc_zero cFr x z (c := 1 * p) (by simp) h1 h2 (by omega))
      v vH vHr vF vFr)

end SkewRestorationBash
