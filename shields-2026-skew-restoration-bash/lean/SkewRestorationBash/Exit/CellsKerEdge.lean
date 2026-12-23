/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsKerRead
import SkewRestorationBash.Exit.CellsPathInterface

/-!
# The edge responses of the four reads at an occupied predecessor

`cells_edge_sum` with the cut before the `t`-board replaced by the stencil exception in each read: the
edge responses of the mate and its half-turn, tested on a vector `v` in the kernel of the stencil
row of each read, sum to those of the source.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem cells_edge_sum_ker {F H : Diagram} {n p w s t c₀ : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hsp : 0 < s * p) (hc₀ : c₀ < t * p)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (hSH : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized x z = 0)
    (hSHr : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized x z = 0)
    (hSF : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized x z = 0)
    (hSFr : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized x z = 0)
    (v : Fin (w + 1) → CohField)
    (vH : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized ⟨c₀, by omega⟩
        (strideWindow ht l) * v l = 0)
    (vHr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized ⟨c₀, by omega⟩
        (strideWindow ht l) * v l = 0)
    (vF : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized ⟨c₀, by omega⟩
        (strideWindow ht l) * v l = 0)
    (vFr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized ⟨c₀, by omega⟩
        (strideWindow ht l) * v l = 0) (k : Fin (w + 1)) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    ((pathEdge T (connMat fun j => headWin hHT p w s j a) (headWin hHT p w t)
          (headWin hHT p w (s + t)) +
        pathEdge T (connMat fun j => headWin hHrT p w s j a) (headWin hHrT p w t)
          (headWin hHrT p w (s + t))) *ᵥ v) k =
      ((pathEdge T (connMat fun j => headWin hFT p w s j a) (headWin hFT p w t)
          (headWin hFT p w (s + t)) +
        pathEdge T (connMat fun j => headWin hFrT p w s j a) (headWin hFrT p w t)
          (headWin hFrT p w (s + t))) *ᵥ v) k := by
  intro T
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd (strideWindow hs a).val) hsum
  simp only [map_add, matrix_derivative_add_apply] at hd
  have key (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hS : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
        (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized x z = 0)
      (hc : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
        (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized)
      (hv : ∑ l : Fin (w + 1),
        (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized ⟨c₀, by omega⟩
          (strideWindow ht l) * v l = 0) :
      ∑ l : Fin (w + 1), matrixDerivative (rawLetterDerivation (strideWindow hs a).val)
        (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized
        (strideWindow hm k) (strideWindow ht l) * v l =
      ((pathEdge T (connMat fun j => headWin hD p w s j a) (headWin hD p w t)
          (headWin hD p w (s + t)) *ᵥ v) k) := by
    rw [read_entry_derivative_ker hD hsp hS hc₀ hs ht hm hc a k v hv, pathEdge_eq_form,
      Matrix.mulVec, dotProduct]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply]
  rw [← key H hHT hSH cH vH, ← key (rotate H) hHrT hSHr cHr vHr, ← key F hFT hSF cF vF,
    ← key (rotate F) hFrT hSFr cFr vFr]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    A (strideWindow hm k) (strideWindow ht l)) hd
  simp only [Matrix.add_apply] at h2
  rw [← add_mul, ← add_mul, h2]

end SkewRestorationBash
