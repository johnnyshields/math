/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsKerEntry
import SkewRestorationBash.Exit.CellsThreeBandProof

/-!
# The derivative of a read at the three-band entry, tested on the kernel of the stencil row

`read_entry_derivative` with the cut before the `t`-board replaced by the stencil exception: the
derivative of the normalized whole inverse of a read in the raw `h_{sp+a}`, at the entries
`(m p + k, t p + l)` summed against a vector `v` in the kernel of the stencil row, is the same sum of
the window expression of the three-band equation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem read_entry_derivative_ker {D : Diagram} {n p w s t c₀ : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hsp : 0 < s * p)
    (hS : ∀ x z : Fin (n + 1), x.val < s * p → s * p ≤ z.val →
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized x z = 0)
    (hc₀ : c₀ < t * p)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (hQ : CutLowerExc {s * p, t * p, (s + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized)
    (a k : Fin (w + 1)) (v : Fin (w + 1) → CohField)
    (hv : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ⟨c₀, by omega⟩
        (strideWindow ht l) * v l = 0) :
    ∑ l : Fin (w + 1), matrixDerivative (rawLetterDerivation (strideWindow hs a).val)
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized
        (strideWindow hm k) (strideWindow ht l) * v l =
      ∑ l : Fin (w + 1),
        (headWin hT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val * headWin hT p w t +
          (headWin hT p w (s + t) * connMat (fun j => headWin hT p w s j a) -
            connMat (fun j => headWin hT p w s j a) * headWin hT p w t)) k l * v l := by
  have hx : 0 < (strideWindow hs a).val := by
    show 0 < s * p + 0 + a.val
    omega
  rw [cap_normalized_derivative _ _ hx]
  have hmo : (s + t) * p = s * p + t * p := Nat.add_mul s t p
  have := entryK_derivative_window' (Q := (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized)
    hmo hS hc₀ hs ht hm hQ a k v hv
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · unfold headWin
    rw [cellsWin_pos hT hs, cellsWin_pos hT ht, cellsWin_pos hT hm]

end SkewRestorationBash
