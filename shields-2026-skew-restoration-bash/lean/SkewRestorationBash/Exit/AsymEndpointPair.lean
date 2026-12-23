/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The differentiated paired identity at the two ends of the grid

The differentiated paired identity of the whole, restricted to the output indices
`M p, …, M p + w - 1` of the terminal block and the input indices `0, …, w` of the first block, is
the `w × (w + 1)` identity underlying the high response of the two actual caps.  It needs no
interior bounds on the strides: the restriction is by raw index maps, and the paired equality of
the wholes holds before any restriction.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The differentiated paired identity with independent numbers of output and input indices.
TODO-COPIED from `no_tail_differentiate_pair`, which takes one common number. -/
theorem differentiate_pair_rect {n : ℕ} (H F : Bool → NoTailRead n)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (q : ℕ) {a b : ℕ} (l : Fin a → Fin (n + 1)) (r : Fin b → Fin (n + 1)) :
    let Δ := matrixDerivative (rawLetterDerivation q)
    (Δ (H false).Q).submatrix r l + (Δ (H true).Q).submatrix r l =
      (Δ (F false).Q).submatrix r l + (Δ (F true).Q).submatrix r l := by
  intro Δ
  apply Matrix.ext
  intro i j
  have he := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) SkewCoframeRigidity.Coframe.CohField => X (r i) (l j)) hEq
  have h := congrArg (rawLetterDerivation q) he
  change rawLetterDerivation q ((H false).Q (r i) (l j) + (H true).Q (r i) (l j)) =
    rawLetterDerivation q ((F false).Q (r i) (l j) + (F true).Q (r i) (l j)) at h
  simp only [map_add (rawLetterDerivation q)] at h
  exact h

/-- **The terminal-by-first differentiated paired identity.**  For every physical raw `h_q`, the
`w × (w + 1)` block of the differentiated whole, summed over the two readings, is the same for
the mate and for the source. -/
theorem endpoint_differentiated_pair {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hM : 0 < M) (hwp : w < p) (q : ℕ) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let r : Fin w → Fin (N + 1) := fun i => ⟨M * p + i.val, by have := i.isLt; omega⟩
    let l : Fin (w + 1) → Fin (N + 1) := fun j =>
      ⟨j.val, by
        have := j.isLt
        have h1 : p ≤ M * p := by nlinarith
        omega⟩
    let Δ := matrixDerivative (rawLetterDerivation q)
    (Δ (h false).Q).submatrix r l + (Δ (h true).Q).submatrix r l =
      (Δ (f false).Q).submatrix r l + (Δ (f true).Q).submatrix r l := by
  intro f h r l Δ
  have hpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  exact differentiate_pair_rect h f hpair q l r

end SkewRestorationBash
