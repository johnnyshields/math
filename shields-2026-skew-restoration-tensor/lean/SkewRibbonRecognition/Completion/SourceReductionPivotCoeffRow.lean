-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeffCore

/-!
# The native determinant omits the pivot letter

Formalizes the sentence of `shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`,
"Moving pivots and their weighted budget") that `D(det N_k) = 0` because the block-triangular
factorization `det N = B^{k+1} C^k` does not involve the letter `h_{rk+v}`: the marked minor `B`
uses only the letters `h_j`, `j ≤ v`, and the private minor `C` only `h_j`, `j ≤ r - 2`, while the
pivot letter has index `r k + v ≥ r` for `k ≥ 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-- A letter `h_n` of index above every entry difference does not occur in `jtDet hh S T`. -/
theorem dh_jtDet_zero (n : ℕ+) (S T : Finset ℤ) (h : ∀ b ∈ S, ∀ c ∈ T, b - c < n) :
    dh n (jtDet hh S T) = 0 := by
  by_cases hc : S.card = T.card
  · rw [jtDet_eq hh (k := S.card) rfl hc.symm]
    unfold jtDetK
    refine derivation_det_zero (dh n) _ ?_
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, dh_hh, Matrix.zero_apply]
    rw [if_neg]
    exact (h _ (S.orderEmbOfFin_mem rfl i) _ (T.orderEmbOfFin_mem hc.symm j)).ne
  · rw [jtDet, dif_neg hc, map_zero]

section rowDet

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)

include d in
/-- The native determinant at span `k` does not involve `h_n` once `n ≥ r` and `n > v`. -/
theorem dh_native_zero (n : ℕ+) (hn1 : (r : ℤ) ≤ n) (hn2 : v < (n : ℤ)) (k : ℕ) :
    dh n (jtDet hh (chainUnion (nativeBlock r Bp Bm) (2 * k + 1))
      (chainUnion (nativeBlock r Cp Cm) (2 * k + 1))) = 0 := by
  rw [det_native hh (fun m hm => hh_of_neg hm) d.hv d.hv0 d.hp d.hm d.hp' d.hm' d.hcp d.hcm k,
    (dh n).leibniz, (dh n).leibniz_pow, (dh n).leibniz_pow]
  rw [dh_jtDet_zero n Bp Cp, dh_jtDet_zero n Bm Cm]
  · simp
  · intro b hb c hc
    have := d.hm b hb; have := d.hm' c hc; have := d.hv0; omega
  · intro b hb c hc
    have := d.hp b hb; have := d.hp' c hc; omega

end rowDet

end SkewRibbonRecognition
