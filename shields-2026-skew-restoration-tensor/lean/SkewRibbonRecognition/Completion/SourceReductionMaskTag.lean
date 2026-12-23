-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskTag.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskTag.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskTag.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskSubst

/-!
# The compensated derivative of a substituted polynomial

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "A differentiated pivot loses `L_0 + 1` by `rt:principal-pivot-budget`."  For `p ∈ Λ` of
pivot weight at most `c`, the compensated derivative of its substitution splits by the chain rule
into the substituted direct derivative `dh n p` and the pivot terms
`∑_j (∂_{z_j} p)(q) · ∂_n q_j`.  If the pivot coordinates satisfy the tag bound
`∂_n q_j ≤ wPiv j - 2 L_0 - 2` and the direct derivative has weight at most `c'`, then
`∂_n (p(q))` has weight at most `max (c') (c - 2 L_0 - 2)` (`dD_substΨ_zdeg`): the pivot terms
always lose `L_0 + 1` in paper units, and only the direct derivative can keep more.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section tagSubst

theorem dD_substΨ_zdeg {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {M : ℕ}
    (n : ℕ+) (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ n) (L0 : ℤ)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqt : ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    {c c' : ℤ} {p : Lambda} (hp : ZDeg (pivW r v) c p) (hdp : ZDeg (pivW r v) c' (dh n p)) :
    ZDeg (wPiv (M := M)) (max c' (c - 2 * L0 - 2))
      (dD n (substΨ (fun j : Fin M => pivIdx r v j) q p)) := by
  classical
  unfold substΨ
  rw [dD_aeval, dD_coord _ n hnpiv]
  refine ZDeg.add (ZDeg.mono (le_max_left _ _) ?_) (ZDeg.sum _ _ fun j _ => ?_)
  · exact subst_zdeg hr hv0 hv q hqw hdp
  · refine ZDeg.mono (le_max_right _ _) ?_
    have h3 : ZDeg (wsig (fun j : Fin M => pivIdx r v j) wPiv) c p := by
      intro d hd
      have := hp d hd
      have hle := weight_mono (fun m => wsig_le_pivW hr hv0 hv (M := M) m) d
      have : (Finsupp.weight (wsig (fun j : Fin M => pivIdx r v j) wPiv) d : ℤ) ≤
          Finsupp.weight (pivW r v) d := by exact_mod_cast hle
      omega
    have h4 := ZDeg.pderiv (w := wPiv (M := M)) (coord_zdeg _ wPiv h3) j
    have h5 := ZDeg.aeval_gen h4 q hqw
    have h6 := h5.mul (hqt j)
    have e : c - (wPiv j : ℤ) + ((wPiv j : ℤ) - 2 * L0 - 2) = c - 2 * L0 - 2 := by ring
    rw [e] at h6
    exact h6

end tagSubst

end SkewRibbonRecognition
