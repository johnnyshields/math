-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskTag
import SkewRibbonRecognition.Completion.SourceReductionBudgetEq

/-!
# The leading form of the compensated derivative of a substituted polynomial

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "A differentiated pivot loses `L_0 + 1` ...  Only direct restoration of `t_*` can reach
weight `q + d`."  For `p ∈ Λ` of pivot weight at most `c`, the compensated derivative of its
substitution is the substitution of the direct derivative plus the pivot terms
(`dD_substΨ_split`), and the pivot terms have weight at most `c - 2 L_0 - 2`
(`pivotTerms_zdeg`).  The part of weight `K₀ = c - 2 L_0` of the compensated derivative is therefore
the evaluation at the leading coordinates `qTop` of the part of weight `K₀` of the direct derivative
(`ztop_dD_substΨ`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section tagtop

variable {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {M : ℕ}

/-- The chain rule for a substitution, with the direct term and the pivot terms. -/
theorem dD_substΨ_split (n : ℕ+) (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ n)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (p : Lambda) :
    dD n (substΨ (fun j : Fin M => pivIdx r v j) q p) =
      substΨ (fun j : Fin M => pivIdx r v j) q (dh n p) +
        ∑ j, MvPolynomial.aeval q
          (MvPolynomial.pderiv j (coord (fun j : Fin M => pivIdx r v j) p)) * dD n (q j) := by
  unfold substΨ
  rw [dD_aeval, dD_coord _ n hnpiv]

include hr hv0 hv in
/-- **The pivot terms of the compensated derivative lose `2 L_0 + 2`.** -/
theorem pivotTerms_zdeg (n : ℕ+) (L0 : ℤ)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqt : ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    {c : ℤ} {p : Lambda} (hp : ZDeg (pivW r v) c p) :
    ZDeg (wPiv (M := M)) (c - 2 * L0 - 2)
      (∑ j, MvPolynomial.aeval q
          (MvPolynomial.pderiv j (coord (fun j : Fin M => pivIdx r v j) p)) * dD n (q j)) := by
  refine ZDeg.sum _ _ fun j _ => ?_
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

include hr hv0 hv in
/-- **The leading form of the compensated derivative of a substituted polynomial.** -/
theorem ztop_dD_substΨ (n : ℕ+) (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ n) (L0 : ℤ)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqt : ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    {c : ℤ} {p : Lambda} (hp : ZDeg (pivW r v) c p) (K0 : ℕ) (hK : (K0 : ℤ) = c - 2 * L0)
    (hdp : ZDeg (pivW r v) (K0 : ℤ) (dh n p)) :
    ztop (wPiv (M := M)) (K0 : ℤ) (dD n (substΨ (fun j : Fin M => pivIdx r v j) q p)) =
      MvPolynomial.aeval (qTop (r := r) (v := v) q) (ztop (pivW r v) (K0 : ℤ) (dh n p)) := by
  rw [dD_substΨ_split n hnpiv q p, ztop_add,
    ztop_eq_zero_of_zdeg_lt (pivotTerms_zdeg hr hv0 hv n L0 q hqw hqt hp) (by omega), add_zero]
  have hcoord : MvPolynomial.aeval q (coord (fun j : Fin M => pivIdx r v j) (dh n p)) =
      MvPolynomial.aeval (qSub (r := r) (v := v) q) (dh n p) := by
    have : ((MvPolynomial.aeval q).restrictScalars ℚ).comp
        (coord (fun j : Fin M => pivIdx r v j)) =
        MvPolynomial.aeval (qSub (r := r) (v := v) q) := by
      apply MvPolynomial.algHom_ext
      intro m
      simp [coord, qSub]
    exact congrArg (fun f => f (dh n p)) this
  have hW : WDeg (pivW r v) K0 (dh n p) := by
    intro d hd
    have := hdp d hd
    exact_mod_cast this
  unfold substΨ
  rw [hcoord]
  exact ztop_aeval_alg hW (qSub (r := r) (v := v) q) (qSub_wdeg hr hv0 hv q hqw)

end tagtop

end SkewRibbonRecognition
