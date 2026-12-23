-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs7Degree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs7Degree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs7Degree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# From the compound identities to the raised current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` (`sec:comparison`), the
mixed upper: if the compound identities `k T_Q(E) - e T_Q(K_E) = c s` and
`k T_Q(U) - e T_Q(K_U) = c s` hold with a common nonzero `k` of ordinary degree at most the row
count, then `e` prime and `e ∤ k` give `e ∣ ΔT_Q`, and the degree and weight argument gives
`ΔT_Q = 0`.

* `eq_zero_of_dvd_degree`: `e ∣ T`, `T` of ordinary degree at most that of `e` and weight
  `|e| + Q` with `Q ≠ 0`, forces `T = 0`.
* `raisedTrace_eq_of_compound`: the equality of raised currents from the two compound identities.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing MvPolynomial Matrix

theorem eq_zero_of_dvd_degree (e T : Lambda) (he : e ≠ 0) (hdvd : e ∣ T)
    (hdeg : T.totalDegree ≤ e.totalDegree) {W Q : ℤ}
    (heW : IsWeightedHomogeneous zWeight e W) (hTW : IsWeightedHomogeneous zWeight T (W + Q))
    (hQ : Q ≠ 0) : T = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  by_contra hT
  have hq0 : q ≠ 0 := by rintro rfl; exact hT (mul_zero e)
  rw [totalDegree_mul_of_isDomain he hq0] at hdeg
  have hq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hW : IsWeightedHomogeneous zWeight (e * q) (W + 0) := by
    rw [hq]
    exact heW.mul (isWeightedHomogeneous_C zWeight _)
  exact hQ (by linarith [hW.inj_right hT hTW])

/-- **`ph:current` from the two compound identities.**  Two profiles of the same span and whole
function, a common nonzero `k` of ordinary degree at most the row count `n`, and the identities
`k T_Q(P) - e A = c`, `k T_Q(P') - e A' = c`, give `T_Q(P) = T_Q(P')` for `Q ≠ 0`. -/
theorem raisedTrace_eq_of_compound {n n' : ℕ} (P : Profile n) (P' : Profile n')
    (he : P.schur = P'.schur) (Q : ℤ) (hQ : Q ≠ 0) (k A A' c : Lambda) (hk : k ≠ 0)
    (hkdeg : k.totalDegree ≤ n) (h1 : k * raisedTrace P Q - P.schur * A = c)
    (h2 : k * raisedTrace P' Q - P'.schur * A' = c) :
    raisedTrace P Q = raisedTrace P' Q := by
  obtain rfl : n = n' := by
    have := congrArg MvPolynomial.totalDegree he
    rw [totalDegree_schur, totalDegree_schur] at this
    omega
  have hirr : Irreducible P.schur := barekatIrreducibility n P
  have hW : schurWeight P = schurWeight P' := by
    have h1 := isWeightedHomogeneous_schur_z P
    have h2 := isWeightedHomogeneous_schur_z P'
    rw [← he] at h2
    exact h1.inj_right hirr.ne_zero h2
  have hnd : ¬ P.schur ∣ k := by
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hk hq
    have := congrArg MvPolynomial.totalDegree hq
    rw [totalDegree_mul_of_isDomain hirr.ne_zero hq0, totalDegree_schur] at this
    omega
  have hrel : k * (raisedTrace P Q - raisedTrace P' Q) = P.schur * (A - A') := by
    rw [← he] at h2
    linear_combination h1 - h2
  have hdvd : P.schur ∣ raisedTrace P Q - raisedTrace P' Q :=
    (hirr.prime.dvd_or_dvd ⟨_, hrel⟩).resolve_left hnd
  have hT := (isWeightedHomogeneous_raisedTrace P Q).sub
    (hW ▸ isWeightedHomogeneous_raisedTrace P' Q)
  have h0 := eq_zero_of_dvd_degree P.schur _ hirr.ne_zero hdvd (by
      rw [totalDegree_schur]
      exact (totalDegree_sub _ _).trans (max_le (totalDegree_raisedTrace_le P Q)
        (totalDegree_raisedTrace_le P' Q)))
    (isWeightedHomogeneous_schur_z P) hT hQ
  exact sub_eq_zero.mp h0

end SkewRibbonRecognition.Comparison
