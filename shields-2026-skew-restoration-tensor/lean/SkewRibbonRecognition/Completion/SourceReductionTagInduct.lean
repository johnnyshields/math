-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagInduct.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagInduct.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagInduct.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagChain
import SkewRibbonRecognition.Completion.SourceReductionTopStruct
import SkewRibbonRecognition.Completion.SourceReductionBudgetEq

/-!
# The induction for the tag bound

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`, second bound): "In the compensated chain rule, the cofactor of an earlier
pivot `z_j` has degree at most `k - j`, while induction bounds `ż_j` by `j - L_0 - 1`.  Every summand
has degree at most `k - L_0 - 1`; division by `a_k` proves the second bound for every later pivot."
`dD_tag_bound` is this induction (doubled weights) for abstract probes `P_k = a_k z_k + R_k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing

section induct

variable {σ τ : Type*} {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']

/-- Substitution of coordinates of bounded weight into a polynomial with an integer bound. -/
theorem ZDeg.aeval_gen {w : σ → ℕ} {wτ : τ → ℕ} {c : ℤ} {p : MvPolynomial σ R}
    (hp : ZDeg w c p) (q : σ → MvPolynomial τ R') (hq : ∀ i, WDeg wτ (w i) (q i)) :
    ZDeg wτ c (MvPolynomial.aeval q p) := by
  by_cases hc : c < 0
  · have : p = 0 := by
      ext d
      by_contra h
      have := hp d (MvPolynomial.mem_support_iff.2 h)
      have : (0 : ℤ) ≤ (Finsupp.weight w d : ℤ) := by positivity
      omega
    rw [this, map_zero]; exact ZDeg.zero _
  · have hp' : WDeg w c.toNat p := fun d hd => by
      have := hp d hd; omega
    have := WDeg.aeval_alg hp' q hq
    intro d hd
    have := this d hd
    omega

theorem ZDeg.C_mul' {w : σ → ℕ} {c : ℤ} {p : MvPolynomial σ R} (a : R) (hp : ZDeg w c p) :
    ZDeg w c (MvPolynomial.C a * p) := by
  intro d hd
  apply hp
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; exact hd (by simp [h])

theorem pderiv_eq_zero_of_varsLt {M : ℕ} {K : Type*} [CommRing K] {k : ℕ} {R0 : MvPolynomial (Fin M) K}
    (h : VarsLt k R0) {j : Fin M} (hj : k ≤ (j : ℕ)) : MvPolynomial.pderiv j R0 = 0 := by
  classical
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases hs : R0.coeff (m + Finsupp.single j 1) = 0
  · simp [hs]
  · have := h _ (MvPolynomial.mem_support_iff.2 hs) j hj
    simp at this

end induct

section tagInduct

/-- **The induction of the second bound** (doubled weights, `wPiv k = 2 (k + 1)`).  The probes are
`P_k = a_k z_k + R_k`, with `R_k` involving only the earlier pivots; the coordinates `q` solve
`P_k(q) = A f_k`; the coefficient `A` is fixed by `∂_n`, the direct term `(∂_n P_k)(q)` has weight at
most `wPiv k - 2 L_0 - 2`.  Then so does `∂_n q_k`, for every `k`. -/
theorem dD_tag_bound {M : ℕ} (n : ℕ+) (L0 : ℤ)
    (P R : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (a : Fin M → FractionRing Lambda)
    (hane : ∀ k, a k ≠ 0)
    (hPR : ∀ k, P k = MvPolynomial.C (a k) * MvPolynomial.X k + R k)
    (hRv : ∀ k : Fin M, VarsLt (k : ℕ) (R k))
    (hRw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (R k))
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (A : FractionRing Lambda) (hA : dK n A = 0)
    (hqe : ∀ k, MvPolynomial.aeval q (P k) = MvPolynomial.C A * MvPolynomial.X k)
    (hT1 : ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2)
      (MvPolynomial.aeval q (dD n (P k)))) :
    ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)) := by
  classical
  have key : ∀ m : ℕ, ∀ k : Fin M, (k : ℕ) = m →
      ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      have e0 : dD n (MvPolynomial.aeval q (P k)) = 0 := by
        rw [hqe k, dD_mul, dD_C, dD_X, mul_zero, zero_add, hA]
        simp
      rw [dD_aeval] at e0
      have hpd : ∀ j : Fin M, MvPolynomial.pderiv j (P k) =
          (if j = k then MvPolynomial.C (a k) else 0) + MvPolynomial.pderiv j (R k) := by
        intro j
        rw [hPR k, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C]
        simp only [smul_eq_mul, Pi.single_apply, smul_zero, add_zero]
        by_cases hjk : j = k
        · simp [hjk]
        · have : ¬ k = j := fun h => hjk h.symm
          simp [hjk, this]
      have hfk : MvPolynomial.aeval q (MvPolynomial.pderiv k (P k)) * dD n (q k) =
          MvPolynomial.C (a k) * dD n (q k) := by
        rw [hpd k, pderiv_eq_zero_of_varsLt (hRv k) le_rfl]
        simp
      have hoth : ∀ j ∈ Finset.univ.erase k, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2)
          (MvPolynomial.aeval q (MvPolynomial.pderiv j (P k)) * dD n (q j)) := by
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
        rw [hpd j, if_neg hjk, zero_add]
        by_cases hlt : (j : ℕ) < k
        · have h1 := ZDeg.pderiv (w := wPiv (M := M)) (ZDeg.of_wdeg (hRw k)) j
          have h2 := ZDeg.aeval_gen h1 q hqw
          have h3 := ih j (by omega) j rfl
          have := h2.mul h3
          have e : (wPiv k : ℤ) - wPiv j + ((wPiv j : ℤ) - 2 * L0 - 2) = wPiv k - 2 * L0 - 2 := by
            ring
          rw [e] at this
          exact this
        · have hge : (k : ℕ) ≤ j := by
            have : (k : ℕ) ≠ j := fun h => hjk (Fin.ext h.symm)
            omega
          rw [pderiv_eq_zero_of_varsLt (hRv k) hge]
          simp only [map_zero, zero_mul]
          exact ZDeg.zero _
      have hsum : MvPolynomial.C (a k) * dD n (q k) =
          -(MvPolynomial.aeval q (dD n (P k)) +
            ∑ j ∈ Finset.univ.erase k,
              MvPolynomial.aeval q (MvPolynomial.pderiv j (P k)) * dD n (q j)) := by
        rw [← hfk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e0
        linear_combination e0
      have hz : ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2)
          (MvPolynomial.C (a k) * dD n (q k)) := by
        rw [hsum]
        exact ((hT1 k).add (ZDeg.sum _ _ hoth)).neg
      have hq : dD n (q k) = MvPolynomial.C ((a k)⁻¹) * (MvPolynomial.C (a k) * dD n (q k)) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hane k), map_one, one_mul]
      rw [hq]
      exact ZDeg.C_mul' _ hz
  exact fun k => key k k rfl

end tagInduct

end SkewRibbonRecognition
