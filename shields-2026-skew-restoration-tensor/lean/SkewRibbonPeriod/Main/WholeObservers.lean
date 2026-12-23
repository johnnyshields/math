-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/WholeObservers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/WholeObservers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/WholeObservers.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct

/-!
# The whole observers as coefficients of `𝓗 R_S L_S`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:whole-observers`): with `m = N - q`,
`O_H = [z^m] 𝓗 R_S L_S` and `O_λ = [z^m] 𝓗 (m - λ - Θ_z)(R_S L_S)`, at the physical `h_0 = 1`.

* `der_srcF`: a derivation sending `h_k ↦ w_k h_{k-q}` for every `k` acts on the normalized
  function `f_S = h_N - w A_S⁻¹ b` by the four-term formula of the full gradient.
* `sum_coeff_srcR_srcL`: a weighted coefficient sum `∑_{d < K} F_d [z^d](R_S L_S)` with `F`
  vanishing from `K` on is the same four-term formula.
* `der_srcF_eq_read`: hence `D f_S = ∑_{d < K} w_{N-d} h_{N-q-d} [z^d](R_S L_S)`.
* `hall_srcF_read`, `clock_srcF_read`: the Hall reading `O_H` (`w ≡ 1`) and the clocked reading
  `O_λ` (`w_{N-d} = m - λ - d`); `WholeObserverZeros` turns a Hall or clocked zero of `s_S` into
  the vanishing of the corresponding reading.

**Differs from the paper's route.**  The paper collects the full gradient `eq:gradient-product` and
applies the derivation coefficientwise; here the derivation is applied once to the Schur complement
and the four terms are matched with the coefficients of `R_S L_S` directly.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Matrix Finset

section Observers

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **A shifting derivation on `f_S`.** -/
theorem der_srcF (hκ : (jtMatrix I C).det ≠ 0) {R : Type*} [CommSemiring R] [Algebra R LamK]
    (D : Derivation R LamK LamK) (q : ℤ)
    (w : ℤ → LamK) (hD : ∀ k, D (iota (hh k)) = w k * iota (hh (k - q))) :
    D (srcF I C N) = w N * iota (hh (N - q))
      - ∑ j, srcU I C j * (w (N - C j) * iota (hh (N - C j - q)))
      - ∑ i, srcV I C N i * (w (I i) * iota (hh (I i - q)))
      + ∑ i, ∑ j, srcV I C N i * srcU I C j * (w (I i - C j) * iota (hh (I i - C j - q))) := by
  have hM := srcMat_unit I C hκ
  unfold srcF
  refine (derivation_schur_complement D (srcMat I C) hM (srcW C N) (srcB I) (iota (hh N))).trans ?_
  rw [hD]
  have h1 : (fun i => D (srcW C N i)) ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ srcB I)
      = ∑ j, srcU I C j * (w (N - C j) * iota (hh (N - C j - q))) := by
    simp only [dotProduct, srcW, hD, srcU]
    exact sum_congr rfl fun j _ => by ring
  have h2 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (fun i => D (srcB I i)))
      = ∑ i, srcV I C N i * (w (I i) * iota (hh (I i - q))) := by
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct, srcB, hD, srcV]
  have h3 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (((srcMat I C).map fun x => D x) *ᵥ
      ((srcMat I C)⁻¹ *ᵥ srcB I)))
      = ∑ i, ∑ j, srcV I C N i * srcU I C j * (w (I i - C j) * iota (hh (I i - C j - q))) := by
    rw [Matrix.dotProduct_mulVec]
    change srcV I C N ⬝ᵥ (((srcMat I C).map fun x => D x) *ᵥ srcU I C) = _
    simp only [dotProduct, mulVec, Matrix.map_apply, srcMat, jtMatrix, Matrix.of_apply, hD,
      Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]

/-- The coefficient of `C a * X^e` read against a weight vanishing from `K` on. -/
theorem sum_mul_coeff_monomial (K : ℕ) (F : ℕ → LamK) (hF : ∀ d, K ≤ d → F d = 0)
    (a : LamK) (e : ℕ) :
    ∑ d ∈ range K, F d * (Polynomial.C a * Polynomial.X ^ e).coeff d = a * F e := by
  simp only [Polynomial.coeff_C_mul_X_pow, mul_ite, mul_zero]
  rw [sum_ite_eq' (range K) e]
  split_ifs with h
  · ring
  · rw [hF e (by simpa using h), mul_zero]

/-- **The weighted coefficient sum of `R_S L_S`.** -/
theorem sum_coeff_srcR_srcL (K : ℕ) (F : ℕ → LamK) (hF : ∀ d, K ≤ d → F d = 0) :
    ∑ d ∈ range K, F d * (srcR I C * srcL I C N).coeff d =
      F 0 - ∑ j, srcU I C j * F (C j).toNat - ∑ i, srcV I C N i * F (N - I i).toNat
        + ∑ i, ∑ j, srcV I C N i * srcU I C j * F ((C j).toNat + (N - I i).toNat) := by
  set U : Polynomial LamK :=
    ∑ j, Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat with hU
  set V : Polynomial LamK :=
    ∑ i, Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat with hV
  have hRL : srcR I C * srcL I C N = 1 - U - V + ∑ i, ∑ j,
      Polynomial.C (srcV I C N i * srcU I C j) *
        Polynomial.X ^ ((C j).toNat + (N - I i).toNat) := by
    have hUV : U * V = ∑ i, ∑ j, Polynomial.C (srcV I C N i * srcU I C j) *
        Polynomial.X ^ ((C j).toNat + (N - I i).toNat) := by
      rw [hU, hV, Finset.sum_mul_sum, Finset.sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Polynomial.C_mul, pow_add]; ring
    rw [← hUV, srcR, srcL]; ring
  have lin : ∀ P Q : Polynomial LamK, ∑ d ∈ range K, F d * (P + Q).coeff d =
      ∑ d ∈ range K, F d * P.coeff d + ∑ d ∈ range K, F d * Q.coeff d := fun P Q => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun d _ => by rw [Polynomial.coeff_add]; ring
  have linsub : ∀ P Q : Polynomial LamK, ∑ d ∈ range K, F d * (P - Q).coeff d =
      ∑ d ∈ range K, F d * P.coeff d - ∑ d ∈ range K, F d * Q.coeff d := fun P Q => by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun d _ => by rw [Polynomial.coeff_sub]; ring
  have linsum : ∀ {ι : Type} (s : Finset ι) (P : ι → Polynomial LamK),
      ∑ d ∈ range K, F d * (∑ x ∈ s, P x).coeff d =
        ∑ x ∈ s, ∑ d ∈ range K, F d * (P x).coeff d := fun s P => by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun d _ => by rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
  have h1 : ∑ d ∈ range K, F d * (1 : Polynomial LamK).coeff d = F 0 := by
    have := sum_mul_coeff_monomial K F hF 1 0
    rwa [map_one, pow_zero, one_mul, one_mul] at this
  rw [hRL, lin, linsub, linsub, h1, hU, hV, linsum, linsum, linsum]
  simp only [linsum, sum_mul_coeff_monomial K F hF]

/-- **`eq:whole-observers`, general form.**  A derivation `h_k ↦ w_k h_{k-q}` acts on `f_S` as the
reading `∑_{d < K} w_{N-d} h_{N-q-d} [z^d](R_S L_S)`, for any `K > N - q`. -/
theorem der_srcF_eq_read (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) {R : Type*} [CommSemiring R] [Algebra R LamK]
    (D : Derivation R LamK LamK) (q : ℤ)
    (w : ℤ → LamK) (hD : ∀ k, D (iota (hh k)) = w k * iota (hh (k - q))) (K : ℕ) (hK : N - q < K) :
    D (srcF I C N) = ∑ d ∈ range K,
      (w (N - d) * iota (hh (N - q - d))) * (srcR I C * srcL I C N).coeff d := by
  have hF : ∀ d : ℕ, K ≤ d → w (N - d) * iota (hh (N - q - d)) = 0 := fun d hd => by
    rw [hh_of_neg (by omega), map_zero, mul_zero]
  rw [sum_coeff_srcR_srcL I C N K _ hF, der_srcF I C N hκ D q w hD]
  simp only [Nat.cast_zero, sub_zero]
  have e1 : ∀ j, (((C j).toNat : ℕ) : ℤ) = C j := fun j => Int.toNat_of_nonneg (hC j)
  have e2 : ∀ i, (((N - I i).toNat : ℕ) : ℤ) = N - I i := fun i =>
    Int.toNat_of_nonneg (by linarith [hI i])
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
  · exact sum_congr rfl fun j _ => by rw [e1]; ring_nf
  · exact sum_congr rfl fun i _ => by rw [e2]; ring_nf
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      push_cast; rw [e1, e2]; ring_nf

end Observers

theorem fracDer_hall_iota_hh {q : ℕ} (hq : 0 < q) (k : ℤ) :
    fracDer (Response.hallDer q) (iota (hh k)) = 1 * iota (hh (k - q)) := by
  rw [fracDer_algebraMap, Response.hallDer_hh hq, one_mul]

theorem fracDer_clock_iota_hh {q : ℕ} (hq : 0 < q) (lam : ℚ) (k : ℤ) :
    fracDer (Response.clockDer q lam) (iota (hh k)) =
      (((k - q : ℤ) : LamK) - (lam : LamK)) * iota (hh (k - q)) := by
  have hs : ∀ y : Lambda, iota (lam • y) = (lam : LamK) * iota y := fun y => by
    rw [Algebra.smul_def, map_mul]; congr 1
    exact (IsScalarTower.algebraMap_apply ℚ Lambda LamK lam).symm.trans (eq_ratCast _ lam)
  rw [fracDer_algebraMap, Response.clockDer, Derivation.sub_apply, Derivation.smul_apply,
    Response.weightDer_hh hq,
    Response.hallDer_hh hq, map_sub, map_mul, map_intCast, hs, sub_mul]

section Observers2

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **`O_H` (`eq:whole-observers`).**  `δ_q f_S = ∑_{d < K} h_{N-q-d} [z^d](R_S L_S)`, the
coefficient of `z^{N-q}` in `𝓗 R_S L_S` at `h_0 = 1`. -/
theorem hall_srcF_read (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N)
    {q : ℕ} (hq : 0 < q) (K : ℕ) (hK : N - q < K) :
    fracDer (Response.hallDer q) (srcF I C N) = ∑ d ∈ range K,
      iota (hh (N - q - d)) * (srcR I C * srcL I C N).coeff d := by
  rw [der_srcF_eq_read I C N hκ hC hI (fracDer (Response.hallDer q)) q
    (fun _ => 1) (fracDer_hall_iota_hh hq) K hK]
  simp only [one_mul]

/-- **`O_λ` (`eq:whole-observers`).**  `𝔇_q(λ) f_S = ∑_{d < K} (m - λ - d) h_{m-d} [z^d](R_S L_S)`
with `m = N - q`, the coefficient of `z^m` in `𝓗 (m - λ - Θ_z)(R_S L_S)` at `h_0 = 1`. -/
theorem clock_srcF_read (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N)
    {q : ℕ} (hq : 0 < q) (lam : ℚ) (K : ℕ) (hK : N - q < K) :
    fracDer (Response.clockDer q lam) (srcF I C N) = ∑ d ∈ range K,
      ((((N - q : ℤ) : LamK) - (lam : LamK) - (d : LamK)) * iota (hh (N - q - d))) *
        (srcR I C * srcL I C N).coeff d := by
  rw [der_srcF_eq_read I C N hκ hC hI (fracDer (Response.clockDer q lam)) q _
    (fracDer_clock_iota_hh hq lam) K hK]
  refine sum_congr rfl fun d _ => ?_
  rw [show N - (d : ℤ) - q = N - q - d by ring]
  push_cast; ring

end Observers2

end SkewRibbonPeriod
