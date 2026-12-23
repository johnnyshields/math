/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.HalfSpanRecognition
import SkewRestorationBash.Exit.SingleFaithfulInj

/-!
# The head top-derivative, coframe cancellation and head recognition

Three steps of the proof of the faithful-residue theorem for positive heads.

* The response `Ψ_K(B) = (-1)^{r(K)} s_{K⋆B} / (κ_K s_B)` has top derivative
  `-∂_{h_v}s_B / s_B` in the raw `h_{q+v}`: the raw occurs once in `s_{K⋆B}`, with coefficient
  `(-1)^{r(K⋆B)-1} κ_{K⋆B}` and `κ_{K⋆B} = κ_K κ_B`.
* Equal products `R L_0 = R L_1` below `v` with `R(0) = 1` give equal coframes below `v`.
* Two heads of one span with equal wholes and equal coframes below the span are equal up to
  translation (the recognition of two coequal diagrams from half their coframe).
-/

namespace SkewRestorationBash

namespace Faithful

variable {F : Type*} [Field F]

/-- The sign and cancellation computation of the head top-derivative: with `r(K) = a + 1`,
`r(B) = b + 1`, the top coefficient of `s_{K⋆B}` is `(-1)^{a+b} κ_K κ_B`, and
`∂Ψ_K(B) = -((-1)^b κ_B) / s_B = -∂_{h_v}s_B / s_B`. -/
theorem head_top_derivative (a b : ℕ) (kK kB sB : F) (hk : kK ≠ 0) :
    (-1 : F) ^ (a + 1) * ((-1) ^ (a + b) * (kK * kB)) / (kK * sB) =
      -((-1) ^ b * kB / sB) := by
  have hsq : ((-1 : F) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hsign : (-1 : F) ^ (a + 1) * (-1) ^ (a + b) = -(-1) ^ b := by
    rw [pow_succ, pow_add]
    linear_combination (-(-1 : F) ^ b) * hsq
  calc (-1 : F) ^ (a + 1) * ((-1) ^ (a + b) * (kK * kB)) / (kK * sB)
      = ((-1 : F) ^ (a + 1) * (-1) ^ (a + b)) * (kK * kB) / (kK * sB) := by ring
    _ = (-(-1) ^ b) * (kK * kB) / (kK * sB) := by rw [hsign]
    _ = -((-1) ^ b * kB / sB) := by
      rw [show (-(-1 : F) ^ b) * (kK * kB) = kK * (-((-1) ^ b * kB)) by ring,
        mul_div_mul_left _ _ hk, neg_div]

/-- Cancelling a factor with constant term one from products agreeing below `v`. -/
theorem cancel_coframe {R A B : Polynomial F} (hR : R.coeff 0 = 1) (v : ℕ)
    (h : ∀ k < v, (R * A).coeff k = (R * B).coeff k) : ∀ k < v, A.coeff k = B.coeff k := by
  have hdvd : (Polynomial.X : Polynomial F) ^ v ∣ R * (A - B) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [mul_sub, Polynomial.coeff_sub, h k hk, sub_self]
  have hcop : IsCoprime ((Polynomial.X : Polynomial F) ^ v) R := by
    apply IsCoprime.pow_left
    refine ⟨-R.divX, 1, ?_⟩
    have := Polynomial.divX_mul_X_add R
    rw [hR] at this
    simp only [map_one] at this
    linear_combination (-1 : Polynomial F) * this
  have hd := hcop.dvd_of_dvd_mul_left hdvd
  intro k hk
  have := (Polynomial.X_pow_dvd_iff.mp hd) k hk
  rw [Polynomial.coeff_sub] at this
  exact sub_eq_zero.mp this

end Faithful

open SkewGluing SkewAreaInduction SkewRibbonPeriod in
/-- Two heads of one span `v` with equal wholes and equal right coframes below `v` are equal up to
translation (the recognition of coequal diagrams from half their coframe, with `m = v`). -/
theorem head_recognition {B₀ B₁ : Diagram} (h₀ : IsConnectedSkew B₀) (h₁ : IsConnectedSkew B₁)
    (hwhole : cellSchur B₀ = cellSchur B₁) {v : ℕ} (hspan : span B₀ ≤ v)
    (h : TruncEq v (cellPhysicalCoframe B₀) (cellPhysicalCoframe B₁)) :
    ∃ u, B₀ = translate u B₁ :=
  half_span_recognition h₀ h₁ hwhole (m := v) (by omega) h

end SkewRestorationBash
