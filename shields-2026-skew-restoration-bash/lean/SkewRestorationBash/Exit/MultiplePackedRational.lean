/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedIdentity
import SkewRestorationBash.PhysicalRawShift
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The coarse-only quotient from rational grid unknowns

When the grid series of the two actual coframes and of the two native references are rational over
a subfield `F` fixed by the spectator derivation, the quotient of the products is again rational,
being a quotient of series over `F`.  So the series hypotheses of `packed_pair_identity_toeplitz`
follow from the rationality of the four grid series, which is the conclusion of
`Rational.grid_unknowns_rational` for each.

This is the sufficient case in which each coframe individually is coarse-only.  When only the product
is, the series hypotheses of `packed_pair_identity_toeplitz` are the statement to supply.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields

section Series

variable {K : Type*} [CommRing K]

theorem coeff_mk_mul (a b : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) =
      ∑ m ∈ Finset.range (n + 1), a m * b (n - m) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

/-- The series of a convolution is the product of the series, in the other order. -/
theorem mk_convCoeff (a b : ℕ → K) :
    PowerSeries.mk (convCoeff a b) = PowerSeries.mk b * PowerSeries.mk a := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_mk_mul, convCoeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_comm]

end Series

section Rational

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The series is rational over `F`. -/
def RatSeries (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K] (a : ℕ → K) : Prop :=
  ∀ k, ∃ f : F, a k = algebraMap F K f

theorem exists_rational_quotient (a a' b b' : ℕ → K)
    (ha : RatSeries F a) (ha' : RatSeries F a') (hb : RatSeries F b) (hb' : RatSeries F b')
    (hb0 : b 0 = 1) (hb0' : b' 0 = 1) :
    ∃ u : ℕ → K, RatSeries F u ∧
      PowerSeries.mk a * PowerSeries.mk a' =
        PowerSeries.mk b * PowerSeries.mk b' * PowerSeries.mk u := by
  choose fa hfa using ha
  choose fa' hfa' using ha'
  choose fb hfb using hb
  choose fb' hfb' using hb'
  let φ : PowerSeries F →+* PowerSeries K := PowerSeries.map (algebraMap F K)
  let A : PowerSeries F := PowerSeries.mk fa * PowerSeries.mk fa'
  let B : PowerSeries F := PowerSeries.mk fb * PowerSeries.mk fb'
  have hmk (x : ℕ → K) (fx : ℕ → F) (hx : ∀ k, x k = algebraMap F K (fx k)) :
      PowerSeries.mk x = φ (PowerSeries.mk fx) := by
    ext k; simp [φ, hx]
  have hB0 : PowerSeries.constantCoeff B ≠ 0 := by
    have h1 : fb 0 = 1 := by
      apply (algebraMap F K).injective
      rw [← hfb, hb0, map_one]
    have h2 : fb' 0 = 1 := by
      apply (algebraMap F K).injective
      rw [← hfb', hb0', map_one]
    simp [B, h1, h2]
  refine ⟨fun k => algebraMap F K (PowerSeries.coeff k (A * B⁻¹)), fun k => ⟨_, rfl⟩, ?_⟩
  have e1 : PowerSeries.mk a = φ (PowerSeries.mk fa) := hmk a fa hfa
  have e2 : PowerSeries.mk a' = φ (PowerSeries.mk fa') := hmk a' fa' hfa'
  have e3 : PowerSeries.mk b = φ (PowerSeries.mk fb) := hmk b fb hfb
  have e4 : PowerSeries.mk b' = φ (PowerSeries.mk fb') := hmk b' fb' hfb'
  have e5 : PowerSeries.mk (fun k => algebraMap F K (PowerSeries.coeff k (A * B⁻¹))) =
      φ (A * B⁻¹) := by
    ext k; simp only [PowerSeries.coeff_mk, φ, PowerSeries.coeff_map]
  rw [e1, e2, e3, e4, e5, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  have hBB : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B hB0
  calc A = A * (B * B⁻¹) := by rw [hBB, mul_one]
    _ = _ := by ring

variable {R : Type*} [CommSemiring R] [Algebra R K]

/-- **The packed probe identity from rational grid unknowns.**  Two actual coframes `γ ⋆ a`, `γ' ⋆ a'`
and two native references `γ ⋆ b`, `γ' ⋆ b'` with the same native generators and normalized grid
series, all four rational over a subfield `F` fixed by the spectator derivation: the paired
normalized action agrees on the derivative column. -/
theorem packed_pair_identity_of_rational (d : Derivation R K K)
    (hdF : ∀ f : F, d (algebraMap F K f) = 0) {n : ℕ}
    (γ γ' a a' b b' : ℕ → K) (ha0 : a 0 = 1) (ha0' : a' 0 = 1) (hb0 : b 0 = 1) (hb0' : b' 0 = 1)
    (ha : RatSeries F a) (ha' : RatSeries F a') (hb : RatSeries F b) (hb' : RatSeries F b')
    (G₁ G₂ G₁' G₂' : (Matrix (Fin n) (Fin n) K)ˣ)
    (hG₁ : (↑G₁ : Matrix (Fin n) (Fin n) K) = toeplitzLower (convCoeff γ a) n)
    (hG₂ : (↑G₂ : Matrix (Fin n) (Fin n) K) = toeplitzLower (convCoeff γ' a') n)
    (hG₁' : (↑G₁' : Matrix (Fin n) (Fin n) K) = toeplitzLower (convCoeff γ b) n)
    (hG₂' : (↑G₂' : Matrix (Fin n) (Fin n) K) = toeplitzLower (convCoeff γ' b') n)
    (h : ℕ → K) (P₁ P₂ P₁' P₂' : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : columnDerivative d e = 0)
    (hP₁ : matrixDerivative d P₁ = P₁ * matrixDerivative d (toeplitzLower h n) * P₁)
    (hP₂ : matrixDerivative d P₂ = P₂ * matrixDerivative d (toeplitzLower h n) * P₂)
    (hP₁' : matrixDerivative d P₁' = P₁' * matrixDerivative d (toeplitzLower h n) * P₁')
    (hP₂' : matrixDerivative d P₂' = P₂' * matrixDerivative d (toeplitzLower h n) * P₂')
    (hR₁ : (↑G₁ : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₁ (toeplitzLower h n) e)
    (hR₂ : (↑G₂ : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₂ (toeplitzLower h n) e)
    (hR₁' : (↑G₁' : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₁' (toeplitzLower h n) e)
    (hR₂' : (↑G₂' : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₂' (toeplitzLower h n) e) :
    (normalizedInverse G₁ P₁ + normalizedInverse G₂ P₂) *ᵥ
        (matrixDerivative d (toeplitzLower h n) *ᵥ e) =
      (normalizedInverse G₁' P₁' + normalizedInverse G₂' P₂') *ᵥ
        (matrixDerivative d (toeplitzLower h n) *ᵥ e) := by
  obtain ⟨u, hu, hmk⟩ := exists_rational_quotient a a' b b' ha ha' hb hb' hb0 hb0'
  have hu0 : u 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hmk
    simp only [map_mul] at this
    have e1 : PowerSeries.constantCoeff (PowerSeries.mk a) = a 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    have e2 : PowerSeries.constantCoeff (PowerSeries.mk a') = a' 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    have e3 : PowerSeries.constantCoeff (PowerSeries.mk b) = b 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    have e4 : PowerSeries.constantCoeff (PowerSeries.mk b') = b' 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    have e5 : PowerSeries.constantCoeff (PowerSeries.mk u) = u 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    rw [e1, e2, e3, e4, e5, ha0, ha0', hb0, hb0'] at this
    simpa using this.symm
  have hser : ∀ k < n, convCoeff (convCoeff γ a) (convCoeff γ' a') k =
      convCoeff (convCoeff (convCoeff γ b) (convCoeff γ' b')) u k := by
    intro k _
    have hs : PowerSeries.mk (convCoeff (convCoeff γ a) (convCoeff γ' a')) =
        PowerSeries.mk (convCoeff (convCoeff (convCoeff γ b) (convCoeff γ' b')) u) := by
      simp only [mk_convCoeff]
      linear_combination (PowerSeries.mk γ * PowerSeries.mk γ') * hmk
    have := congrArg (PowerSeries.coeff k) hs
    simpa only [PowerSeries.coeff_mk] using this
  have hukill : ∀ k < n, d (u k) = 0 := by
    intro k _
    obtain ⟨f, hf⟩ := hu k
    rw [hf]; exact hdF f
  exact packed_pair_identity_toeplitz d G₁ G₂ G₁' G₂' (toeplitzGaugeUnit n hu0) _ _ _ _ u
    hG₁ hG₂ hG₁' hG₂' rfl hser hukill h P₁ P₂ P₁' P₂' e he hP₁ hP₂ hP₁' hP₂' hR₁ hR₂ hR₁' hR₂'

end Rational

end SkewRestorationBash
