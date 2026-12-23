-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaPulse

/-!
# The second variation of the mixed contact residual under two outside pulses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the genuine second
derivative at cutoffs `a = M - d`, `b = 1`"): the mixed contact residual `Θ_β = ℓ ℋ_{B₀ - β}`
varies under two high pulses, in succession, by `u^{c₀ + c₁}` times a series that does not depend
on the pulse counts `c₀, c₁`.

* `serDer_serDer_theta_abstract`: the variation in matrix form.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- Entrywise derivative of a vector. -/
def vmap (d : Derivation ℚ R R) (v : Fin k → R) : Fin k → R := fun i => d (v i)

theorem vmap_mulVec (d : Derivation ℚ R R) (A : Matrix (Fin k) (Fin k) R) (v : Fin k → R) :
    vmap d (A.mulVec v) = (A.map d).mulVec v + A.mulVec (vmap d v) := by
  funext i
  simp only [vmap, Pi.add_apply, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz,
    smul_eq_mul, Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem vmap_smul (d : Derivation ℚ R R) (c : R) (hc : d c = 0) (v : Fin k → R) :
    vmap d (c • v) = c • vmap d v := by
  funext i
  simp [vmap, Derivation.leibniz, hc]

theorem vmap_add (d : Derivation ℚ R R) (v w : Fin k → R) :
    vmap d (v + w) = vmap d v + vmap d w := by
  funext i; simp [vmap]

theorem vmap_sub (d : Derivation ℚ R R) (v w : Fin k → R) :
    vmap d (v - w) = vmap d v - vmap d w := by
  funext i; simp [vmap]

/-- **The second variation of a contact residual**, in matrix form. -/
theorem serDer_serDer_theta_abstract (d0 d1 : Derivation ℚ R R) (c0 c1 : ℕ) (X : R)
    (hX0 : d1 (X ^ c0) = 0) (hX1 : d1 (X ^ c1) = 0)
    (D E0 E1 E01 : Matrix (Fin k) (Fin k) R) (hD : IsUnit D.det)
    (ρ ρ0 ρ1 ρ01 : Fin k → R)
    (hE0 : D.map d0 = X ^ c0 • E0) (hE1 : D.map d1 = X ^ c1 • E1)
    (hE01 : E0.map d1 = X ^ c1 • E01)
    (hρ0 : vmap d0 ρ = X ^ c0 • ρ0) (hρ1 : vmap d1 ρ = X ^ c1 • ρ1)
    (hρ01 : vmap d1 ρ0 = X ^ c1 • ρ01) :
    vmap d1 (vmap d0 (D⁻¹.mulVec ρ)) = X ^ (c0 + c1) •
      (D⁻¹.mulVec ρ01 - (D⁻¹ * E1 * D⁻¹).mulVec ρ0
        + (D⁻¹ * E1 * D⁻¹ * E0 * D⁻¹).mulVec ρ - (D⁻¹ * E01 * D⁻¹).mulVec ρ
        + (D⁻¹ * E0 * D⁻¹ * E1 * D⁻¹).mulVec ρ - (D⁻¹ * E0 * D⁻¹).mulVec ρ1) := by
  have hinv0 : D⁻¹.map d0 = -(X ^ c0 • (D⁻¹ * E0 * D⁻¹)) := by
    have := derivation_inv d0 D hD
    simp only [derMatrix] at this
    rw [this, hE0]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hinv1 : D⁻¹.map d1 = -(X ^ c1 • (D⁻¹ * E1 * D⁻¹)) := by
    have := derivation_inv d1 D hD
    simp only [derMatrix] at this
    rw [this, hE1]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have h0 : vmap d0 (D⁻¹.mulVec ρ) = X ^ c0 • (D⁻¹.mulVec ρ0 - (D⁻¹ * E0 * D⁻¹).mulVec ρ) := by
    rw [vmap_mulVec, hinv0, hρ0]
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  rw [h0, vmap_smul d1 _ hX0, vmap_sub, vmap_mulVec, vmap_mulVec, hinv1, hρ01, hρ1]
  have hm : (D⁻¹ * E0 * D⁻¹).map d1
      = -(X ^ c1 • (D⁻¹ * E1 * D⁻¹)) * E0 * D⁻¹ + D⁻¹ * (X ^ c1 • E01) * D⁻¹
        + D⁻¹ * E0 * (-(X ^ c1 • (D⁻¹ * E1 * D⁻¹))) := by
    have := derMatrix_mul d1 (D⁻¹ * E0) D⁻¹
    have h2 := derMatrix_mul d1 D⁻¹ E0
    simp only [derMatrix] at this h2
    rw [this, h2, hinv1, hE01]
    simp [Matrix.add_mul]
  rw [hm]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, pow_add, mul_smul, smul_sub, smul_add, smul_neg, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_sub, Matrix.sub_mulVec]
  module

section Instance

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem serDer_X_pow_zero (d : Derivation ℚ K K) (q : ℕ) : serDer d ((X : K⟦X⟧) ^ q) = 0 := by
  ext n; rw [coeff_serDer, coeff_X_pow]; split_ifs <;> simp

/-- The pulse-count-independent factor of the second variation of `Θ_β`. -/
noncomputable def mixedThetaXi2 (h g0 g1 g01 : ℤ → K) (r : ℕ) (i0 i1 β : ℤ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) : K⟦X⟧ :=
  let D := fixedBlock h r B₀ C₀
  let E0 := fixedBlock g0 r B₀ (fun c' => C₀ c' + i0)
  let E1 := fixedBlock g1 r B₀ (fun c' => C₀ c' + i1)
  let E01 := fixedBlock g01 r B₀ (fun c' => C₀ c' + i0 + i1)
  let ρ := fun b => respSeries h r (B₀ b - β)
  let ρ0 := fun b => respSeries g0 r (B₀ b - (β + i0))
  let ρ1 := fun b => respSeries g1 r (B₀ b - (β + i1))
  let ρ01 := fun b => respSeries g01 r (B₀ b - (β + i0 + i1))
  (D⁻¹.mulVec ρ01 - (D⁻¹ * E1 * D⁻¹).mulVec ρ0
        + (D⁻¹ * E1 * D⁻¹ * E0 * D⁻¹).mulVec ρ - (D⁻¹ * E01 * D⁻¹).mulVec ρ
        + (D⁻¹ * E0 * D⁻¹ * E1 * D⁻¹).mulVec ρ - (D⁻¹ * E0 * D⁻¹).mulVec ρ1) σ

/-- **Two high pulses shift the second variation of `Θ_β` by `u^{c₀ + c₁}`.** -/
theorem serDer_serDer_mixedTheta_pulse (d0 d1 : Derivation ℚ K K) (h g0 g1 g01 : ℤ → K)
    (r c0 c1 : ℕ) (i0 i1 β : ℤ)
    (hg0 : ∀ m, m < 0 → g0 m = 0) (hg1 : ∀ m, m < 0 → g1 m = 0)
    (hg01 : ∀ m, m < 0 → g01 m = 0)
    (hd0 : ∀ m, d0 (h m) = g0 (m - ((c0 : ℤ) * r + i0)))
    (hd1 : ∀ m, d1 (h m) = g1 (m - ((c1 : ℤ) * r + i1)))
    (hd01 : ∀ m, d1 (g0 m) = g01 (m - ((c1 : ℤ) * r + i1)))
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hBC0 : ∀ b c', B₀ b - C₀ c' - i0 < r) (hBC1 : ∀ b c', B₀ b - C₀ c' - i1 < r)
    (hBC01 : ∀ b c', B₀ b - (C₀ c' + i0) - i1 < r)
    (hβ0 : ∀ b, B₀ b - β - i0 < r) (hβ1 : ∀ b, B₀ b - β - i1 < r)
    (hβ01 : ∀ b, B₀ b - (β + i0) - i1 < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    serDer d1 (serDer d0 (mixedTheta h r B₀ C₀ σ β))
      = (X : K⟦X⟧) ^ (c0 + c1) * mixedThetaXi2 h g0 g1 g01 r i0 i1 β B₀ C₀ σ := by
  have key := serDer_serDer_theta_abstract (serDer d0) (serDer d1) c0 c1 (X : K⟦X⟧)
    (serDer_X_pow_zero d1 c0) (serDer_X_pow_zero d1 c1)
    (fixedBlock h r B₀ C₀) (fixedBlock g0 r B₀ (fun c' => C₀ c' + i0))
    (fixedBlock g1 r B₀ (fun c' => C₀ c' + i1))
    (fixedBlock g01 r B₀ (fun c' => C₀ c' + i0 + i1)) hD
    (fun b => respSeries h r (B₀ b - β)) (fun b => respSeries g0 r (B₀ b - (β + i0)))
    (fun b => respSeries g1 r (B₀ b - (β + i1)))
    (fun b => respSeries g01 r (B₀ b - (β + i0 + i1)))
    (serDer_fixedBlock_pulse d0 h g0 r c0 i0 hg0 hd0 B₀ C₀ hBC0)
    (serDer_fixedBlock_pulse d1 h g1 r c1 i1 hg1 hd1 B₀ C₀ hBC1)
    (by
      have := serDer_fixedBlock_pulse d1 g0 g01 r c1 i1 hg01 hd01 B₀ (fun c' => C₀ c' + i0) hBC01
      exact this)
    (by
      funext b
      simp only [vmap, Pi.smul_apply, smul_eq_mul]
      rw [serDer_respSeries_pulse d0 h g0 r c0 i0 hg0 hd0 _ (hβ0 b),
        show B₀ b - β - i0 = B₀ b - (β + i0) by ring])
    (by
      funext b
      simp only [vmap, Pi.smul_apply, smul_eq_mul]
      rw [serDer_respSeries_pulse d1 h g1 r c1 i1 hg1 hd1 _ (hβ1 b),
        show B₀ b - β - i1 = B₀ b - (β + i1) by ring])
    (by
      funext b
      simp only [vmap, Pi.smul_apply, smul_eq_mul]
      rw [serDer_respSeries_pulse d1 g0 g01 r c1 i1 hg01 hd01 _ (hβ01 b),
        show B₀ b - (β + i0) - i1 = B₀ b - (β + i0 + i1) by ring])
  have hΘ : ∀ d : Derivation ℚ K K, mixedTheta h r B₀ C₀ σ β
      = ((fixedBlock h r B₀ C₀)⁻¹.mulVec (fun b => respSeries h r (B₀ b - β))) σ := by
    intro d
    simp only [mixedTheta, mixedEll, Matrix.mulVec, dotProduct]
  have := congrFun key σ
  simp only [vmap, Pi.smul_apply, smul_eq_mul] at this
  rw [hΘ d0]
  unfold mixedThetaXi2
  exact this

/-- **Two high waves shift the second variation of `Θ_β` by `u^{c₀ + c₁}`.** -/
theorem coeff_serDer_serDer_mixedTheta_wave (d0 d1 e0 e1 : Derivation ℚ K K)
    (h g0 g1 g01 : ℤ → K) (r c0 c1 : ℕ) (i0 i1 β : ℤ)
    (hg0 : ∀ m, m < 0 → g0 m = 0) (hg1 : ∀ m, m < 0 → g1 m = 0)
    (hg01 : ∀ m, m < 0 → g01 m = 0)
    (hd0 : ∀ m, d0 (h m) = g0 (m - ((c0 : ℤ) * r + i0)))
    (hd1 : ∀ m, d1 (h m) = g1 (m - ((c1 : ℤ) * r + i1)))
    (hd01 : ∀ m, d1 (g0 m) = g01 (m - ((c1 : ℤ) * r + i1)))
    (he0 : ∀ m, e0 (h m) = g0 (m - i0)) (he1 : ∀ m, e1 (h m) = g1 (m - i1))
    (he01 : ∀ m, e1 (g0 m) = g01 (m - i1))
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hBC0 : ∀ b c', B₀ b - C₀ c' - i0 < r) (hBC1 : ∀ b c', B₀ b - C₀ c' - i1 < r)
    (hBC01 : ∀ b c', B₀ b - (C₀ c' + i0) - i1 < r)
    (hβ0 : ∀ b, B₀ b - β - i0 < r) (hβ1 : ∀ b, B₀ b - β - i1 < r)
    (hβ01 : ∀ b, B₀ b - (β + i0) - i1 < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (n : ℕ) :
    d1 (d0 (coeff n (mixedTheta h r B₀ C₀ σ β)))
      = if c0 + c1 ≤ n then e1 (e0 (coeff (n - (c0 + c1)) (mixedTheta h r B₀ C₀ σ β))) else 0 := by
  have h1 := serDer_serDer_mixedTheta_pulse d0 d1 h g0 g1 g01 r c0 c1 i0 i1 β hg0 hg1 hg01 hd0
    hd1 hd01 B₀ C₀ σ hBC0 hBC1 hBC01 hβ0 hβ1 hβ01 hD
  have h2 := serDer_serDer_mixedTheta_pulse e0 e1 h g0 g1 g01 r 0 0 i0 i1 β hg0 hg1 hg01
    (fun m => by simpa using he0 m) (fun m => by simpa using he1 m)
    (fun m => by simpa using he01 m) B₀ C₀ σ hBC0 hBC1 hBC01 hβ0 hβ1 hβ01 hD
  have key : ∀ (a b : Derivation ℚ K K) (m : ℕ),
      b (a (coeff m (mixedTheta h r B₀ C₀ σ β)))
        = coeff m (serDer b (serDer a (mixedTheta h r B₀ C₀ σ β))) := fun a b m => by
    rw [coeff_serDer, coeff_serDer]
  rw [key, h1, coeff_X_pow_mul']
  split_ifs with hn
  · rw [key, h2, zero_add, pow_zero, one_mul]
  · rfl

end Instance

end SkewRibbonRecognition.Comparison
