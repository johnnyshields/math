/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyLogG.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.CopyLogSmall
import SkewRestorationClock.Windows.BordersLocality

/-!
# The motion of a border congruence

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): "Differentiate this congruence logarithmically with the positive
driver `z^p u` ...".

For two boards `L₁`, `L₂` of span `m` (padded inverses of selections of `M_𝓗`, `𝓗 = jtSeries`, with
the first column and the last row absent) whose products `G = U^* U` (`gOf`) have coefficients in
`Λ_{(f)}` and agree modulo `f` through degree `d ≤ m`, and a derivation `D` of `Frac Λ` local at `f` with `D f` small and
`D 𝓗 = 𝓗 φ` through degree `m - 1` (`IsVariation`), the sum of the forward and the turned projection
actions on the driver `φ`, `P_L φ + P_{L^*} φ`, agrees modulo `f` between the two boards through
degree `d` (`log_G_small`): `∂ log G = ∂ log U + ∂ log U^* = -(P φ + P^* φ)` (`eq:motion`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries
  SkewRestorationClock.Compensation

variable {f : Lambda} {m : ℕ}

theorem constantCoeff_gOf {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hl : Fin.last m ∉ I) : constantCoeff (gOf m jtSeries L) = 1 := by
  unfold gOf
  rw [map_mul, constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0),
    constantCoeff_unitU (antiT L) jtSeries (fun i => by
      rw [antiT_apply]; exact hL.col_eq_zero _ _ hl), one_mul]

/-- The logarithmic derivative of `G = U^* U` is the sum of those of `U` and `U^*`. -/
theorem log_gOf {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hl : Fin.last m ∉ I) (D : DerOn LambdaField) :
    (gOf m jtSeries L)⁻¹ * serD D (gOf m jtSeries L) =
      (unitU m L jtSeries)⁻¹ * serD D (unitU m L jtSeries) +
        (unitU m (antiT L) jtSeries)⁻¹ * serD D (unitU m (antiT L) jtSeries) := by
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU (antiT L) jtSeries (fun i => by
      rw [antiT_apply]; exact hL.col_eq_zero _ _ hl)]; exact one_ne_zero
  unfold gOf
  rw [serD_mul, PowerSeries.mul_inv_rev]
  have e1 := PowerSeries.mul_inv_cancel _ hU
  have e2 := PowerSeries.mul_inv_cancel _ hU'
  linear_combination ((unitU m (antiT L) jtSeries)⁻¹ * serD D (unitU m (antiT L) jtSeries)) * e1 +
    ((unitU m L jtSeries)⁻¹ * serD D (unitU m L jtSeries)) * e2

/-- **`∂ log G = -(P φ + P^* φ)`, congruence form.** -/
theorem log_G_small (hf : Prime f)
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (hL₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂)
    {d : ℕ} (hreg₁ : RegSer f d (gOf m jtSeries L₁))
    (hreg₂ : RegSer f d (gOf m jtSeries L₂))
    (hd : d ≤ m) (hG : SmallTo f d (gOf m jtSeries L₁ - gOf m jtSeries L₂))
    (D₀ : DerOn LambdaField) (hloc : LocDer f D₀)
    (hD : FSmall f (D₀ (algebraMap Lambda LambdaField f))) {φ : LambdaField⟦X⟧}
    (hvar : IsVariation D₀ m jtSeries φ) :
    ∀ k, k ≤ d → FSmall f (coeff k (projSeries m L₁ jtSeries φ + projSeries m (antiT L₁) jtSeries φ -
      (projSeries m L₂ jtSeries φ + projSeries m (antiT L₂) jtSeries φ))) := by
  intro k hk
  have hlog := log_deriv_small hf hreg₁ hreg₂ (constantCoeff_gOf hL₁ h0₁ hl₁)
    (constantCoeff_gOf hL₂ h0₂ hl₂) hG D₀ hloc hD k hk
  rw [map_sub, log_gOf hL₁ h0₁ hl₁, log_gOf hL₂ h0₂ hl₂] at hlog
  have hA : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))},
      IsPaddedInverse (mulMat m jtSeries) L C I → Fin.last m ∉ I → (0 : Fin (m + 1)) ∉ C →
      coeff k ((unitU m L jtSeries)⁻¹ * serD D₀ (unitU m L jtSeries) +
        (unitU m (antiT L) jtSeries)⁻¹ * serD D₀ (unitU m (antiT L) jtSeries)) =
      -(coeff k (projSeries m L jtSeries φ + projSeries m (antiT L) jtSeries φ)) := by
    intro L C I hL hl h0
    rw [map_add, map_add, coeff_log_unit D₀ hL hl hvar (by omega)]
    have hL' := isPaddedInverse_antiT hL
    have hl' : Fin.last m ∉ C.map Fin.revPerm.toEmbedding := by
      intro hm
      obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
      apply h0
      have : a = 0 := by
        have := congrArg Fin.rev hav
        simpa [Fin.revPerm] using this
      rwa [this] at ha
    rw [coeff_log_unit D₀ hL' hl' hvar (by omega)]
    ring
  rw [hA hL₁ hl₁ h0₁, hA hL₂ hl₂ h0₂] at hlog
  have := FSmall.neg hf hlog
  convert this using 1
  simp only [map_sub, map_add]
  ring

/-- **`gOf_small` for a local driver.**  Two boards of span `m` whose terminal Schur
complements differ by an element of `f Λ_{(f)}`, and a derivation `D` of `Frac Λ` local at `f` with `D f` small and
`D 𝓗 = 𝓗 φ` through degree `m`: `[z^m] (G · 𝓗 φ)` differs by an element of `f Λ_{(f)}` between the
two boards (`D χ = [z^m] (G · D 𝓗)`).  The monomial drivers `D = ∂_{h_k}` of `gOf_small` are the
case `φ = z^k / 𝓗` with `D f = 0` automatic for `k` above the letters of `f`. -/
theorem gOf_small_driver (hf : Prime f)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hχ : FSmall f (coeff m (valueV m LF jtSeries) - coeff m (valueV m LH jtSeries)))
    (D₀ : DerOn LambdaField) (hloc : LocDer f D₀)
    (hD : FSmall f (D₀ (algebraMap Lambda LambdaField f))) {φ : LambdaField⟦X⟧}
    (hvar : ∀ n, n ≤ m → coeff n (serD D₀ jtSeries) = coeff n (jtSeries * φ)) :
    FSmall f (coeff m (gOf m jtSeries LF * (jtSeries * φ)) -
      coeff m (gOf m jtSeries LH * (jtSeries * φ))) := by
  have h1 := derivation_chi_toeplitz D₀ hF
  have h2 := derivation_chi_toeplitz D₀ hH
  have e : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField},
      coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries * serD D₀ jtSeries) =
        coeff m (gOf m jtSeries L * (jtSeries * φ)) := fun {L} =>
    coeff_mul_congr_right (a := gOf m jtSeries L) hvar le_rfl
  rw [e] at h1 h2
  rw [← h1, ← h2, ← map_sub]
  exact FSmall.deriv_of_tangent hf hloc hD hχ

/-- `log_G_small` for `D₀ f = 0`. -/
theorem log_G_small_of_eq_zero (hf : Prime f)
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (hL₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂)
    {d : ℕ} (hreg₁ : RegSer f d (gOf m jtSeries L₁))
    (hreg₂ : RegSer f d (gOf m jtSeries L₂))
    (hd : d ≤ m) (hG : SmallTo f d (gOf m jtSeries L₁ - gOf m jtSeries L₂))
    (D₀ : DerOn LambdaField) (hloc : LocDer f D₀)
    (hD : D₀ (algebraMap Lambda LambdaField f) = 0) {φ : LambdaField⟦X⟧}
    (hvar : IsVariation D₀ m jtSeries φ) :
    ∀ k, k ≤ d → FSmall f (coeff k (projSeries m L₁ jtSeries φ + projSeries m (antiT L₁) jtSeries φ -
      (projSeries m L₂ jtSeries φ + projSeries m (antiT L₂) jtSeries φ))) :=
  log_G_small hf hL₁ hL₂ h0₁ h0₂ hl₁ hl₂ hreg₁ hreg₂ hd hG D₀ hloc
    (by rw [hD]; exact FSmall.zero hf) hvar

end SkewRestorationClock.Windows
