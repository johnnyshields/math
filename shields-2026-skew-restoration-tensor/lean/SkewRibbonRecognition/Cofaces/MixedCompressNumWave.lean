-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCompressNumWave.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCompressNumWave.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCompressNumWave.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCompressWave

/-!
# The mixed compression entry with numerator waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` for an outside
input of numerator kind: the chart is `H = (P + ∑_w ε_w z^{e_w}) / G`.  The wave sits in the
numerator, so the clipped record `z^{k₀ r} (G + S)` is that of the no-wave chart, and the new
content of the keyed entry is the numerator read at the raised row: the row `(j, σ)` of the
inverse baseline against the positions `Q + x_p - k₀ r = e_w` hit by a wave.

* `mixedActualCompress_numwaves`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] {k' : ℕ}

/-- **The mixed baseline, one entry, with numerator waves.** -/
theorem mixedActualCompress_numwaves {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*}
    (W : Finset ι)
    (H G P : K⟦X⟧) (R : ℕ → K) (ε : ι → K) (e : ι → ℕ)
    (hGP : G * H = P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hσB : B₀ σ ≤ v)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (Q : ℕ)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff (G + clipSeries R M r s (ky k₀)) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N → coeff m' (G + clipSeries R M r s (ky k₀)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w
          + clipSeries R M r s (ky k₀) * H) = 0)
    (hP : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = (∑ p : FixIdx M v B₀,
          (actualFixed H M r v B₀ C₀)⁻¹
            ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσB⟩ p *
          (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
            coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
              (clipSeries R M r s (ky k₀) * H) else 0)) +
        ∑ w ∈ W, ε w * ∑ p : FixIdx M v B₀,
          (actualFixed H M r v B₀ C₀)⁻¹
            ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσB⟩ p *
          (if ky k₀ * r + e w = Q + (p.1.1.val * r + B₀ p.1.2) then 1 else 0) := by
  classical
  rw [mixedActualCompress_record H G (clipSeries R M r s (ky k₀))
    (P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w) hGP M r v t B₀ C₀ σ hσB hD
    jx ky hjx Q hinj k₀ hcoarse hY hnull j]
  set Dinv := fun p : FixIdx M v B₀ => (actualFixed H M r v B₀ C₀)⁻¹
            ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσB⟩ p with hDinv
  have key : ∀ p : FixIdx M v B₀, Dinv p *
      (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
        coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
          (P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w
            + clipSeries R M r s (ky k₀) * H) else 0)
      = Dinv p * (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
            coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
              (clipSeries R M r s (ky k₀) * H) else 0)
        + ∑ w ∈ W, ε w * (Dinv p *
          (if ky k₀ * r + e w = Q + (p.1.1.val * r + B₀ p.1.2) then 1 else 0)) := by
    intro p
    by_cases hle : ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2)
    · simp only [hle, if_true]
      rw [map_add, map_add, hP p hle, zero_add, map_sum, mul_add, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hh : Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r = e w
      · rw [if_pos hh, if_pos (by omega)]; ring
      · rw [if_neg hh, if_neg (by omega)]; ring
    · simp only [hle, if_false, mul_zero, zero_add]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [if_neg (by omega)]; ring
  refine (Finset.sum_congr rfl fun p _ => key p).trans ?_
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
set_option maxHeartbeats 1600000 in
/-- **The mixed baseline, one entry, with numerator waves, in terms of the returned residual.**
The clipped returned monomials read against `Θ_β`, plus for each wave the row `ℓ` of the inverse
fixed block read against the raised rows hit by the wave. -/
theorem mixedActualCompress_numwaves_theta {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*}
    (W : Finset ι)
    (H G P : K⟦X⟧) (R : ℕ → K) (ε : ι → K) (e : ι → ℕ)
    (hGP : G * H = P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hσB : B₀ σ ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (M + τ) * r + s)
    (hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m) (hk : ky k₀ + 1 ≤ M)
    (hcoarse : ∀ k, shiftCoeff (G + clipSeries R M r s (ky k₀)) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N → coeff m' (G + clipSeries R M r s (ky k₀)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (P + ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ e w
          + clipSeries R M r s (ky k₀) * H) = 0)
    (hP : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = (∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          (if ky k₀ + ℓ ≤ jx j + (M + τ) then coeff (jx j + (M + τ) - (ky k₀ + ℓ))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0)) +
        ∑ w ∈ W, ε w * ∑ p : FixIdx M v B₀,
          (if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
            (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2)
            else 0) *
          (if ky k₀ * r + e w = Q + (p.1.1.val * r + B₀ p.1.2) then 1 else 0) := by
  classical
  have hjxM := hjx j
  have h0 := mixedActualCompress_numwaves W H G P R ε e hGP M r v s t B₀ C₀ σ hσB hD jx ky hjx Q
    hinj k₀ hcoarse hY hnull hP j
  rw [h0]
  have hr0 : (0 : ℤ) < r := by
    have : 0 < r := by have := hB σ; omega
    exact_mod_cast this
  have hle : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) := by
    intro p
    have hQ' : (Q : ℤ) + β = ((M : ℤ) + τ) * r + s := by exact_mod_cast hQβ
    have hkr : ((ky k₀ : ℤ) + 1) * r ≤ M * r := by
      have : (ky k₀ : ℤ) + 1 ≤ M := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_right this hr0.le
    have h1 : ((ky k₀ : ℤ) * r) ≤ Q + ((p.1.1.val : ℤ) * r + B₀ p.1.2) := by
      have : (0 : ℤ) ≤ (p.1.1.val : ℤ) * r := by positivity
      have : (0 : ℤ) ≤ (B₀ p.1.2 : ℤ) := by positivity
      have : (0 : ℤ) ≤ (τ : ℤ) * r := by positivity
      have : (β : ℤ) < r := by exact_mod_cast hβ
      nlinarith
    exact_mod_cast h1
  have hrowD : ∀ p : FixIdx M v B₀,
      (actualFixed H M r v B₀ C₀)⁻¹
        ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩ p =
      if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
        (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0 := by
    intro p
    have h1 := mixed_rowRecord (K := K) H M r v B₀ C₀ σ hB hC hσ hlo hDu hD ⟨jx j, by omega⟩ p
    have h2 : (mixedCoarseRow (K := K) M v B₀ σ * (actualFixed H M r v B₀ C₀)⁻¹)
        ⟨jx j, by omega⟩ p = (actualFixed H M r v B₀ C₀)⁻¹
          ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩ p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩]
      · simp [mixedCoarseRow]
      · intro q _ hq
        simp only [mixedCoarseRow, Matrix.of_apply]
        rw [if_neg (fun h => hq (Subtype.ext h)), zero_mul]
      · simp
    rw [← h2, h1]
    simp only [Fin.le_def]
  simp only [hrowD, if_pos (hle _), coeff_clipSeries_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' := Finset.mem_filter.mp hℓ
  have hinner := inner_sum_returned H M r v s B₀ C₀ σ hB Q β τ hβ hτ hQβ (ky k₀) ℓ (jx j)
    (by omega) hjxM hk hell0
  rw [← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end SkewRibbonRecognition
