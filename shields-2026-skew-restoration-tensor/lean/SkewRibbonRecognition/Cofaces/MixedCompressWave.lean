-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCompressWave.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCompressWave.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCompressWave.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCompressReturned

/-!
# The mixed compression entry with one extra monomial beyond the source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-gradient` at a mixed finer
carrying a formal wave `ε z^{ℓw r + sw}` in the denominator: when the wave lies beyond the source
of the column record `k₀` (`M + τ' ≤ ℓw + k₀`), the keyed compression entry is the returned sum of
`mixedActualCompress_returned` plus `ε [u^{J + M + τ' - k₀ - ℓw}] Θ_{β'}`.

* `mixedActualCompress_wave`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] {k' : ℕ}

/-- **The mixed baseline, one entry, with one wave beyond the source.** -/
theorem mixedActualCompress_wave {m : Type*} [Fintype m] [DecidableEq m]
    (H G P : K⟦X⟧) (R : ℕ → K) (ε : K) (hGP : G * H = P) (M r v s t : ℕ)
    (ℓw sw : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hσB : B₀ σ ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (Q β τ β' τ' : ℕ) (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (M + τ) * r + s)
    (hβ' : β' < r) (hτ' : τ' ≤ 1) (hQβ' : Q + β' = (M + τ') * r + sw)
    (hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m) (hk : ky k₀ + 1 ≤ M)
    (hwave : M + τ' ≤ ℓw + ky k₀)
    (hcoarse : ∀ k, shiftCoeff (G + (clipSeries R M r s (ky k₀) +
        PowerSeries.C ε * PowerSeries.X ^ (ℓw * r + sw))) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N →
      coeff m' (G + (clipSeries R M r s (ky k₀) +
        PowerSeries.C ε * PowerSeries.X ^ (ℓw * r + sw))) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (P + (clipSeries R M r s (ky k₀) + PowerSeries.C ε * PowerSeries.X ^ (ℓw * r + sw)) * H)
        = 0)
    (hP : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = (∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          (if ky k₀ + ℓ ≤ jx j + (M + τ) then coeff (jx j + (M + τ) - (ky k₀ + ℓ))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0)) +
        ε * (if ky k₀ + ℓw ≤ jx j + (M + τ') then coeff (jx j + (M + τ') - (ky k₀ + ℓw))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ))
          else 0) := by
  classical
  have hjxM := hjx j
  rw [mixedActualCompress_record H G (clipSeries R M r s (ky k₀) +
    PowerSeries.C ε * PowerSeries.X ^ (ℓw * r + sw)) P hGP M r v t B₀ C₀ σ hσB hD
    jx ky hjx Q hinj k₀ hcoarse hY hnull j]
  have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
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
  simp only [hrowD, if_pos (hle _)]
  have hS : ∀ p : FixIdx M v B₀,
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
        (P + (clipSeries R M r s (ky k₀) + PowerSeries.C ε * PowerSeries.X ^ (ℓw * r + sw)) * H)
      = (∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (ℓ * r + s)) +
        ε * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (ℓw * r + sw) := by
    intro p
    rw [add_mul, map_add, map_add, hP p (hle p), zero_add, coeff_clipSeries_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rfl
  simp only [hS, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ' := Finset.mem_filter.mp hℓ
    have hinner := inner_sum_returned H M r v s B₀ C₀ σ hB Q β τ hβ hτ hQβ (ky k₀) ℓ (jx j)
      (by omega) hjxM hk hell0
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · have hinner := inner_sum_returned H M r v sw B₀ C₀ σ hB Q β' τ' hβ' hτ' hQβ' (ky k₀) ℓw
      (jx j) hwave hjxM hk hell0
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring


/-- **The mixed baseline, one entry, with a finite family of waves beyond the source.** -/
theorem mixedActualCompress_waves {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*}
    (W : Finset ι)
    (H G P : K⟦X⟧) (R : ℕ → K) (ε : ι → K) (hGP : G * H = P) (M r v s t : ℕ)
    (ℓw sw : ι → ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hσB : B₀ σ ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (Q β τ : ℕ) (β' τ' : ι → ℕ) (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (M + τ) * r + s)
    (hβ' : ∀ w, β' w < r) (hτ' : ∀ w, τ' w ≤ 1)
    (hQβ' : ∀ w, Q + β' w = (M + τ' w) * r + sw w)
    (hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m) (hk : ky k₀ + 1 ≤ M)
    (hwave : ∀ w ∈ W, M + τ' w ≤ ℓw w + ky k₀)
    (hcoarse : ∀ k, shiftCoeff (G + (clipSeries R M r s (ky k₀) +
        ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ (ℓw w * r + sw w))) (ky k₀ * r)
        (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N →
      coeff m' (G + (clipSeries R M r s (ky k₀) +
        ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ (ℓw w * r + sw w))) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (P + (clipSeries R M r s (ky k₀) +
          ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ (ℓw w * r + sw w)) * H) = 0)
    (hP : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = (∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          (if ky k₀ + ℓ ≤ jx j + (M + τ) then coeff (jx j + (M + τ) - (ky k₀ + ℓ))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0)) +
        ∑ w ∈ W, ε w * (if ky k₀ + ℓw w ≤ jx j + (M + τ' w) then
          coeff (jx j + (M + τ' w) - (ky k₀ + ℓw w))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
              (β' w : ℤ))
          else 0) := by
  classical
  have hjxM := hjx j
  rw [mixedActualCompress_record H G (clipSeries R M r s (ky k₀) +
    ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ (ℓw w * r + sw w)) P hGP M r v t B₀ C₀ σ hσB hD
    jx ky hjx Q hinj k₀ hcoarse hY hnull j]
  have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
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
  simp only [hrowD, if_pos (hle _)]
  have hS : ∀ p : FixIdx M v B₀,
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
        (P + (clipSeries R M r s (ky k₀) +
          ∑ w ∈ W, PowerSeries.C (ε w) * PowerSeries.X ^ (ℓw w * r + sw w)) * H)
      = (∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (ℓ * r + s)) +
        ∑ w ∈ W, ε w * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
          (ℓw w * r + sw w) := by
    intro p
    rw [add_mul, map_add, map_add, hP p (hle p), zero_add, coeff_clipSeries_mul, Finset.sum_mul,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rfl
  simp only [hS, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ' := Finset.mem_filter.mp hℓ
    have hinner := inner_sum_returned H M r v s B₀ C₀ σ hB Q β τ hβ hτ hQβ (ky k₀) ℓ (jx j)
      (by omega) hjxM hk hell0
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hinner := inner_sum_returned H M r v (sw w) B₀ C₀ σ hB Q (β' w) (τ' w) (hβ' w) (hτ' w)
      (hQβ' w) (ky k₀) (ℓw w) (jx j) (hwave w hw) hjxM hk hell0
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

end SkewRibbonRecognition
