-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalEffect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalEffect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalEffect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalElim

/-!
# The effect of the lawful substitution on the terminal readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two": under `H' = H + z^{r+β} Z(z^r) / g(z)` the series `T`, the scalar `τ` and the
constants stay fixed, every residual at a phase other than `β` is unchanged, and the residual at
phase `β` and delay `d` changes by the coefficient of `u^{d+1} Z / g_t`.

* `residual_delay`: the residual of the delayed Schur complement in terms of the undelayed one.
* `subst_effect`: the three consequences.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Effect

variable {K : Type*} [Field K] {q : ℕ}

theorem delay_entries (S0 : Matrix (Fin 2) (Fin 2) K⟦X⟧) (d : ℕ) (j : Fin 2) :
    (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) 0 j = S0 0 j ∧
    (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) 1 j = X ^ d * S0 1 j := by
  simp [Matrix.diagonal_mul]

/-- The residual of a delayed Schur complement, through the row-two combination `Δ = τ⁻¹ S₁₀ - S₁₁ T`
of the undelayed one. -/
theorem residual_delay (S0 : Matrix (Fin 2) (Fin 2) K⟦X⟧) (d M y : ℕ) (hτ : tauOf S0 ≠ 0) :
    residual (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) M y =
      coeff (M - y) (X ^ d * (C (tauOf S0) * (C (tauOf S0)⁻¹ * S0 1 0 - S0 1 1 * tOf S0)) +
        C (tauOf S0 * coeff 0 (X ^ d * S0 1 1)) * tOf S0) := by
  have h0 := delay_entries S0 d 0
  have h1 := delay_entries S0 d 1
  have hc : C (tauOf S0) * C (tauOf S0)⁻¹ = (1 : K⟦X⟧) := by
    rw [← map_mul, mul_inv_cancel₀ hτ, map_one]
  unfold residual
  have e1 : tauOf (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) = tauOf S0 := by
    unfold tauOf; rw [h0.1, h1.1]
  have e2 : tOf (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) = tOf S0 := by
    unfold tOf; rw [e1, h0.1, h1.1]
  rw [e1, e2, h0.2, h1.2]
  congr 1
  linear_combination (X ^ d * S0 1 0) * (-hc)

theorem tOf_delay (S0 : Matrix (Fin 2) (Fin 2) K⟦X⟧) (d : ℕ) :
    tOf (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) = tOf S0 ∧
      tauOf (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) = tauOf S0 := by
  have h0 := delay_entries S0 d 0
  have h1 := delay_entries S0 d 1
  have e1 : tauOf (Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * S0) = tauOf S0 := by
    unfold tauOf; rw [h0.1, h1.1]
  refine ⟨?_, e1⟩
  unfold tOf; rw [e1, h0.1, h1.1]

/-- The Schur complement of the fixed block, with natural-number phases. -/
noncomputable abbrev SchN (h : ℤ → K) (r : ℕ) (bph cph : Fin q → ℕ) (v t0 s0 β d : ℕ) :
    Matrix (Fin 2) (Fin 2) K⟦X⟧ :=
  elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ) (s0 : ℤ)
    (β : ℤ) d

/-- **The effect of the lawful substitution.** -/
theorem subst_effect {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (bph cph : Fin q → ℕ) (v t0 s0 : ℕ) (hbr : ∀ i, bph i < r) (hcr : ∀ i, cph i < r)
    (hvr : v < r) (ht0 : t0 < r) (hs0 : s0 < r) (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧)
    (hB : ∀ i, cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs
      ((bph i : ℕ) : ℤ) = 0)
    (hv0 : cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (v : ℤ) = 0)
    (hD : (constBlock h (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ))).det ≠ 0)
    (hGA : ∀ β' : ℕ, β' < r →
      coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ)
        (s0 : ℤ) (β' : ℤ) 0 0 1) ≠ 0 ∧
      coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ)
        (s0 : ℤ) (β' : ℤ) 0 0 0) ≠ 0)
    (hgt : constantCoeff gt ≠ 0) (hG0 : constantCoeff (Gz r hr cph t0 s0 gC gt gs) ≠ 0)
    {β : ℕ} (hβ : β < r) (hβB : (∀ i, bph i ≠ β) ∧ v ≠ β) (Z : K⟦X⟧) :
    ∃ h' : ℤ → K, (∀ m, m < 0 → h' m = 0) ∧ (∀ j : ℤ, j < (r : ℤ) → h' j = h j) ∧
      (∀ β' : ℕ, β' < r → ∀ d : ℕ,
        constMat (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) =
        constMat (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d)) ∧
      (∀ β' : ℕ, β' < r → ∀ d : ℕ,
        tOf (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) =
        tOf (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d)) ∧
      (∀ β' : ℕ, β' < r → β' ≠ β → ∀ d M y : ℕ,
        residual (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) M y =
        residual (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) M y) ∧
      (∀ d M y : ℕ,
        residual (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β : ℤ) d) M y =
        residual (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β : ℤ) d) M y + coeff (M - y) (X ^ (d + 1) * Z * gt⁻¹)) := by
  obtain ⟨h', hneg', hag, hrow⟩ := lawful_substitution hr h hneg cph t0 s0 gC gt gs hG0 hβ Z
  have hag' : ∀ j : ℤ, j < (r : ℤ) → h' j = h j := fun j hj => hag j (by omega)
  have hbI : ∀ i, ((bph i : ℕ) : ℤ) < r := fun i => by exact_mod_cast hbr i
  have hcI : ∀ i, (0 : ℤ) ≤ ((cph i : ℕ) : ℤ) := fun i => by positivity
  have hcb : constBlock h' (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) =
      constBlock h (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) := by
    ext i j
    simp only [constBlock, Matrix.of_apply]
    exact hag' _ (by have := hbI i; have := hcI j; omega)
  have hD' := hcb ▸ hD
  have hconst : ∀ β' : ℕ, β' < r → ∀ d : ℕ,
      constMat (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) =
        constMat (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) := fun β' hβ' d =>
    constMat_elimSchur_congr h h' (r : ℤ) _ _ (v : ℤ) (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d hag' hbI hcI
      (by exact_mod_cast hvr) (by exact_mod_cast hβ') (by positivity) (by positivity) hD
  have hcoef : ∀ β' : ℕ, β' < r → ∀ d : ℕ, ∀ i j,
      coeff 0 (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d i j) =
        coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d i j) := fun β' hβ' d i j => by
    have := congrFun (congrFun (hconst β' hβ' d) i) j
    simpa [constMat, coeff_zero_eq_constantCoeff] using this
  have hB' : ∀ i, cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs
      ((bph i : ℕ) : ℤ) = 0 := fun i => by
    rw [hrow (hbr i), hB i, if_neg (hβB.1 i), add_zero]
  have hv' : cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (v : ℤ) = 0 := by
    rw [hrow hvr, hv0, if_neg hβB.2, add_zero]
  have hgt' : gt ≠ 0 := fun h0 => hgt (by simp [h0])
  -- kernel facts at every phase
  have hCne : ∀ τ : K, τ ≠ 0 → (C τ : K⟦X⟧) ≠ 0 := fun τ hτ h0 =>
    hτ (by simpa using congrArg constantCoeff h0)
  have hker : ∀ β' : ℕ, β' < r →
      tOf (SchN h' r bph cph v t0 s0 β' 0) = tOf (SchN h r bph cph v t0 s0 β' 0) ∧
      tauOf (SchN h' r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 β' 0) ∧
      tauOf (SchN h r bph cph v t0 s0 β' 0) ≠ 0 ∧
      cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (β' : ℤ) =
        C (tauOf (SchN h r bph cph v t0 s0 β' 0)) * gt *
          (C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h r bph cph v t0 s0 β' 0 1 0 -
            SchN h r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0)) ∧
      cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (β' : ℤ) =
        C (tauOf (SchN h r bph cph v t0 s0 β' 0)) * gt *
          (C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h' r bph cph v t0 s0 β' 0 1 0 -
            SchN h' r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0)) := by
    intro β' hβ'
    have hG1 := (hGA β' hβ').1
    have hA1 := (hGA β' hβ').2
    have hk := cyclic_kernel h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
      (t0 : ℤ) (s0 : ℤ) (β' : ℤ) hD hG1 hA1 gC gt gs hB hv0
    have hG2 : coeff 0 (SchN h' r bph cph v t0 s0 β' 0 0 1) ≠ 0 := by
      rw [hcoef β' hβ' 0 0 1]; exact hG1
    have hA2 : coeff 0 (SchN h' r bph cph v t0 s0 β' 0 0 0) ≠ 0 := by
      rw [hcoef β' hβ' 0 0 0]; exact hA1
    have hk' := cyclic_kernel h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
      (t0 : ℤ) (s0 : ℤ) (β' : ℤ) hD' hG2 hA2 gC gt gs hB' hv'
    have hτe : tauOf (SchN h' r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 β' 0) := by
      unfold tauOf
      rw [hcoef β' hβ' 0 0 0, hcoef β' hβ' 0 0 1]
    have hτ : tauOf (SchN h r bph cph v t0 s0 β' 0) ≠ 0 := div_ne_zero hA1 hG1
    rw [hτe] at hk'
    have hT : tOf (SchN h' r bph cph v t0 s0 β' 0) = tOf (SchN h r bph cph v t0 s0 β' 0) := by
      have h3 : C (tauOf (SchN h r bph cph v t0 s0 β' 0)) *
          (tOf (SchN h' r bph cph v t0 s0 β' 0) - tOf (SchN h r bph cph v t0 s0 β' 0)) * gt = 0 := by
        linear_combination hk'.1 - hk.1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 (hCne _ hτ)
        · exact sub_eq_zero.mp h5
      · exact absurd h4 hgt'
    rw [hT] at hk'
    exact ⟨hT, hτe, hτ, hk.2, hk'.2⟩
  have e : ∀ (hh : ℤ → K) (β'' d : ℕ), SchN hh r bph cph v t0 s0 β'' d =
      Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * SchN hh r bph cph v t0 s0 β'' 0 :=
    fun hh β'' d => elimSchur_delay _ _ _ _ _ _ _ _ _
  have hcoefX : ∀ β' : ℕ, β' < r → ∀ d : ℕ,
      coeff 0 ((X : K⟦X⟧) ^ d * SchN h' r bph cph v t0 s0 β' 0 1 1) =
        coeff 0 ((X : K⟦X⟧) ^ d * SchN h r bph cph v t0 s0 β' 0 1 1) := fun β' hβ' d => by
    simp only [coeff_X_pow_mul']
    split_ifs with hd
    · rw [show 0 - d = 0 by omega]; exact hcoef β' hβ' 0 1 1
    · rfl
  have hres : ∀ β' : ℕ, β' < r → ∀ d M y : ℕ,
      residual (SchN h' r bph cph v t0 s0 β' d) M y =
        coeff (M - y) (X ^ d * (C (tauOf (SchN h r bph cph v t0 s0 β' 0)) *
          (C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h' r bph cph v t0 s0 β' 0 1 0 -
            SchN h' r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0))) +
          C (tauOf (SchN h r bph cph v t0 s0 β' 0) *
            coeff 0 (X ^ d * SchN h r bph cph v t0 s0 β' 0 1 1)) *
            tOf (SchN h r bph cph v t0 s0 β' 0)) := by
    intro β' hβ' d M y
    obtain ⟨hT, hτe, hτ, -, -⟩ := hker β' hβ'
    have hτ' : tauOf (SchN h' r bph cph v t0 s0 β' 0) ≠ 0 := by rw [hτe]; exact hτ
    rw [e h' β' d, residual_delay _ d M y hτ', hT, hτe, hcoefX β' hβ' d]
  refine ⟨h', hneg', hag', hconst, ?_, ?_, ?_⟩
  · intro β' hβ' d
    change tOf (SchN h' r bph cph v t0 s0 β' d) = tOf (SchN h r bph cph v t0 s0 β' d)
    rw [e h' β' d, e h β' d, (tOf_delay _ d).1, (tOf_delay _ d).1]
    exact (hker β' hβ').1
  · intro β' hβ' hne d M y
    change residual (SchN h' r bph cph v t0 s0 β' d) M y = residual (SchN h r bph cph v t0 s0 β' d) M y
    obtain ⟨hT, hτe, hτ, hk1, hk2⟩ := hker β' hβ'
    rw [hres β' hβ' d M y, e h β' d, residual_delay _ d M y hτ]
    have hΔ : C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h' r bph cph v t0 s0 β' 0 1 0 -
        SchN h' r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0) =
        C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h r bph cph v t0 s0 β' 0 1 0 -
        SchN h r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0) := by
      have := hrow (b := β') hβ'
      rw [if_neg hne, add_zero, hk2, hk1] at this
      exact mul_left_cancel₀ (mul_ne_zero (hCne _ hτ) hgt') this
    rw [hΔ]
  · intro d M y
    change residual (SchN h' r bph cph v t0 s0 β d) M y = residual (SchN h r bph cph v t0 s0 β d) M y +
      coeff (M - y) (X ^ (d + 1) * Z * gt⁻¹)
    obtain ⟨hT, hτe, hτ, hk1, hk2⟩ := hker β hβ
    rw [hres β hβ d M y, e h β d, residual_delay _ d M y hτ, ← map_add]
    congr 1
    have heq := hrow (b := β) hβ
    rw [if_pos rfl, hk2, hk1] at heq
    have hgg := PowerSeries.inv_mul_cancel gt hgt
    set Δ0 := C (tauOf (SchN h r bph cph v t0 s0 β 0))⁻¹ * SchN h r bph cph v t0 s0 β 0 1 0 -
      SchN h r bph cph v t0 s0 β 0 1 1 * tOf (SchN h r bph cph v t0 s0 β 0) with hΔ0
    set Δ1 := C (tauOf (SchN h r bph cph v t0 s0 β 0))⁻¹ * SchN h' r bph cph v t0 s0 β 0 1 0 -
      SchN h' r bph cph v t0 s0 β 0 1 1 * tOf (SchN h r bph cph v t0 s0 β 0) with hΔ1
    have key : C (tauOf (SchN h r bph cph v t0 s0 β 0)) * Δ1 =
        C (tauOf (SchN h r bph cph v t0 s0 β 0)) * Δ0 + X * Z * gt⁻¹ := by
      linear_combination gt⁻¹ * heq - (C (tauOf (SchN h r bph cph v t0 s0 β 0)) * (Δ1 - Δ0)) * hgg
    linear_combination (X ^ d) * key

end Effect

end SkewRibbonRecognition
