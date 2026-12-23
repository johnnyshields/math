-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLetters.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLetters.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLetters.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastSubst

/-!
# Letters with a prescribed normalized series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two", together with the legitimacy of the positive `T_n` as coordinates.

* `exists_letters`: from the annihilator of `exists_annihilator`, every series `T*` with constant
  term one and every `Z` give letters `h̃` agreeing with `h` below `r`, whose Schur complements
  have the same constants, with `tOf = T*` at every phase, and whose residuals are those of `h`
  except at the phase `β`, where the row-two series changes by `X Z`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Letters

variable {K : Type*} [Field K] {q : ℕ}

theorem exists_letters {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (bph cph : Fin q → ℕ) (v t0 s0 : ℕ) (hts : t0 < s0) (hbr : ∀ i, bph i < r)
    (hcr : ∀ i, cph i < r) (hvr : v < r) (ht0 : t0 < r) (hs0 : s0 < r)
    (hD : (constBlock h (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ))).det ≠ 0)
    (hGA : ∀ β' : ℕ, β' < r →
      coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ)
        (s0 : ℤ) (β' : ℤ) 0 0 1) ≠ 0 ∧
      coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ)
        (s0 : ℤ) (β' : ℤ) 0 0 0) ≠ 0)
    (hpiv : ∀ (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧), gt = 1 →
      (∀ i, cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs
        ((bph i : ℕ) : ℤ) = 0) →
      cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (v : ℤ) = 0 →
      constantCoeff (Gz r hr cph t0 s0 gC gt gs) ≠ 0)
    {β : ℕ} (hβ : β < r) (hβB : (∀ i, bph i ≠ β) ∧ v ≠ β) :
    ∃ Fs : ℕ → K⟦X⟧, ∀ (Tst : K⟦X⟧) (_ : coeff 0 Tst = 1) (Z : K⟦X⟧),
      ∃ h' : ℤ → K, (∀ m, m < 0 → h' m = 0) ∧ (∀ j : ℤ, j < (r : ℤ) → h' j = h j) ∧
        (∀ β' : ℕ, β' < r → ∀ d : ℕ,
          constMat (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
            (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) =
          constMat (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
            (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d)) ∧
        (∀ β' : ℕ, β' < r → ∀ d : ℕ,
          tOf (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
            (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) = Tst) ∧
        (∀ β' : ℕ, β' < r → ∀ d M y : ℕ,
          residual (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
            (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) M y =
          coeff (M - y) (X ^ d * (Fs β' + if β' = β then X * Z else 0) +
            C (tauOf (SchN h r bph cph v t0 s0 β' 0) *
              coeff 0 (X ^ d * SchN h r bph cph v t0 s0 β' 0 1 1)) * Tst)) := by
  classical
  have hbI : ∀ i, ((bph i : ℕ) : ℤ) < r := fun i => by exact_mod_cast hbr i
  have hcI : ∀ i, (0 : ℤ) ≤ ((cph i : ℕ) : ℤ) := fun i => by positivity
  have hCne : ∀ τ : K, τ ≠ 0 → (C τ : K⟦X⟧) ≠ 0 := fun τ hτ h0 =>
    hτ (by simpa using congrArg constantCoeff h0)
  obtain ⟨gC, gt, gs, hgt, hB, hv0⟩ := exists_annihilator h (r : ℤ)
    (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ) (t0 : ℤ) (s0 : ℤ) 0 hD
    (hGA 0 (by omega)).1 (hGA 0 (by omega)).2
  have hG0 := hpiv gC gt gs hgt hB hv0
  subst hgt
  have hker : ∀ β' : ℕ, β' < r →
      tOf (SchN h r bph cph v t0 s0 β' 0) = tOf (SchN h r bph cph v t0 s0 0 0) ∧
      tauOf (SchN h r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 0 0) ∧
      tauOf (SchN h r bph cph v t0 s0 β' 0) ≠ 0 ∧
      cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC 1 gs (β' : ℤ) =
        C (tauOf (SchN h r bph cph v t0 s0 β' 0)) * 1 *
          (C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h r bph cph v t0 s0 β' 0 1 0 -
            SchN h r bph cph v t0 s0 β' 0 1 1 * tOf (SchN h r bph cph v t0 s0 β' 0)) := by
    intro β' hβ'
    have k0 := cyclic_kernel h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
      (t0 : ℤ) (s0 : ℤ) (0 : ℤ) hD (hGA 0 (by omega)).1 (hGA 0 (by omega)).2 gC 1 gs hB hv0
    have k1 := cyclic_kernel h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
      (t0 : ℤ) (s0 : ℤ) (β' : ℤ) hD (hGA β' hβ').1 (hGA β' hβ').2 gC 1 gs hB hv0
    have hτ1 : tauOf (SchN h r bph cph v t0 s0 β' 0) ≠ 0 :=
      div_ne_zero (hGA β' hβ').2 (hGA β' hβ').1
    have hτ0 : tauOf (SchN h r bph cph v t0 s0 0 0) ≠ 0 :=
      div_ne_zero (hGA 0 (by omega)).2 (hGA 0 (by omega)).1
    have c1 := coeff_zero_tOf (SchN h r bph cph v t0 s0 β' 0) (hGA β' hβ').1 (hGA β' hβ').2
    have c0 := coeff_zero_tOf (SchN h r bph cph v t0 s0 0 0) (hGA 0 (by omega)).1
      (hGA 0 (by omega)).2
    have heq : C (tauOf (SchN h r bph cph v t0 s0 β' 0)) * tOf (SchN h r bph cph v t0 s0 β' 0) =
        C (tauOf (SchN h r bph cph v t0 s0 0 0)) * tOf (SchN h r bph cph v t0 s0 0 0) := by
      have := k1.1.symm.trans k0.1
      linear_combination -this
    have hτe : tauOf (SchN h r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 0 0) := by
      have := congrArg (coeff 0) heq
      simpa [coeff_zero_eq_constantCoeff, c1, c0] using this
    refine ⟨?_, hτe, hτ1, k1.2⟩
    rw [hτe] at heq
    exact mul_left_cancel₀ (hCne _ hτ0) heq
  refine ⟨fun β' => cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC 1 gs (β' : ℤ),
    fun Tst hT Z => ?_⟩
  set τ0 := tauOf (SchN h r bph cph v t0 s0 0 0) with hτ0def
  set T0 := tOf (SchN h r bph cph v t0 s0 0 0) with hT0def
  have hτ0 : τ0 ≠ 0 := div_ne_zero (hGA 0 (by omega)).2 (hGA 0 (by omega)).1
  have hc0 := coeff_zero_tOf (SchN h r bph cph v t0 s0 0 0) (hGA 0 (by omega)).1
    (hGA 0 (by omega)).2
  have hk0 := cyclic_kernel h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
    (t0 : ℤ) (s0 : ℤ) (0 : ℤ) hD (hGA 0 (by omega)).1 (hGA 0 (by omega)).2 gC 1 gs hB hv0
  have hgs : gs = -(C τ0 * T0) := by
    have := hk0.1
    rw [mul_one] at this
    exact this
  set gs' : K⟦X⟧ := -(C τ0 * Tst) with hgs'
  obtain ⟨w, hw⟩ : (X : K⟦X⟧) ∣ (Tst - T0) := by
    rw [PowerSeries.X_dvd_iff, ← coeff_zero_eq_constantCoeff, map_sub, hT, hc0, sub_self]
  have hdiff : gs - gs' = C τ0 * (X * w) := by
    rw [hgs']
    linear_combination hgs + C τ0 * hw
  have hW : Gz r hr cph t0 s0 gC 1 gs = Gz r hr cph t0 s0 gC 1 gs' +
      X ^ r * (X ^ s0 * expand r hr (C τ0 * w)) := by
    have : Gz r hr cph t0 s0 gC 1 gs - Gz r hr cph t0 s0 gC 1 gs' =
        X ^ s0 * expand r hr (gs - gs') := by
      unfold Gz; rw [map_sub]; ring
    rw [hdiff] at this
    simp only [map_mul, expand_X] at this ⊢
    linear_combination this
  have hG0' : constantCoeff (Gz r hr cph t0 s0 gC 1 gs') ≠ 0 := by
    have : constantCoeff (Gz r hr cph t0 s0 gC 1 gs) =
        constantCoeff (Gz r hr cph t0 s0 gC 1 gs') := by
      rw [hW, map_add, map_mul, map_pow, constantCoeff_X, zero_pow hr, zero_mul, add_zero]
    rw [← this]; exact hG0
  obtain ⟨h', hneg', hag, hrow⟩ := subst_general hr h hneg cph t0 s0 gC gC 1 gs 1 gs' hG0'
    (X ^ s0 * expand r hr (C τ0 * w)) hW hβ Z
  have hcb : constBlock h' (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) =
      constBlock h (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) := by
    ext i j
    simp only [constBlock, Matrix.of_apply]
    exact hag _ (by have := hbI i; have := hcI j; omega)
  have hD' := hcb ▸ hD
  have hconst : ∀ β' : ℕ, β' < r → ∀ d : ℕ,
      constMat (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) =
        constMat (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d) := fun β' hβ' d =>
    constMat_elimSchur_congr h h' (r : ℤ) _ _ (v : ℤ) (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d hag hbI hcI
      (by exact_mod_cast hvr) (by exact_mod_cast hβ') (by positivity) (by positivity) hD
  have hcoef : ∀ β' : ℕ, β' < r → ∀ d : ℕ, ∀ i j,
      coeff 0 (elimSchur h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d i j) =
        coeff 0 (elimSchur h (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
          (t0 : ℤ) (s0 : ℤ) (β' : ℤ) d i j) := fun β' hβ' d i j => by
    have := congrFun (congrFun (hconst β' hβ' d) i) j
    simpa [constMat, coeff_zero_eq_constantCoeff] using this
  have hB' : ∀ i, cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC 1 gs'
      ((bph i : ℕ) : ℤ) = 0 := fun i => by
    rw [hrow (hbr i), hB i, if_neg (hβB.1 i), add_zero]
  have hv' : cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC 1 gs' (v : ℤ) = 0 := by
    rw [hrow hvr, hv0, if_neg hβB.2, add_zero]
  have hker' : ∀ β' : ℕ, β' < r →
      tOf (SchN h' r bph cph v t0 s0 β' 0) = Tst ∧
      cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC 1 gs' (β' : ℤ) =
        C (tauOf (SchN h r bph cph v t0 s0 β' 0)) * 1 *
          (C (tauOf (SchN h r bph cph v t0 s0 β' 0))⁻¹ * SchN h' r bph cph v t0 s0 β' 0 1 0 -
            SchN h' r bph cph v t0 s0 β' 0 1 1 * Tst) := by
    intro β' hβ'
    have hG2 : coeff 0 (SchN h' r bph cph v t0 s0 β' 0 0 1) ≠ 0 := by
      rw [hcoef β' hβ' 0 0 1]; exact (hGA β' hβ').1
    have hA2 : coeff 0 (SchN h' r bph cph v t0 s0 β' 0 0 0) ≠ 0 := by
      rw [hcoef β' hβ' 0 0 0]; exact (hGA β' hβ').2
    have hk' := cyclic_kernel h' (r : ℤ) (fun i => (bph i : ℤ)) (fun j => (cph j : ℤ)) (v : ℤ)
      (t0 : ℤ) (s0 : ℤ) (β' : ℤ) hD' hG2 hA2 gC 1 gs' hB' hv'
    obtain ⟨hT1, hτe, hτ1, -⟩ := hker β' hβ'
    have hτe' : tauOf (SchN h' r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 β' 0) := by
      unfold tauOf
      rw [hcoef β' hβ' 0 0 0, hcoef β' hβ' 0 0 1]
    rw [hτe'] at hk'
    have hTe : tOf (SchN h' r bph cph v t0 s0 β' 0) = Tst := by
      have h3 : C (tauOf (SchN h r bph cph v t0 s0 β' 0)) *
          (tOf (SchN h' r bph cph v t0 s0 β' 0) - Tst) = 0 := by
        have := hk'.1
        rw [mul_one, hτe] at this
        rw [hτe]
        linear_combination this - hgs'
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (hCne _ hτ1)
      · exact sub_eq_zero.mp h4
    rw [hTe] at hk'
    exact ⟨hTe, hk'.2⟩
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
  refine ⟨h', hneg', hag, hconst, ?_, ?_⟩
  · intro β' hβ' d
    change tOf (SchN h' r bph cph v t0 s0 β' d) = Tst
    rw [e h' β' d, (tOf_delay _ d).1]
    exact (hker' β' hβ').1
  · intro β' hβ' d M y
    change residual (SchN h' r bph cph v t0 s0 β' d) M y = _
    obtain ⟨hT1, hτe, hτ1, -⟩ := hker β' hβ'
    obtain ⟨hTe, hk2⟩ := hker' β' hβ'
    have hτ' : tauOf (SchN h' r bph cph v t0 s0 β' 0) ≠ 0 := by
      have : tauOf (SchN h' r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 β' 0) := by
        unfold tauOf
        rw [hcoef β' hβ' 0 0 0, hcoef β' hβ' 0 0 1]
      rw [this]; exact hτ1
    have hτe' : tauOf (SchN h' r bph cph v t0 s0 β' 0) = tauOf (SchN h r bph cph v t0 s0 β' 0) := by
      unfold tauOf
      rw [hcoef β' hβ' 0 0 0, hcoef β' hβ' 0 0 1]
    rw [e h' β' d, residual_delay _ d M y hτ', hTe, hτe', hcoefX β' hβ' d]
    congr 1
    have := hrow (b := β') hβ'
    rw [hk2, mul_one] at this
    beta_reduce
    rw [this]

end Letters

end SkewRibbonRecognition
