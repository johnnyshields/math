/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateFourier.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Fourier modes for periodic lists, and the leading-order argument

A convolution of a finite list of scalars with lists of period `n` that vanishes through a bound
vanishes term by term, "by the order of the scalar and of the vector": project onto each character
of `ℤ/n` over the algebraic closure of the field, so the shifts act by scalars, and compare leading
orders.

* `fourier_zero`: a periodic list with zero transform at every `n`-th root of unity is zero.
* `conv_zero`: a finite convolution, vanishing through `N`, vanishes term by term through `N`.
* `fourier_conv`: the same for scalars `λ_κ` against the increments `W_v(y) - W_v(y + κ)` of periodic
  lists `W_v` (the shift by `κ` acts by the character).

Sorry-free; no dependence on the rest of the development.
-/

namespace SkewRestorationClock.Domino

open Finset Matrix

section Core

variable {E : Type*} [Field E]

theorem sum_shift_one {x : E} {n : ℕ} (hx : x ^ n = 1) (D : ℕ → E) (hD : ∀ y, D (y + n) = D y) :
    x * ∑ y ∈ range n, x ^ y * D (y + 1) = ∑ y ∈ range n, x ^ y * D y := by
  have h1 : ∑ y ∈ range (n + 1), x ^ y * D y =
      ∑ y ∈ range n, x ^ (y + 1) * D (y + 1) + x ^ 0 * D 0 := Finset.sum_range_succ' _ _
  have hDn : D n = D 0 := by simpa using hD 0
  rw [Finset.sum_range_succ, hx, hDn, one_mul, pow_zero, one_mul] at h1
  have h2 : x * ∑ y ∈ range n, x ^ y * D (y + 1) = ∑ y ∈ range n, x ^ (y + 1) * D (y + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  linear_combination -h1

theorem sum_shift {x : E} {n : ℕ} (hx : x ^ n = 1) (D : ℕ → E) (hD : ∀ y, D (y + n) = D y)
    (κ : ℕ) : x ^ κ * ∑ y ∈ range n, x ^ y * D (y + κ) = ∑ y ∈ range n, x ^ y * D y := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    have hD' : ∀ y, (fun y => D (y + κ)) (y + n) = (fun y => D (y + κ)) y := fun y => by
      simp only []
      rw [show y + n + κ = (y + κ) + n by ring, hD]
    have h1 := sum_shift_one hx (fun y => D (y + κ)) hD'
    have e : ∀ y, y + (κ + 1) = y + 1 + κ := fun y => by ring
    simp only [e]
    calc x ^ (κ + 1) * ∑ y ∈ range n, x ^ y * D (y + 1 + κ)
        = x ^ κ * (x * ∑ y ∈ range n, x ^ y * D (y + 1 + κ)) := by ring
      _ = x ^ κ * ∑ y ∈ range n, x ^ y * D (y + κ) := by rw [h1]
      _ = _ := ih

theorem periodic_mod {n : ℕ} (D : ℕ → E) (hD : ∀ y, D (y + n) = D y) (y : ℕ) : D y = D (y % n) := by
  have h : ∀ q r : ℕ, D (r + n * q) = D r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + n * (q + 1) = (r + n * q) + n by ring, hD, ih]
  conv_lhs => rw [← Nat.mod_add_div y n, h]

theorem fourier_zero {n : ℕ} (hn : 0 < n) {ζ : E} (hζ : IsPrimitiveRoot ζ n) (D : ℕ → E)
    (hD : ∀ y, D (y + n) = D y) (h : ∀ a < n, ∑ y ∈ range n, (ζ ^ a) ^ y * D y = 0) :
    ∀ y, D y = 0 := by
  have hdet : (Matrix.vandermonde (fun a : Fin n => ζ ^ (a : ℕ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
  have hv : (Matrix.vandermonde (fun a : Fin n => ζ ^ (a : ℕ))) *ᵥ (fun y : Fin n => D y) = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    rw [Fin.sum_univ_eq_sum_range (fun y => (ζ ^ (a : ℕ)) ^ y * D y) n]
    exact h a a.2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  intro y
  rw [periodic_mod D hD y]
  exact congrFun h0 ⟨y % n, Nat.mod_lt _ hn⟩

/-- **Leading orders**: a finite convolution vanishing through `N` vanishes term by term through `N`. -/
theorem conv_zero (A : ℕ → E) (B : ℤ → E) (Kmax : ℕ) (hA : ∀ κ, Kmax < κ → A κ = 0)
    (hB : ∃ vmin : ℤ, ∀ v < vmin, B v = 0) (N : ℤ)
    (h : ∀ K : ℤ, K ≤ N → ∑ κ ∈ range (Kmax + 1), A κ * B (K - κ) = 0) :
    ∀ (κ : ℕ) (v : ℤ), (κ : ℤ) + v ≤ N → A κ * B v = 0 := by
  classical
  intro κ v hκv
  by_contra hne
  have hAκ : A κ ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hBv : B v ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have hex : ∃ κ0, A κ0 ≠ 0 := ⟨κ, hAκ⟩
  set κ0 := Nat.find hex with hκ0
  have hκ0A : A κ0 ≠ 0 := Nat.find_spec hex
  have hκ0le : κ0 ≤ κ := Nat.find_min' hex hAκ
  have hκ0lt : ∀ κ' < κ0, A κ' = 0 := fun κ' h => by
    have := Nat.find_min hex h
    simpa using this
  have hκ0K : κ0 ≤ Kmax := by
    by_contra hc
    push Not at hc
    exact hκ0A (hA κ0 hc)
  obtain ⟨vmin, hvmin⟩ := hB
  obtain ⟨v0, hv0B, hv0le⟩ := Int.exists_least_of_bdd
    (P := fun z => B z ≠ 0) ⟨vmin, fun z hz => by
      by_contra hc
      push Not at hc
      exact hz (hvmin z hc)⟩ ⟨v, hBv⟩
  have hv0v : v0 ≤ v := hv0le v hBv
  have hK := h ((κ0 : ℤ) + v0) (by omega)
  rw [Finset.sum_eq_single κ0] at hK
  · rw [show (κ0 : ℤ) + v0 - κ0 = v0 by ring] at hK
    exact mul_ne_zero hκ0A hv0B hK
  · intro κ' hκ' hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [hκ0lt κ' hlt, zero_mul]
    · have : B ((κ0 : ℤ) + v0 - κ') = 0 := by
        by_contra hc
        have := hv0le _ hc
        omega
      rw [this, mul_zero]
  · intro hn
    exact absurd (Finset.mem_range.2 (by omega)) hn

end Core

section Main

variable {F : Type*} [Field F] [CharZero F]

/-- **Scalars against increments of periodic lists.**  Let `λ_κ` (zero beyond `Kmax`) be scalars and
`W_v` lists of period `n` (zero for `v` below some `vmin`).  If for every `K ≤ N` and every `y`
`∑_κ λ_κ (W_{K-κ}(y) - W_{K-κ}(y + κ)) = 0`, then `λ_κ (W_v(y) - W_v(y + κ)) = 0` for every
`κ + v ≤ N`. -/
theorem fourier_conv {n : ℕ} (hn : 0 < n) (N : ℤ) (Kmax : ℕ) (lam : ℕ → F)
    (hlam : ∀ κ, Kmax < κ → lam κ = 0) (W : ℤ → ℕ → F) (hper : ∀ v y, W v (y + n) = W v y)
    (hvmin : ∃ vmin : ℤ, ∀ v < vmin, ∀ y, W v y = 0)
    (heq : ∀ K : ℤ, K ≤ N → ∀ y, ∑ κ ∈ range (Kmax + 1),
      lam κ * (W (K - κ) y - W (K - κ) (y + κ)) = 0) :
    ∀ (κ : ℕ) (v : ℤ), (κ : ℤ) + v ≤ N → ∀ y, lam κ * (W v y - W v (y + κ)) = 0 := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
  set φ := algebraMap F (AlgebraicClosure F) with hφ
  have hφinj : Function.Injective φ := (algebraMap F (AlgebraicClosure F)).injective
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  -- the transforms
  have hmain : ∀ a < n, ∀ (κ : ℕ) (v : ℤ), (κ : ℤ) + v ≤ N →
      φ (lam κ) * (1 - ((ζ ^ a)⁻¹) ^ κ) * ∑ y ∈ range n, (ζ ^ a) ^ y * φ (W v y) = 0 := by
    intro a ha
    set x := ζ ^ a with hx
    have hxn : x ^ n = 1 := by
      rw [hx, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hx0 : x ≠ 0 := pow_ne_zero _ hζ0
    refine conv_zero (fun κ => φ (lam κ) * (1 - (x⁻¹) ^ κ))
      (fun v => ∑ y ∈ range n, x ^ y * φ (W v y)) Kmax ?_ ?_ N ?_
    · intro κ hκ
      simp [hlam κ hκ]
    · obtain ⟨vmin, hv⟩ := hvmin
      exact ⟨vmin, fun v hv' => by simp [hv v hv']⟩
    · intro K hK
      have h1 : ∀ y, ∑ κ ∈ range (Kmax + 1),
          φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ))) = 0 := fun y => by
        have := congrArg φ (heq K hK y)
        simpa [map_sum, map_mul, map_sub] using this
      have h2 : ∑ y ∈ range n, x ^ y * ∑ κ ∈ range (Kmax + 1),
          φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ))) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [h1 y, mul_zero]
      have hterm : ∀ κ ∈ range (Kmax + 1),
          φ (lam κ) * (1 - (x⁻¹) ^ κ) * ∑ y ∈ range n, x ^ y * φ (W (K - κ) y) =
            ∑ y ∈ range n, x ^ y * (φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ)))) := by
        intro κ _
        set v := K - (κ : ℤ) with hv
        have hshift := sum_shift hxn (fun y => φ (W v y))
          (fun y => by beta_reduce; rw [hper]) κ
        have hS' : ∑ y ∈ range n, x ^ y * φ (W v (y + κ)) =
            (x⁻¹) ^ κ * ∑ y ∈ range n, x ^ y * φ (W v y) := by
          beta_reduce at hshift
          rw [← hshift, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
        have : ∑ y ∈ range n, x ^ y * (φ (lam κ) * (φ (W v y) - φ (W v (y + κ)))) =
            φ (lam κ) * (∑ y ∈ range n, x ^ y * φ (W v y) -
              ∑ y ∈ range n, x ^ y * φ (W v (y + κ))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [this, hS']
        ring
      calc ∑ κ ∈ range (Kmax + 1), φ (lam κ) * (1 - (x⁻¹) ^ κ) *
            ∑ y ∈ range n, x ^ y * φ (W (K - κ) y)
          = ∑ κ ∈ range (Kmax + 1), ∑ y ∈ range n,
              x ^ y * (φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ)))) :=
            Finset.sum_congr rfl hterm
        _ = ∑ y ∈ range n, ∑ κ ∈ range (Kmax + 1),
              x ^ y * (φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ)))) :=
            Finset.sum_comm
        _ = ∑ y ∈ range n, x ^ y * ∑ κ ∈ range (Kmax + 1),
              φ (lam κ) * (φ (W (K - κ) y) - φ (W (K - κ) (y + κ))) := by
            simp only [Finset.mul_sum]
        _ = 0 := h2
  intro κ v hκv y
  by_cases hl : lam κ = 0
  · rw [hl, zero_mul]
  have hD : ∀ y, (fun y => φ (W v y) - φ (W v (y + κ))) (y + n) =
      (fun y => φ (W v y) - φ (W v (y + κ))) y := fun y => by
    beta_reduce
    rw [hper, show y + n + κ = (y + κ) + n by ring, hper]
  have hz := fourier_zero hn hζ (fun y => φ (W v y) - φ (W v (y + κ))) hD (fun a ha => by
    have hm := hmain a ha κ v hκv
    have hxn : (ζ ^ a) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hx0 : ζ ^ a ≠ 0 := pow_ne_zero _ hζ0
    have hshift := sum_shift hxn (fun y => φ (W v y))
      (fun y => by beta_reduce; rw [hper]) κ
    beta_reduce at hshift
    have hS' : ∑ y ∈ range n, (ζ ^ a) ^ y * φ (W v (y + κ)) =
        ((ζ ^ a)⁻¹) ^ κ * ∑ y ∈ range n, (ζ ^ a) ^ y * φ (W v y) := by
      rw [← hshift, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
    have hφl : φ (lam κ) ≠ 0 := fun h0 => hl (hφinj (by rw [h0, map_zero]))
    have h1 : (1 - ((ζ ^ a)⁻¹) ^ κ) * ∑ y ∈ range n, (ζ ^ a) ^ y * φ (W v y) = 0 := by
      have := mul_eq_zero.1 (show φ (lam κ) * ((1 - ((ζ ^ a)⁻¹) ^ κ) *
        ∑ y ∈ range n, (ζ ^ a) ^ y * φ (W v y)) = 0 by rw [← mul_assoc]; exact hm)
      exact this.resolve_left hφl
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hS']
    linear_combination h1) y
  have : φ (W v y - W v (y + κ)) = 0 := by simpa [map_sub] using hz
  rw [(map_eq_zero_iff φ hφinj).1 this, mul_zero]

end Main

end SkewRestorationClock.Domino
