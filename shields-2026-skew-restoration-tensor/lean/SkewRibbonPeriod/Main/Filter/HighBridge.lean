-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/HighBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/HighBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/HighBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.SourceTruncation
import SkewRibbonPeriod.Main.WholeObserverZeros
import SkewRibbonPeriod.Response.CapBridge
import SkewRibbonPeriod.Response.NuOrder

/-!
# The `ν`-homogenization of the source

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:source-truncations`, `eq:cap-high`): the response equations are
identities in the diagonal value `h_0 = ν`, of which the physical comparison is the value `ν = 1`.

The ring map `nuScale` from `Λ` into Laurent series in `ν⁻¹`, `h_k ↦ ν⁻¹ h_k` for `k ≥ 1`, is injective, so
it extends to the fraction field (`nuScaleK`).  Since `ν · nuScale (h_k)` is `hnu k`, a Jacobi--Trudi
system with the diagonal value `ν` is the image of the physical one under `nuScaleK`, up to the
scalar `ν`.  Every identity among rational expressions in the `h_k` therefore holds at every `ν`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing HahnSeries

/-- The first stage of the scaling: `h_k ↦ T h_k` into polynomials over `Λ`. -/
noncomputable def scaleT : Lambda →+* Polynomial Lambda :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ Lambda))
    (fun k => Polynomial.C (MvPolynomial.X k) * Polynomial.X)

theorem eval_one_scaleT (p : Lambda) : Polynomial.eval 1 (scaleT p) = p := by
  have : (Polynomial.evalRingHom (1 : Lambda)).comp scaleT = RingHom.id Lambda := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scaleT]
    · intro k
      simp [scaleT]
  exact congrArg (fun f => f p) this

theorem scaleT_injective : Function.Injective scaleT := fun p q h => by
  rw [← eval_one_scaleT p, ← eval_one_scaleT q, h]

/-- Evaluation of a polynomial at `ν⁻¹`, with coefficients embedded in `LamK`. -/
noncomputable def evalTinv : Polynomial Lambda →+* HahnSeries ℤ LamK :=
  Polynomial.eval₂RingHom (cK.comp iota) tinv

theorem coeff_evalTinv (p : Polynomial Lambda) (k : ℤ) :
    (evalTinv p).coeff k = if 0 ≤ k then iota (p.coeff k.toNat) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp [Polynomial.coeff_add]
  | monomial n a =>
    simp only [evalTinv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [RingHom.comp_apply]
    rw [show (cK (iota a) * tinv ^ n : HahnSeries ℤ LamK) = single (n : ℤ) (iota a) by
      unfold tinv
      rw [single_pow]
      rw [show (cK (iota a) : HahnSeries ℤ LamK) = single 0 (iota a) from rfl, single_mul_single]
      simp]
    rw [coeff_single, Polynomial.coeff_monomial]
    by_cases h : (n : ℤ) = k
    · have hk : 0 ≤ k := by omega
      have : k.toNat = n := by omega
      simp [h, hk, this]
    · by_cases hk : 0 ≤ k
      · have : n ≠ k.toNat := by omega
        have h' : k ≠ n := fun e => h e.symm
        simp [h', hk, this]
      · have h' : k ≠ n := fun e => h e.symm
        simp [h', hk]

theorem evalTinv_injective : Function.Injective evalTinv := fun p q h => by
  refine Polynomial.ext fun k => ?_
  have := congrArg (fun x => x.coeff (k : ℤ)) h
  simp only [coeff_evalTinv] at this
  simpa using this

/-- **The scaling `h_k ↦ ν⁻¹ h_k`** of the symmetric functions into `ℚ((ν⁻¹))`-coefficients. -/
noncomputable def nuScale : Lambda →+* HahnSeries ℤ LamK := evalTinv.comp scaleT

theorem nuScale_injective : Function.Injective nuScale :=
  evalTinv_injective.comp scaleT_injective

theorem nuScale_hh_pos {k : ℤ} (hk : 0 < k) :
    nuScale (hh k) = tinv * cK (iota (hh k)) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ+, ((j : ℕ) : ℤ) = k := ⟨⟨k.toNat, by omega⟩, by simp; omega⟩
  rw [hh_pnat]
  have e : nuScale (MvPolynomial.X j) =
      evalTinv (Polynomial.C (MvPolynomial.X j) * Polynomial.X) := by simp [nuScale, scaleT]
  rw [e, map_mul]
  have e1 : evalTinv (Polynomial.C (MvPolynomial.X j)) = cK (iota (MvPolynomial.X j)) := by
    simp [evalTinv]
  have e2 : evalTinv Polynomial.X = tinv := by simp [evalTinv]
  rw [e1, e2, mul_comm]

theorem nuScale_hh_zero : nuScale (hh 0) = 1 := by simp [hh_zero]

theorem nuScale_hh_neg {k : ℤ} (hk : k < 0) : nuScale (hh k) = 0 := by
  simp [hh_of_neg hk]

/-- `ν · nuScale (h_k) = hnu k`: the Jacobi--Trudi entry with the diagonal value `ν`. -/
theorem nuS_mul_nuScale_hh (k : ℤ) : nuS * nuScale (hh k) = hnu k := by
  rcases lt_trichotomy k 0 with h | h | h
  · rw [nuScale_hh_neg h, mul_zero, hnu_of_neg h]
  · subst h; rw [nuScale_hh_zero, mul_one, hnu_zero]
  · rw [nuScale_hh_pos h, ← mul_assoc, nuS_mul_tinv, one_mul, hnu_of_ne h.ne']
    unfold hK; rw [if_pos h]

/-- The scaling on the fraction field. -/
noncomputable def nuScaleK : LamK →+* HahnSeries ℤ LamK :=
  IsFractionRing.lift (A := Lambda) (K := LamK) nuScale_injective

theorem nuScaleK_iota (p : Lambda) : nuScaleK (iota p) = nuScale p :=
  IsFractionRing.lift_algebraMap (A := Lambda) (K := LamK) nuScale_injective p

theorem nuScaleK_injective : Function.Injective nuScaleK := (nuScaleK).injective

/-- The product of the scaled source coframes. -/
noncomputable def nuProduct {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) : Polynomial (HahnSeries ℤ LamK) :=
  (srcR I C * srcL I C N).map nuScaleK

section Observers

variable {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ)

/-- **`O_H = 0` at every `ν`.**  The Hall reading of the scaled source product, with the diagonal
value `ν`, vanishes. -/
theorem hall_read_nu_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q) (hN0 : 0 < ξ 0)
    (hW : Response.hallDer q (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) (K : ℕ) (hK : ξ 0 - q < K) :
    ∑ d ∈ Finset.range K, hnu (ξ 0 - q - d) *
      (nuProduct (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)).coeff d = 0 := by
  have h := congrArg nuScaleK (hall_read_eq_zero ξ ζ hξ hζ hz hne hq hN0 hW hκ K hK)
  rw [map_sum, map_zero] at h
  rw [← mul_zero nuS, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, nuScaleK_iota, nuProduct, Polynomial.coeff_map, ← nuS_mul_nuScale_hh]
  ring

/-- **`O_λ = 0` at every `ν`.**  The clocked reading of the scaled source product, with the
diagonal value `ν`, vanishes. -/
theorem clock_read_nu_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q) (lam : ℚ) (hN0 : 0 < ξ 0)
    (hW : Response.clockDer q lam (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) (K : ℕ) (hK : ξ 0 - q < K) :
    ∑ d ∈ Finset.range K, ((((ξ 0 - q : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK) -
        (d : HahnSeries ℤ LamK)) * hnu (ξ 0 - q - d)) *
      (nuProduct (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)).coeff d = 0 := by
  have h := congrArg nuScaleK (clock_read_eq_zero ξ ζ hξ hζ hz hne hq lam hN0 hW hκ K hK)
  rw [map_sum, map_zero] at h
  rw [← mul_zero nuS, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_mul, nuScaleK_iota, nuProduct, Polynomial.coeff_map, ← nuS_mul_nuScale_hh]
  simp only [map_sub, map_intCast, map_ratCast, map_natCast]
  ring

end Observers

section Truncation

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The source matrix with the diagonal value `ν`. -/
noncomputable def nuMat : Matrix (Fin n) (Fin n) (HahnSeries ℤ LamK) :=
  Matrix.of fun i j => hnu (I i - C j)

theorem nuScale_hh_eq (k : ℤ) : nuScale (hh k) = tinv * hnu k := by
  rw [← nuS_mul_nuScale_hh, ← mul_assoc, mul_comm tinv, nuS_mul_tinv, one_mul]

theorem nuScaleK_srcMat (i j : Fin n) : nuScaleK (srcMat I C i j) = tinv * nuMat I C i j := by
  rw [srcMat_apply, nuScaleK_iota, nuScale_hh_eq]; rfl

theorem nuScaleK_srcB (i : Fin n) : nuScaleK (srcB I i) = tinv * hnu (I i) := by
  unfold srcB; rw [nuScaleK_iota, nuScale_hh_eq]

theorem nuScaleK_srcW (j : Fin n) : nuScaleK (srcW C N j) = tinv * hnu (N - C j) := by
  unfold srcW; rw [nuScaleK_iota, nuScale_hh_eq]

theorem tinv_ne_zero : (tinv : HahnSeries ℤ LamK) ≠ 0 := fun h => by
  have := nuS_mul_tinv (K := LamK)
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- **The return systems at the diagonal value `ν`.**  The scaled solutions of a physical
system solve the same system with the entries `hnu`. -/
theorem nu_system_of_phys (P : Fin n → Prop) [DecidablePred P] (Q : Fin n → Prop)
    [DecidablePred Q] (u : Fin n → LamK) (rhs : Fin n → LamK) (rhsν : Fin n → HahnSeries ℤ LamK)
    (hr : ∀ i, nuScaleK (rhs i) = tinv * rhsν i) (i : Fin n)
    (h : ∑ j ∈ Finset.univ.filter Q, srcMat I C i j * u j = rhs i) :
    ∑ j ∈ Finset.univ.filter Q, hnu (I i - C j) * nuScaleK (u j) = rhsν i := by
  have h1 := congrArg nuScaleK h
  rw [map_sum, hr] at h1
  simp only [map_mul, nuScaleK_srcMat] at h1
  apply mul_left_cancel₀ (tinv_ne_zero)
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nuMat, Matrix.of_apply]
  ring

/-- The left systems at the diagonal value `ν`. -/
theorem nu_system_of_phys_left (Q : Fin n → Prop) [DecidablePred Q] (v : Fin n → LamK)
    (rhs : Fin n → LamK) (rhsν : Fin n → HahnSeries ℤ LamK)
    (hr : ∀ j, nuScaleK (rhs j) = tinv * rhsν j) (j : Fin n)
    (h : ∑ i ∈ Finset.univ.filter Q, srcMat I C i j * v i = rhs j) :
    ∑ i ∈ Finset.univ.filter Q, hnu (I i - C j) * nuScaleK (v i) = rhsν j := by
  have h1 := congrArg nuScaleK h
  rw [map_sum, hr] at h1
  simp only [map_mul, nuScaleK_srcMat] at h1
  apply mul_left_cancel₀ (tinv_ne_zero)
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nuMat, Matrix.of_apply]
  ring

/-- **`eq:source-truncations`, the product, at every `ν`.**  The scaled source product agrees
through degree `m` with `R⁰ L⁰ - R_t L⁰ - R⁰ L_t`, whose base and return coefficients are the
scaled solutions of the physical systems. -/
theorem srcRL_nu_truncation (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N)
    (a m : ℤ) (ha : 0 ≤ a) (ham : a ≤ m + 1) (hm2 : m < 2 * a)
    (hkerR : ∀ y : Fin n → LamK, (∀ i, I i ≤ m →
      ∑ j ∈ Finset.univ.filter (fun j => C j ≤ m), srcMat I C i j * y j = 0) →
      ∀ j, C j ≤ m → y j = 0)
    (u₀ ρ : Fin n → LamK)
    (hu₀ : ∀ i, I i < a → ∑ j ∈ Finset.univ.filter (fun j => C j < a),
      srcMat I C i j * u₀ j = srcB I i)
    (hρ : ∀ i, a ≤ I i → I i ≤ m →
      ∑ j ∈ Finset.univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), srcMat I C i j * ρ j =
        srcB I i - ∑ j ∈ Finset.univ.filter (fun j => C j < a), srcMat I C i j * u₀ j)
    (hkerL : ∀ y : Fin n → LamK, (∀ j, N - m ≤ C j →
      ∑ i ∈ Finset.univ.filter (fun i => N - m ≤ I i), srcMat I C i j * y i = 0) →
      ∀ i, N - m ≤ I i → y i = 0)
    (v₀ ζ : Fin n → LamK)
    (hv₀ : ∀ j, N - a < C j →
      ∑ i ∈ Finset.univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i = srcW C N j)
    (hζ : ∀ j, N - m ≤ C j → C j ≤ N - a →
      ∑ i ∈ Finset.univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), srcMat I C i j * ζ i =
        srcW C N j - ∑ i ∈ Finset.univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i)
    (k : ℕ) (hk : (k : ℤ) ≤ m) :
    (nuProduct I C N).coeff k =
      (let R₀ := 1 - ∑ j ∈ Finset.univ.filter (fun j => C j < a),
          Polynomial.C (nuScaleK (u₀ j)) * Polynomial.X ^ (C j).toNat
       let Rt := ∑ j ∈ Finset.univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          Polynomial.C (nuScaleK (ρ j)) * Polynomial.X ^ (C j).toNat
       let L₀ := 1 - ∑ i ∈ Finset.univ.filter (fun i => N - a < I i),
          Polynomial.C (nuScaleK (v₀ i)) * Polynomial.X ^ (N - I i).toNat
       let Lt := ∑ i ∈ Finset.univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          Polynomial.C (nuScaleK (ζ i)) * Polynomial.X ^ (N - I i).toNat
       R₀ * L₀ - Rt * L₀ - R₀ * Lt).coeff k := by
  have h := srcRL_coeff_truncation I C N hκ hI a m ha ham hm2 hkerR u₀ ρ hu₀ hρ hkerL v₀ ζ hv₀
    hζ k hk
  rw [nuProduct, Polynomial.coeff_map, h, ← Polynomial.coeff_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_add]

end Truncation

end SkewRibbonPeriod.Response
