-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinReflect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinReflect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinReflect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinPsi

/-!
# The reflected inverse alphabet is the elementary alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for a numerator and
denominator with nonzero constant terms, the series `G(-z) / P(-z)` is `h_0^{-1}` times the series
of the images `ψ(e_n)` of the elementary functions under `alphaPsi` of the alphabet of `P / G`, where
`h_0 = P_0 / G_0`.

* `coeff_comp_neg_X`, `rescale_neg_coe`, `rescale_inv`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing

section Reflect

variable {K : Type*} [Field K]

theorem coeff_comp_neg_X (p : K[X]) (n : ℕ) : (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, show (-X : K[X]) ^ m = C ((-1) ^ m) * X ^ m by
      rw [show (-X : K[X]) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow],
      ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

theorem rescale_neg_coe (p : K[X]) :
    PowerSeries.rescale (-1 : K) (p : PowerSeries K) = ((p.comp (-X) : K[X]) : PowerSeries K) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_comp_neg_X]

theorem rescale_inv (a : K) (f : PowerSeries K) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale a f⁻¹ = (PowerSeries.rescale a f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (PowerSeries.rescale a f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simpa using hf
  refine (PowerSeries.eq_inv_iff_mul_eq_one hc).2 ?_
  rw [← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

theorem inv_inv_ps (u : PowerSeries K) (hu : PowerSeries.constantCoeff u ≠ 0) : (u⁻¹)⁻¹ = u := by
  have h : PowerSeries.constantCoeff u⁻¹ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_inv]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hu
  exact ((PowerSeries.eq_inv_iff_mul_eq_one h).2 (PowerSeries.mul_inv_cancel _ hu)).symm

variable [CharZero K]

/-- The alphabet `h_n = [z^n] P / G`, with `h_n = 0` for `n < 0`. -/
noncomputable def alphaOf (P G : K[X]) : ℤ → K := fun n =>
  if n < 0 then 0 else PowerSeries.coeff n.toNat ((P : PowerSeries K) * (G : PowerSeries K)⁻¹)

theorem alphaOf_zero (P G : K[X]) (hP : P.coeff 0 ≠ 0) (hG : G.coeff 0 ≠ 0) :
    alphaOf P G 0 = P.coeff 0 * (G.coeff 0)⁻¹ := by
  simp [alphaOf, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_inv]

/-- **The reflected inverse alphabet.**  `G(-z) / P(-z) = h_0⁻¹ · ∑ ψ(e_n) z^n`, with `ψ` the
specialization of `Λ` at the alphabet of `P / G`. -/
theorem reflect_series (P G : K[X]) (hP : P.coeff 0 ≠ 0) (hG : G.coeff 0 ≠ 0) :
    ((G.comp (-X) : K[X]) : PowerSeries K) * (((P.comp (-X) : K[X]) : PowerSeries K))⁻¹ =
      PowerSeries.C (alphaOf P G 0)⁻¹ * PowerSeries.mk fun n => alphaPsi (alphaOf P G) (elem n) := by
  classical
  set S : PowerSeries K := (P : PowerSeries K) * (G : PowerSeries K)⁻¹ with hS
  set hk : ℤ → K := alphaOf P G with hhk
  have hneg : ∀ m < 0, hk m = 0 := fun m hm => by simp [hhk, alphaOf, hm]
  have hconst : PowerSeries.constantCoeff S = P.coeff 0 * (G.coeff 0)⁻¹ := by
    simp [hS, map_mul, PowerSeries.constantCoeff_inv]
  have h0 : hk 0 ≠ 0 := by
    rw [hhk, alphaOf_zero P G hP hG]; exact mul_ne_zero hP (inv_ne_zero hG)
  have hkn : ∀ n : ℕ, hk n = PowerSeries.coeff n S := fun n => by simp [hhk, alphaOf, hS]
  set ψ := alphaPsi hk with hψ
  set Hs : PowerSeries K := PowerSeries.mk fun n => ψ (hPos n) with hHs
  set Es : PowerSeries K := PowerSeries.mk fun n => ψ (elem n) with hEs
  have hHsS : Hs = PowerSeries.C (hk 0)⁻¹ * S := by
    ext n
    rw [PowerSeries.coeff_C_mul, hHs, PowerSeries.coeff_mk, ← hh_natCast,
      alphaPsi_hh hk hneg h0, ← hkn, div_eq_mul_inv, mul_comm]
  have hmul : PowerSeries.rescale (-1 : K) Es * Hs = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn : ψ (altConv elem hPos n) =
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ψ (elem k) * ψ (hPos (n - k)) := by
      simp [altConv, map_sum]
    simp only [PowerSeries.coeff_rescale, hEs, hHs, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [show (∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * ψ (elem k) * ψ (hPos (n - k))) =
      ψ (altConv elem hPos n) from hn.symm]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [altConv, elem, hPos_zero]
    · rw [altConv_elem_hPos n hn0]; simp [hn0.ne']
  have hHs0 : PowerSeries.constantCoeff Hs ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hHs, PowerSeries.coeff_mk, hPos_zero]
    simp
  have hEsH : Es = (PowerSeries.rescale (-1 : K) Hs)⁻¹ := by
    have h1 : PowerSeries.rescale (-1 : K) Es = Hs⁻¹ :=
      (PowerSeries.eq_inv_iff_mul_eq_one hHs0).2 hmul
    have h2 : Es = PowerSeries.rescale (-1 : K) (PowerSeries.rescale (-1 : K) Es) := by
      rw [PowerSeries.rescale_rescale]; norm_num
    rw [h2, h1, rescale_inv _ _ hHs0]
  have hP' : PowerSeries.constantCoeff (P : PowerSeries K) ≠ 0 := by simpa using hP
  have hG' : PowerSeries.constantCoeff (G : PowerSeries K) ≠ 0 := by simpa using hG
  have hrS : PowerSeries.rescale (-1 : K) S =
      ((P.comp (-X) : K[X]) : PowerSeries K) * (((G.comp (-X) : K[X]) : PowerSeries K))⁻¹ := by
    rw [hS, map_mul, rescale_inv _ _ hG', rescale_neg_coe, rescale_neg_coe]
  have hconstG' : PowerSeries.constantCoeff (((G.comp (-X) : K[X]) : PowerSeries K)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_comp_neg_X]
    simpa using hG
  have hcC : PowerSeries.C (hk 0)⁻¹ ≠ 0 := by
    simpa using inv_ne_zero h0
  have hresC : ∀ c : K, PowerSeries.rescale (-1 : K) (PowerSeries.C c) = PowerSeries.C c :=
    fun c => by
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne']
  have hcc : PowerSeries.constantCoeff (PowerSeries.C (hk 0)⁻¹) ≠ 0 := by simpa using inv_ne_zero h0
  rw [hEsH, hHsS, map_mul, hrS, hresC, PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev,
    inv_inv_ps _ hconstG']
  have h1 : PowerSeries.C (hk 0)⁻¹ * (PowerSeries.C (hk 0)⁻¹)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hcc
  calc ((G.comp (-X) : K[X]) : PowerSeries K) * (((P.comp (-X) : K[X]) : PowerSeries K))⁻¹
      = (PowerSeries.C (hk 0)⁻¹ * (PowerSeries.C (hk 0)⁻¹)⁻¹) *
        (((G.comp (-X) : K[X]) : PowerSeries K) * (((P.comp (-X) : K[X]) : PowerSeries K))⁻¹) := by
        rw [h1, one_mul]
    _ = _ := by ring

end Reflect

end SkewRibbonRecognition
