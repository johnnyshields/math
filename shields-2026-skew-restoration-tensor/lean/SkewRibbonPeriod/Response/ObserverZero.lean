-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/ObserverZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/ObserverZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/ObserverZero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SrcAnnihilator

/-!
# Every clock on the Schur function passes to the normalized function

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:schur-complement`, `eq:whole-observers`: "The original mixed chart
supplies `O_H = 0`; an original ordinary chart supplies `O_λ = 0`"), and appendix "Positive
coincident attachment phases" (`lem:coincident-reader`: the clock equations on `Q_S` read on the
normalized function `Q_S / κ(S)`).

For strictly decreasing lists `ξ`, `ζ` of length `n + 1` with `ζ_n = 0` and `N = ξ_0`, a derivation
`D` with `[∂_{h_N}, D] = c ∂_{h_{N+s}}` that kills `s_S = det JT(ξ, ζ)` kills
`κ = det JT(ξ_{>0}, ζ_{<n})` (`kappa_eq_zero_of_commutator`), hence kills `f_S = s_S / (± κ)` in the
fraction field (`fracDer_srcF_eq_zero`).

* `commutator_pderiv_hall`: `[∂_{h_N}, δ_s] = ∂_{h_{N+s}}`.
* `commutator_pderiv_clock`: `[∂_{h_N}, 𝔇_s(λ)] = (N - λ) ∂_{h_{N+s}}`.
* `hall_srcF_eq_zero`, `clock_srcF_eq_zero`: the Hall and every clocked zero on `s_S` give the same
  zero on `f_S`.

This generalizes `wittK_srcF_eq_zero` (the clock `λ = N - s`) to the Hall operator and to an
arbitrary clock.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

theorem derivation_zero_on_01 (D : Derivation ℚ Lambda Lambda) (c : Lambda) (h : c = 0 ∨ c = 1) :
    D c = 0 := by
  rcases h with rfl | rfl
  · exact map_zero _
  · exact Derivation.map_one_eq_zero _

/-- `[∂_{h_N}, δ_s] = ∂_{h_{N+s}}`. -/
theorem commutator_pderiv_hall (Nn Sn : ℕ+) :
    ⁅(pderiv Nn : Derivation ℚ Lambda Lambda), hallDer (Sn : ℕ)⁆ =
      (1 : ℚ) • (pderiv (Nn + Sn) : Derivation ℚ Lambda Lambda) := by
  refine derivation_ext_hh fun z => ?_
  rw [Derivation.commutator_apply, hallDer_hh Sn.pos, pderiv_hh, pderiv_hh, one_smul, pderiv_hh,
    derivation_zero_on_01 _ _ (by split_ifs <;> simp), sub_zero, PNat.add_coe, Nat.cast_add]
  by_cases h : z = ((Nn : ℕ) : ℤ) + (Sn : ℕ)
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- `[∂_{h_N}, 𝔇_s(λ)] = (N - λ) ∂_{h_{N+s}}`. -/
theorem commutator_pderiv_clock (Nn Sn : ℕ+) (lam : ℚ) :
    ⁅(pderiv Nn : Derivation ℚ Lambda Lambda), clockDer (Sn : ℕ) lam⁆ =
      (((Nn : ℕ) : ℚ) - lam) • (pderiv (Nn + Sn) : Derivation ℚ Lambda Lambda) := by
  refine derivation_ext_hh fun z => ?_
  rw [Derivation.commutator_apply, clockDer_hh Sn.pos, Derivation.map_smul, pderiv_hh,
    pderiv_hh, Derivation.smul_apply, pderiv_hh,
    derivation_zero_on_01 _ _ (by split_ifs <;> simp), sub_zero, PNat.add_coe, Nat.cast_add]
  by_cases h : z = ((Nn : ℕ) : ℤ) + (Sn : ℕ)
  · rw [if_pos (by omega), if_pos h]
    congr 1
    rw [h]; push_cast; ring
  · rw [if_neg (by omega), if_neg h, smul_zero, smul_zero]

variable {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ)

/-- **A derivation with a scalar commutator kills `κ` once it kills `s`.** -/
theorem kappa_eq_zero_of_commutator (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hz : ζ (Fin.last n) = 0) (Nn Sn : ℕ+) (hN : ((Nn : ℕ) : ℤ) = ξ 0)
    (D : Derivation ℚ Lambda Lambda) (c : ℚ)
    (hcomm : ⁅(pderiv Nn : Derivation ℚ Lambda Lambda), D⁆ =
      c • (pderiv (Nn + Sn) : Derivation ℚ Lambda Lambda))
    (hW : D (jtMatrix ξ ζ).det = 0) :
    D (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det = 0 := by
  have hc := congrArg (fun D' : Derivation ℚ Lambda Lambda => D' (jtMatrix ξ ζ).det) hcomm
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at hc
  rw [hW, map_zero, zero_sub] at hc
  have hsup : pderiv (Nn + Sn) (jtMatrix ξ ζ).det = 0 := by
    refine pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported
      (det_mem_supported ξ ζ _ fun i j => ?_))
    have h1 := hξ.antitone (Fin.zero_le i)
    have h2 := hζ.antitone (Fin.le_last j)
    have h3 := (Sn : ℕ+).pos
    simp only [PNat.add_coe]
    push_cast
    omega
  rw [hsup, smul_zero, neg_eq_zero, pderiv_det_top ξ ζ hξ hζ hz Nn hN] at hc
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_neg,
    Derivation.map_one_eq_zero] at hc
  simp only [neg_zero, smul_zero, mul_zero, add_zero, smul_eq_mul] at hc
  rcases mul_eq_zero.mp hc with h | h
  · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact h

/-- **The normalized function inherits the zero.** -/
theorem fracDer_srcF_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) (Nn Sn : ℕ+) (hN : ((Nn : ℕ) : ℤ) = ξ 0)
    (D : Derivation ℚ Lambda Lambda) (c : ℚ)
    (hcomm : ⁅(pderiv Nn : Derivation ℚ Lambda Lambda), D⁆ =
      c • (pderiv (Nn + Sn) : Derivation ℚ Lambda Lambda))
    (hW : D (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    fracDer D (srcF (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) = 0 := by
  have hk := kappa_eq_zero_of_commutator ξ ζ hξ hζ hz Nn Sn hN D c hcomm hW
  have e := iota_det_eq ξ ζ hξ hζ hz hne hκ
  set κc : Lambda := (-1) ^ n * (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det with hcdef
  have hkc : D κc = 0 := by
    rw [hcdef, Derivation.leibniz, hk, Derivation.leibniz_pow, Derivation.map_neg,
      Derivation.map_one_eq_zero]
    simp
  have h1 : fracDer D (iota (jtMatrix ξ ζ).det) = 0 := by rw [fracDer_algebraMap, hW, map_zero]
  have h2 : fracDer D (iota κc) = 0 := by rw [fracDer_algebraMap, hkc, map_zero]
  rw [e, derivation_mul_of_eq_zero _ h2] at h1
  have hc : iota κc ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr ?_
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hc
  · exact h

theorem pnat_of_pos {N : ℤ} (h : 0 < N) : ∃ Nn : ℕ+, ((Nn : ℕ) : ℤ) = N :=
  ⟨⟨N.toNat, by omega⟩, by simp; omega⟩

/-- **The Hall zero passes to the normalized function.** -/
theorem hall_srcF_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {s : ℕ} (hs : 1 ≤ s) (hN0 : 0 < ξ 0)
    (hW : hallDer s (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    fracDer (hallDer s) (srcF (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) = 0 := by
  obtain ⟨Nn, hN⟩ := pnat_of_pos hN0
  obtain ⟨Sn, hSn⟩ : ∃ Sn : ℕ+, (Sn : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  subst hSn
  exact fracDer_srcF_eq_zero ξ ζ hξ hζ hz hne Nn Sn hN _ 1 (commutator_pderiv_hall Nn Sn) hW hκ

/-- **Every clocked zero passes to the normalized function.** -/
theorem clock_srcF_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {s : ℕ} (hs : 1 ≤ s) (lam : ℚ) (hN0 : 0 < ξ 0)
    (hW : clockDer s lam (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    fracDer (clockDer s lam) (srcF (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) = 0 := by
  obtain ⟨Nn, hN⟩ := pnat_of_pos hN0
  obtain ⟨Sn, hSn⟩ : ∃ Sn : ℕ+, (Sn : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  subst hSn
  exact fracDer_srcF_eq_zero ξ ζ hξ hζ hz hne Nn Sn hN _ _ (commutator_pderiv_clock Nn Sn lam) hW
    hκ

end SkewRibbonPeriod.Response
