/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/GaugeRegular.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleSupport
import SkewRestorationClock.Operators.PoleToeplitz
import SkewRestorationClock.Operators.LogDet
import SkewRestorationClock.Ribbon.SortedPairing

/-!
# Regularity of a board whose selection omits column zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "The exterior gauges are regular and invertible: the initial proper
cap omits column zero, so its denominator uses only letters below `h_w`, though its forcing can
involve `h_w`."

A padded inverse `L` of `M_𝓗` on the window `[0, w]` with `0 ∉ C` has every selected entry
`h_{r - c}` with `c ≥ 1`, `r ≤ w`, hence free of `h_w`; its entries are quotients of polynomials with
a determinant free of `h_w`, so they are power series at the pole of `h_w`
(`paddedInv_regular_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries MvPolynomial

theorem mulMat_jtSeries_apply {m : ℕ} (a b : Fin (m + 1)) :
    mulMat m jtSeries a b = algebraMap Lambda LambdaField (hh ((a : ℕ) - (b : ℕ) : ℤ)) := by
  simp only [mulMat_apply, jtSeries, coeff_mk]
  by_cases h : (b : ℕ) ≤ a
  · rw [if_pos h]
    congr 2
    omega
  · rw [if_neg h, hh_of_neg (by omega), map_zero]

theorem det_vars_free {n : Type*} [Fintype n] [DecidableEq n] (b : ℕ+) (A : Matrix n n Lambda)
    (h : ∀ i j, b ∉ (A i j).vars) : b ∉ A.det.vars := by
  set S : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ b} with hS
  have hmem : ∀ p : Lambda, p ∈ S ↔ b ∉ p.vars := fun p => by
    rw [hS, MvPolynomial.mem_supported]
    constructor
    · intro h hb; exact h (Finset.mem_coe.mpr hb) rfl
    · intro h k hk hkb
      exact h (by rw [← hkb]; exact Finset.mem_coe.mp hk)
  exact (hmem _).mp (det_mem_subalgebra' S A fun i j => (hmem _).mpr (h i j))

/-- **A board with `0 ∉ C` is regular at the pole of the top letter of the window.** -/
theorem paddedInv_regular_window {w : ℕ} (hw : 0 < w) (ι : LambdaField →+* LaurentSeries KK)
    (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw⟩ c p)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (h0 : (0 : Fin (w + 1)) ∉ C)
    (c' i : Fin (w + 1)) : Regular (ι (L c' i)) := by
  classical
  have hcard : Fintype.card C = Fintype.card I := by
    simpa using Ribbon.padded_card_eq hL
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  have hdet := det_square_ne_zero hL e
  have hLe : L = paddedInv (mulMat w jtSeries) e := hL.eq_paddedInv _ e hdet
  let A : Matrix C C Lambda := Matrix.of fun c₁ c₂ => hh (((e c₁ : Fin (w + 1)) : ℕ) - (c₂ : Fin (w + 1)) : ℤ)
  have hA : squareOf (mulMat w jtSeries) e = A.map (algebraMap Lambda LambdaField) := by
    ext c₁ c₂
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply, A]
    exact mulMat_jtSeries_apply _ _
  have hAdet : A.det ≠ 0 := by
    intro h0'
    apply hdet
    rw [hA]
    have := RingHom.map_det (algebraMap Lambda LambdaField) A
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, h0', map_zero]
  have hfree : ∀ c₁ c₂, (⟨w, hw⟩ : ℕ+) ∉ (A c₁ c₂).vars := by
    intro c₁ c₂
    refine notMem_vars_of_mem_supported (hh_mem_supported _ _ ?_)
    have h1 : 1 ≤ ((c₂ : Fin (w + 1)) : ℕ) := by
      rcases Nat.eq_zero_or_pos ((c₂ : Fin (w + 1)) : ℕ) with h | h
      · exact absurd (by have : (c₂ : Fin (w + 1)) = 0 := Fin.ext h; rw [← this]; exact c₂.2) h0
      · exact h
    have h2 : ((e c₁ : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e c₁ : Fin (w + 1)).2
    simp only [A, PNat.mk_coe]
    omega
  rw [hLe]
  unfold paddedInv
  simp only [Matrix.of_apply]
  by_cases hc : c' ∈ C
  · by_cases hi : i ∈ I
    · rw [dif_pos hc, dif_pos hi, hA]
      obtain ⟨φ, hφ⟩ := inverse_entry_regular (F := LambdaField) ι ⟨w, hw⟩ c hι A hAdet
        (det_vars_free _ A hfree) ⟨c', hc⟩ (e.symm ⟨i, hi⟩)
      exact ⟨φ, hφ.symm⟩
    · rw [dif_pos hc, dif_neg hi, map_zero]; exact zero_mem _
  · rw [dif_neg hc, map_zero]; exact zero_mem _

theorem regular_jt_coeff (ι : LambdaField →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c p) (j : ℕ) :
    Regular (ι (coeff j jtSeries)) := by
  have : coeff j jtSeries = algebraMap Lambda LambdaField (hh (j : ℤ)) := by
    simp [jtSeries, coeff_mk]
  rw [this, hι]
  exact regular_of_expand b c _

section Truncated

variable {K : Type*} [Field K]

/-- Multiplicativity of the pole values through degree `N`. -/
theorem poleSeries_mul_le (ι : K →+* LaurentSeries KK) (U V : PowerSeries K) (N : ℕ)
    (hU : ∀ n ≤ N, Regular (ι (coeff n U))) (hV : ∀ n ≤ N, Regular (ι (coeff n V)))
    {n : ℕ} (hn : n ≤ N) :
    coeff n (poleSeries ι (U * V)) = coeff n (poleSeries ι U * poleSeries ι V) := by
  rw [coeff_poleSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [map_mul, regular_coeff_zero_mul (hU _ (by omega)) (hV _ (by omega)), coeff_poleSeries,
    coeff_poleSeries]

/-- Through degree `N` the pole values of `U⁻¹` are the inverse of the pole values of `U`. -/
theorem poleSeries_inv_le (ι : K →+* LaurentSeries KK) (U : PowerSeries K)
    (h0 : constantCoeff U = 1) (N : ℕ) (hU : ∀ n ≤ N, Regular (ι (coeff n U)))
    (hUi : ∀ n ≤ N, Regular (ι (coeff n U⁻¹))) {n : ℕ} (hn : n ≤ N) :
    coeff n (poleSeries ι U⁻¹) = coeff n (poleSeries ι U)⁻¹ := by
  have hc : constantCoeff (poleSeries ι U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_poleSeries, coeff_zero_eq_constantCoeff_apply,
      h0, map_one]
    simp
  have hVU : ∀ k ≤ N, PowerSeries.coeff k (poleSeries ι U⁻¹ * poleSeries ι U) = PowerSeries.coeff k 1 := by
    intro k hk
    rw [← poleSeries_mul_le ι U⁻¹ U N hUi hU hk,
      PowerSeries.inv_mul_cancel U (by rw [h0]; exact one_ne_zero), poleSeries_one]
  have hW : (poleSeries ι U)⁻¹ * poleSeries ι U = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero)
  have e1 : poleSeries ι U⁻¹ = (poleSeries ι U⁻¹ * poleSeries ι U) * (poleSeries ι U)⁻¹ := by
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero), mul_one]
  conv_lhs => rw [e1]
  rw [coeff_mul_congr (B := n + 1) (f' := 1) (g' := (poleSeries ι U)⁻¹)
    (fun k hk => hVU k (by omega)) (fun _ _ => rfl) (by omega), one_mul]

/-- **The pole values of the border vector equal those of the gauge**, with regularity of the gauge
only through degree `w`. -/
theorem pole_border_eq_le {w : ℕ} (ι : K →+* LaurentSeries KK) (U : PowerSeries K)
    (h0 : constantCoeff U = 1) (hU : ∀ n ≤ w, Regular (ι (coeff n U)))
    (hUi : ∀ n ≤ w, Regular (ι (coeff n U⁻¹)))
    (π : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (υ : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = HahnSeries.ofPowerSeries ℤ KK (π i k))
    (hcol : ∀ i, ∑ k, constantCoeff (π i k) * constantCoeff (υ k) = e0 w i) (s : Fin (w + 1)) :
    constantCoeff (υ s) = (ι (coeff (s : ℕ) U)).coeff 0 := by
  have hc : constantCoeff (poleSeries ι U) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_poleSeries, coeff_zero_eq_constantCoeff_apply,
      h0, map_one]
    simp
  have hmat : mulMat w (poleSeries ι U⁻¹) = mulMat w (poleSeries ι U)⁻¹ := by
    ext i j
    simp only [mulMat_apply]
    split_ifs with h
    · exact poleSeries_inv_le ι U h0 w hU hUi (by omega)
    · rfl
  have hv : mulMat w (poleSeries ι U)⁻¹ *ᵥ (fun k => constantCoeff (υ k)) = e0 w := by
    funext i
    rw [← hmat]
    simp only [Matrix.mulVec, dotProduct, ← const_pole_matrix ι U π hP]
    exact hcol i
  have := pole_vector_eq (poleSeries ι U) hc _ hv
  have h3 := congrFun this s
  simpa [coeffVec_apply, coeff_poleSeries] using h3

end Truncated

end SkewRestorationClock.Operators
