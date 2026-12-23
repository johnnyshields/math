/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleRegular.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleValuation
import SkewRestorationClock.Ribbon.ExtremeValue
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Operators.SelectionInv

/-!
# Regularity of the exterior gauges at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "The exterior gauges are regular and invertible: the initial proper
cap omits column zero, so its denominator uses only letters below `h_w`, though its forcing can
involve `h_w`."

* `det_free_of_top`: a Jacobi--Trudi determinant none of whose entries is `h_ℓ` does not involve
  the letter `h_ℓ`.  For a selected square with columns `c ≥ 1` and rows `r ≤ w` every entry is
  `h_{r - c}` with `r - c ≤ w - 1`, so `ℓ = w` does not occur.
* `expand_free_ne_zero`: for the expansion `ι` at the pole coordinate of `h_ℓ`, `ι` of a nonzero
  polynomial free of `h_ℓ` is a nonzero constant series.
* `regular_quotient`: `ι(p / q)` is a power series in `T` when `q ≠ 0` is free of `h_ℓ`; its
  constant coefficient is `ι(p)(0) / q`.
* `inverse_entry_regular`: the entries of the inverse of a square over `Λ` whose determinant is
  nonzero and free of `h_ℓ` are regular (Cramer's rule: the numerators are polynomials, linear in
  `h_ℓ` or not, and the denominator is the determinant).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix

theorem det_free_of_top {k : ℕ} (r c : Fin k → ℤ) (ℓ : ℕ+) (h : ∀ i j, r i - c j ≠ (ℓ : ℤ)) :
    ℓ ∉ (Matrix.of fun i j => hh (r i - c j) : Matrix (Fin k) (Fin k) Lambda).det.vars := by
  refine notMem_vars_of_mem_supported ?_
  refine det_mem_subalgebra _ _ fun i j => ?_
  exact hh_mem_supported _ ℓ (fun hij => h i j (by simpa using hij))

/-- The expansion of any polynomial at a pole coordinate is a power series in `T`. -/
theorem expandHom_regular (b : ℕ+) (c : KK) (p : Lambda) :
    ∃ φ : PowerSeries KK, expandHom b c p = HahnSeries.ofPowerSeries ℤ KK φ :=
  ⟨_, rfl⟩

theorem expand_free_ne_zero (b : ℕ+) (c : KK) (p : Lambda) (hp : b ∉ p.vars) (hp0 : p ≠ 0) :
    expandHom b c p ≠ 0 := by
  rw [expandHom_free b c p hp]
  intro h
  have h1 : toLexHom (letterHom p) = 0 := by
    have := congrArg (fun f => f.coeff 0) h
    simpa using this
  have h2 : letterHom p = 0 := toLexHom_injective (by simpa using h1)
  exact hp0 (letterHom_injective (by simpa using h2))

variable {F : Type*} [Field F] [Algebra Lambda F] [IsFractionRing Lambda F]

theorem regular_quotient (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p) (p q : Lambda)
    (hq : b ∉ q.vars) (hq0 : q ≠ 0) :
    ∃ φ : PowerSeries KK, ι (algebraMap Lambda F p / algebraMap Lambda F q) =
      HahnSeries.ofPowerSeries ℤ KK φ := by
  obtain ⟨φ, hφ⟩ := expandHom_regular b c p
  have hq1 : expandHom b c q = HahnSeries.C (toLexHom (letterHom q)) := expandHom_free b c q hq
  have hne : toLexHom (letterHom q) ≠ 0 := by
    intro h
    have h2 : letterHom q = 0 := toLexHom_injective (by simpa using h)
    exact hq0 (letterHom_injective (by simpa using h2))
  refine ⟨φ * PowerSeries.C (toLexHom (letterHom q))⁻¹, ?_⟩
  rw [map_div₀, hι, hι, hφ, hq1, map_mul, HahnSeries.ofPowerSeries_C, div_eq_mul_inv, map_inv₀]

theorem inverse_entry_regular {n : Type*} [Fintype n] [DecidableEq n]
    (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p)
    (A : Matrix n n Lambda) (hdet : A.det ≠ 0) (hfree : b ∉ A.det.vars) (i j : n) :
    ∃ φ : PowerSeries KK,
      ι ((A.map (algebraMap Lambda F))⁻¹ i j) = HahnSeries.ofPowerSeries ℤ KK φ := by
  have hF : (A.map (algebraMap Lambda F))⁻¹ i j =
      algebraMap Lambda F (A.adjugate i j) / algebraMap Lambda F A.det := by
    have hd : (A.map (algebraMap Lambda F)).det = algebraMap Lambda F A.det := by
      have := RingHom.map_det (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply] at this
      exact this.symm
    have hadj : (A.map (algebraMap Lambda F)).adjugate = (A.adjugate).map (algebraMap Lambda F) := by
      have := RingHom.map_adjugate (algebraMap Lambda F) A
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
      exact this.symm
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hd, hadj,
      Matrix.map_apply, div_eq_inv_mul]
  rw [hF]
  exact regular_quotient ι b c hι _ _ hfree hdet

/-- The Laurent series that are power series in `T`. -/
def Regular (f : LaurentSeries KK) : Prop := f ∈ (HahnSeries.ofPowerSeries ℤ KK).range

theorem Regular.add {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  add_mem hf hg

theorem Regular.mul {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) : Regular (f * g) :=
  mul_mem hf hg

theorem Regular.sub {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) : Regular (f - g) :=
  sub_mem hf hg

theorem regular_of_expand (b : ℕ+) (c : KK) (p : Lambda) : Regular (expandHom b c p) :=
  ⟨(expandHom_regular b c p).choose, (expandHom_regular b c p).choose_spec.symm⟩

/-- **The exterior gauge is regular**: the coefficients of `U = 1 - L H` are regular when the
entries of `L` and the coefficients of `H` are. -/
theorem regular_unitU {m : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (H : PowerSeries LambdaField)
    (hL : ∀ i j, Regular (ι (L i j))) (hH : ∀ j : Fin (m + 1), Regular (ι (PowerSeries.coeff j H)))
    (n : ℕ) (hn : n < m + 1) : Regular (ι (PowerSeries.coeff n (unitU m L H))) := by
  have h1 : PowerSeries.coeff n (unitU m L H) =
      (if n = 0 then 1 else 0) - (L *ᵥ coeffVec m H) ⟨n, hn⟩ := by
    rw [unitU, map_sub, PowerSeries.coeff_one, coeff_ofVec_of_lt _ hn]
  rw [h1, map_sub]
  refine Regular.sub ?_ ?_
  · split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_zero]; exact zero_mem _
  · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    exact sum_mem fun j _ => Regular.mul (hL _ _) (hH j)

/-- **The padded inverse of a selected square is regular**, when the determinant of the square is
nonzero and free of the pole letter. -/
theorem paddedInv_regular {m : ℕ} {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (AΛ : Matrix (Fin (m + 1)) (Fin (m + 1)) Lambda)
    (ι : LambdaField →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c p)
    (u v : ι' → Fin (m + 1)) (hu : Function.Injective u) (hv : Function.Injective v)
    (hdet : (Matrix.of fun i j => AΛ (u i) (v j)).det ≠ 0)
    (hfree : b ∉ (Matrix.of fun i j => AΛ (u i) (v j)).det.vars) (c' i : Fin (m + 1)) :
    Regular (ι (paddedInv (AΛ.map (algebraMap Lambda LambdaField)) (selectEquiv u v hu hv) c' i)) := by
  by_cases hc : c' ∈ Finset.univ.image v
  · by_cases hi : i ∈ Finset.univ.image u
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
      rw [paddedInv_apply_select _ u v hu hv]
      obtain ⟨φ, hφ⟩ := inverse_entry_regular (F := LambdaField) ι b c hι
        (Matrix.of fun i j => AΛ (u i) (v j)) hdet hfree j i'
      refine ⟨φ, hφ.symm.trans ?_⟩
      rfl
    · have : paddedInv (AΛ.map (algebraMap Lambda LambdaField)) (selectEquiv u v hu hv) c' i = 0 := by
        simp only [paddedInv, Matrix.of_apply, dif_pos hc, dif_neg hi]
      rw [this, map_zero]; exact zero_mem _
  · have : paddedInv (AΛ.map (algebraMap Lambda LambdaField)) (selectEquiv u v hu hv) c' i = 0 := by
      simp only [paddedInv, Matrix.of_apply, dif_neg hc]
    rw [this, map_zero]; exact zero_mem _

/-- The inverse of a series with constant term one and regular coefficients has regular
coefficients. -/
theorem regular_inv_coeff (ι : LambdaField →+* LaurentSeries KK) (U : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U = 1) (hU : ∀ n, Regular (ι (PowerSeries.coeff n U))) :
    ∀ n, Regular (ι (PowerSeries.coeff n U⁻¹)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, h0]
    split_ifs with hn
    · rw [inv_one, map_one]; exact one_mem _
    · rw [inv_one, neg_mul, one_mul, map_neg, map_sum]
      refine neg_mem (sum_mem fun x hx => ?_)
      split_ifs with hx2
      · rw [map_mul]
        exact Regular.mul (hU _) (ih _ hx2)
      · rw [map_zero]; exact zero_mem _

end SkewRestorationClock.Operators
