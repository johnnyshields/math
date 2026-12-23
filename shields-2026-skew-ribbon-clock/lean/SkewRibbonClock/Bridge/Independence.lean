/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Bridge.Eval

/-!
# The coordinates `v_i` of the boundary pair

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary` (`eq:coordinates`).

For a cut set `F ⊆ {1, …, N-1}` and values `v_i` in a commutative ring `K`, put
`U = 1 - ∑_{i ∈ F} v_i z^i`, `V = 1 - ∑_{0<i<N, i ∉ F} v_i z^i` and `H = V / U`
(`coordU`, `coordV`, `coordH`; these are the evaluations of the series `Aser`, `Vser`, `Hser`
over `ℤ[v_1, v_2, …]` at the values `v`).

* Arbitrary values give a solution: `U` is the boundary solution for `H` and `F`, and the terminal
  coefficient `[z^N] (H U) = [z^N] V` vanishes (`isBoundary_coord`, `coeff_last_coord`).
* Conversely, a series `H` with constant term one, a boundary solution `U` for `F` and vanishing
  terminal coefficient determine the values `v_i`, namely the negated coefficients of `U` at the
  cuts and of `H U` at the noncuts (`coords`), and then `U`, `H U` and `H` agree with
  `coordU`, `coordV` and `coordH` modulo `z^{N+1}` (`recover`).
* The values are determined by `H` modulo `z^{N+1}` (`coordinates_unique`) and read back from the
  series they define (`coords_coordH`).

Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonAYB SkewRibbonCoarsenings MvPolynomial Finset

section Coordinates

variable {K : Type*} [CommRing K] (N : ℕ) (F : Finset ℕ)

/-- The evaluation of `ℤ[v_1, v_2, …]` at the values `v`. -/
noncomputable def evV (v : ℕ → K) : VRing →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) v

/-- `U = 1 - ∑_{i ∈ F} v_i z^i`. -/
noncomputable def coordU (v : ℕ → K) : PowerSeries K := PowerSeries.map (evV v) (Aser F)

/-- `V = 1 - ∑_{0<i<N, i ∉ F} v_i z^i`. -/
noncomputable def coordV (v : ℕ → K) : PowerSeries K := PowerSeries.map (evV v) (Vser N F)

/-- `H = V / U`. -/
noncomputable def coordH (v : ℕ → K) : PowerSeries K := PowerSeries.map (evV v) (Hser N F)

variable {N F}

theorem coeff_coordU (v : ℕ → K) (k : ℕ) :
    PowerSeries.coeff k (coordU F v) = if k = 0 then 1 else if k ∈ F then -v k else 0 := by
  simp only [coordU, Aser, PowerSeries.coeff_map, PowerSeries.coeff_mk, serA]
  split_ifs <;> simp [evV]

theorem coeff_coordV (v : ℕ → K) (k : ℕ) :
    PowerSeries.coeff k (coordV N F v) =
      if k = 0 then 1 else if k < N ∧ k ∉ F then -v k else 0 := by
  simp only [coordV, Vser, PowerSeries.coeff_map, PowerSeries.coeff_mk, serV]
  split_ifs <;> simp [evV]

theorem constantCoeff_coordH (v : ℕ → K) : PowerSeries.constantCoeff (coordH N F v) = 1 := by
  rw [coordH, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Hser, map_one]

theorem coordH_mul_coordU (v : ℕ → K) : coordH N F v * coordU F v = coordV N F v := by
  rw [coordH, coordU, coordV, ← map_mul, Hser_mul_Aser]

/-- Any series that agrees with `H` modulo `z^{N+1}` has `U` as a boundary solution for `F`
(the cut equations at `k < N` involve the coefficients of `H` up to `k` only). -/
theorem isBoundary_coord_of_congr (hF : IsCutSet N F) (v : ℕ → K) {η : PowerSeries K}
    (hη : ∀ k ≤ N, PowerSeries.coeff k η = PowerSeries.coeff k (coordH N F v)) :
    IsBoundary N η F (coordU F v) where
  zero := by simp [coeff_coordU]
  proper := fun i hi _ hiF => by simp [coeff_coordU, hi.ne', hiF]
  cut := fun k hk => by
    have hk' := Finset.mem_Ioo.mp (hF hk)
    rw [coeff_mul_congr k (fun j hj => hη j (by omega)) (fun _ _ => rfl), coordH_mul_coordU,
      coeff_coordV]
    simp [hk'.1.ne', hk]

/-- **`eq:coordinates`, forward.**  Arbitrary values `v_i` give a boundary solution `U` for
`H = V / U`.  Not consumed downstream: the chain evaluates in `ℤ[v]` through `evH_Rvec`. -/
theorem isBoundary_coord (hF : IsCutSet N F) (v : ℕ → K) :
    IsBoundary N (coordH N F v) F (coordU F v) :=
  isBoundary_coord_of_congr hF v fun _ _ => rfl

/-- The terminal equation for arbitrary values: `[z^N] (H U) = [z^N] V = 0`. -/
theorem coeff_last_coord (hN : 0 < N) (v : ℕ → K) :
    PowerSeries.coeff N (coordH N F v * coordU F v) = 0 := by
  rw [coordH_mul_coordU, coeff_coordV]
  simp [hN.ne']

/-- The values `v_i` of a pair `(H, U)`: minus the coefficient of `U` at a cut and of `H U` at a
noncut. -/
noncomputable def coords (F : Finset ℕ) (η U : PowerSeries K) (i : ℕ) : K :=
  if i ∈ F then -PowerSeries.coeff i U else -PowerSeries.coeff i (η * U)

/-- The values are read back from the series they define, from any `H` agreeing with the
coordinate series modulo `z^{N+1}`. -/
theorem coords_coordH (v : ℕ → K) {η : PowerSeries K}
    (hη : ∀ k ≤ N, PowerSeries.coeff k η = PowerSeries.coeff k (coordH N F v)) :
    ∀ i ∈ Finset.Ioo 0 N, coords F η (coordU F v) i = v i := by
  intro i hi
  have hi' := Finset.mem_Ioo.mp hi
  by_cases hiF : i ∈ F
  · simp [coords, hiF, coeff_coordU, hi'.1.ne']
  · rw [coords]
    simp only [hiF, ↓reduceIte]
    rw [coeff_mul_congr i (fun j hj => hη j (by omega)) (fun _ _ => rfl), coordH_mul_coordU,
      coeff_coordV]
    simp [hi'.1.ne', hi'.2, hiF]

/-- **`eq:coordinates`, converse.**  A series `H` with constant term one, a boundary solution `U`
for `F`, and vanishing terminal coefficient `[z^N] (H U)` are given modulo `z^{N+1}` by
the coordinates `v = coords F H U`: `U = 1 - ∑_{i ∈ F} v_i z^i`,
`H U = 1 - ∑_{0<i<N, i ∉ F} v_i z^i` and `H = V / U`. -/
theorem recover (hN : 0 < N) (hF : IsCutSet N F) {η U : PowerSeries K}
    (hη : PowerSeries.constantCoeff η = 1) (hU : IsBoundary N η F U)
    (hχ : PowerSeries.coeff N (η * U) = 0) :
    (∀ k ≤ N, PowerSeries.coeff k U = PowerSeries.coeff k (coordU F (coords F η U))) ∧
    (∀ k ≤ N, PowerSeries.coeff k (η * U) = PowerSeries.coeff k (coordV N F (coords F η U))) ∧
    (∀ k ≤ N, PowerSeries.coeff k η = PowerSeries.coeff k (coordH N F (coords F η U))) := by
  set v := coords F η U with hv
  have hUc : ∀ k ≤ N, PowerSeries.coeff k U = PowerSeries.coeff k (coordU F v) := by
    intro k hk
    rw [coeff_coordU]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [hU.zero]
    · by_cases hkF : k ∈ F
      · simp [hk0.ne', hkF, hv, coords]
      · simp [hk0.ne', hkF, hU.proper k hk0 hk hkF]
  have hVc : ∀ k ≤ N, PowerSeries.coeff k (η * U) = PowerSeries.coeff k (coordV N F v) := by
    intro k hk
    rw [coeff_coordV]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : PowerSeries.constantCoeff U = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hU.zero
      simp [h0, hη]
    · by_cases hkF : k ∈ F
      · have := hU.cut k hkF
        have hkN := (Finset.mem_Ioo.mp (hF hkF)).2
        simp [hk0.ne', hkF, this]
      · by_cases hkN : k < N
        · simp [hk0.ne', hkF, hkN, hv, coords]
        · have : k = N := by omega
          subst this
          simp [hk0.ne', hχ]
  refine ⟨hUc, hVc, ?_⟩
  have hB : PowerSeries.constantCoeff (coordU F v) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coordU]; simp
  have hD := coeff_eq_zero_of_mul_eq_zero (N := N) (B := coordU F v) (D := η - coordH N F v) hB
    (fun i hi => by
      rw [mul_sub, map_sub, mul_comm (coordU F v) η, mul_comm (coordU F v) (coordH N F v),
        coordH_mul_coordU, coeff_mul_congr i (fun _ _ => rfl) (fun j hj => (hUc j (by omega)).symm),
        hVc i hi, sub_self])
  intro k hk
  have := hD k hk
  rw [map_sub] at this
  exact sub_eq_zero.mp this

/-- **`eq:coordinates`, uniqueness.**  The values `v_i`, `0 < i < N`, are determined by `H` modulo
`z^{N+1}`.  Not consumed downstream; it is the uniqueness half of `recover`. -/
theorem coordinates_unique (hF : IsCutSet N F) {η : PowerSeries K} {v v' : ℕ → K}
    (hv : ∀ k ≤ N, PowerSeries.coeff k η = PowerSeries.coeff k (coordH N F v))
    (hv' : ∀ k ≤ N, PowerSeries.coeff k η = PowerSeries.coeff k (coordH N F v')) :
    ∀ i ∈ Finset.Ioo 0 N, v i = v' i := by
  intro i hi
  have hη0 : PowerSeries.constantCoeff η = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hv 0 (Nat.zero_le _),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_coordH]
  have hu := IsBoundary.coeff_eq hη0 (isBoundary_coord_of_congr hF v hv)
    (isBoundary_coord_of_congr hF v' hv')
  have hi' := Finset.mem_Ioo.mp hi
  rw [← coords_coordH v hv i hi, ← coords_coordH v' hv' i hi, coords]
  by_cases hiF : i ∈ F
  · simp only [coords, hiF, ↓reduceIte]
    rw [hu i hi'.2.le]
  · simp only [coords, hiF, ↓reduceIte]
    rw [coeff_mul_congr i (fun _ _ => rfl) (fun j hj => hu j (by omega))]

end Coordinates

end SkewRibbonClock
