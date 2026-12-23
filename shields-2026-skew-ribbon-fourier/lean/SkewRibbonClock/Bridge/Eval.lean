/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Bridge/Eval.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Setting
import SkewRibbonClock.Bridge.Boundary

/-!
# Evaluating the boundary series in the coordinates `v_i`

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary`
(`eq:coordinates`, `eq:recurrence`, `lem:boundary-product`).

Fix a cut set `F ⊆ {1, …, N-1}`.  Put `A = 1 - ∑_{k ∈ F} v_k z^k`,
`V = 1 - ∑_{k ∉ F, 0<k<N} v_k z^k` and `H = V / A` as power series over `ℤ[v_1, v_2, …]`.
The ring homomorphism `evH` sends the generator `h_j` of `Λ_ℤ` to `[z^j] H`.
For any cut list `U` with cut set `W`, `evH` carries the boundary vector `R_U`
to `A · (1 + Z)` modulo `z^{N+1}`,
where `Z = ∑ zp F W k z^k` (`evH_Rvec`); this follows from the uniqueness of the boundary solution
(`SkewRibbonClock.IsBoundary.coeff_eq`) and the recurrence `eq:recurrence`, which says exactly
that `A (1 + Z)` vanishes at the noncuts of `W` and `V (1 + Z)` at the cuts of `W`
(`isBoundary_A_mul`).  Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonAYB SkewRibbonCoarsenings MvPolynomial Finset

section Split

variable {R : Type*} [CommRing R]

/-- The coefficient of `P · (1 + Z)` for `Z_0 = 0`, split into its end and middle terms. -/
theorem coeff_mk_mul_one_add (p z : ℕ → R) (hz : z 0 = 0) {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff k (PowerSeries.mk p * (1 + PowerSeries.mk z)) =
      p k + (p 0 * z k + ∑ a ∈ Finset.Ioo 0 k, p a * z (k - a)) := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  congr 1
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p a * z b) k,
    Finset.sum_range_succ, Nat.sub_self, hz, mul_zero, add_zero]
  have hr : Finset.range k = insert 0 (Finset.Ioo 0 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hr, Finset.sum_insert (by simp), Nat.sub_zero]

end Split

section Words

variable (N : ℕ) (F : Finset ℕ)

/-- The coefficients of `A = 1 - ∑_{k ∈ F} v_k z^k`. -/
noncomputable def serA (k : ℕ) : VRing := if k = 0 then 1 else if k ∈ F then -X k else 0

/-- The coefficients of `V = 1 - ∑_{0<k<N, k ∉ F} v_k z^k`. -/
noncomputable def serV (k : ℕ) : VRing :=
  if k = 0 then 1 else if k < N ∧ k ∉ F then -X k else 0

/-- `A` as a power series. -/
noncomputable def Aser : PowerSeries VRing := PowerSeries.mk (serA F)

/-- `V` as a power series. -/
noncomputable def Vser : PowerSeries VRing := PowerSeries.mk (serV N F)

theorem constantCoeff_Aser : PowerSeries.constantCoeff (Aser F) = 1 := by
  simp [Aser, serA]

theorem constantCoeff_Vser : PowerSeries.constantCoeff (Vser N F) = 1 := by
  simp [Vser, serV]

/-- `H = V / A`, computed with the division-free inverse of the unit series `A`. -/
noncomputable def Hser : PowerSeries VRing :=
  Vser N F * PowerSeries.invOfUnit (Aser F) 1

theorem constantCoeff_Hser : PowerSeries.constantCoeff (Hser N F) = 1 := by
  simp [Hser, constantCoeff_Vser]

theorem Hser_mul_Aser : Hser N F * Aser F = Vser N F := by
  have h := PowerSeries.mul_invOfUnit (Aser F) 1 (by simpa using constantCoeff_Aser F)
  rw [Hser, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), h, mul_one]

/-- The solution of `eq:recurrence` for `F` against `W` as a power series. -/
noncomputable def Zser (W : Finset ℕ) : PowerSeries VRing := PowerSeries.mk (zp F W)

theorem coeff_A_noncut (W : Finset ℕ) {k : ℕ} (hk : 0 < k) (hkW : k ∉ W) :
    PowerSeries.coeff k (Aser F * (1 + Zser F W)) = 0 := by
  unfold Aser Zser
  rw [coeff_mk_mul_one_add _ _ (zp_zero F W) hk, zp_rec F W hk]
  have h0 : serA F 0 = 1 := by simp [serA]
  have hs : ∀ a ∈ Finset.Ioo 0 k,
      (if sgn F a ≠ sgn W k then X a * zp F W (k - a) else 0) + serA F a * zp F W (k - a) = 0 := by
    intro a ha
    have ha' := (Finset.mem_Ioo.mp ha).1
    simp only [serA, sgn, hkW, if_false, show a ≠ 0 by omega]
    split_ifs <;> simp_all
  have hsum := Finset.sum_eq_zero hs
  rw [Finset.sum_add_distrib] at hsum
  have hd : serA F k + (if sgn F k ≠ sgn W k then (X k : VRing) else 0) = 0 := by
    simp only [serA, sgn, hkW, if_false, show k ≠ 0 by omega]
    split_ifs <;> simp_all
  rw [h0, one_mul]
  linear_combination hd + hsum

theorem coeff_V_cut (W : Finset ℕ) {k : ℕ} (hk : 0 < k) (hkN : k < N) (hkW : k ∈ W) :
    PowerSeries.coeff k (Vser N F * (1 + Zser F W)) = 0 := by
  unfold Vser Zser
  rw [coeff_mk_mul_one_add _ _ (zp_zero F W) hk, zp_rec F W hk]
  have h0 : serV N F 0 = 1 := by simp [serV]
  have hs : ∀ a ∈ Finset.Ioo 0 k,
      (if sgn F a ≠ sgn W k then X a * zp F W (k - a) else 0) +
        serV N F a * zp F W (k - a) = 0 := by
    intro a ha
    have ha' := Finset.mem_Ioo.mp ha
    simp only [serV, sgn, hkW, if_true, show a ≠ 0 by omega, show a < N by omega, true_and]
    split_ifs <;> simp_all
  have hsum := Finset.sum_eq_zero hs
  rw [Finset.sum_add_distrib] at hsum
  have hd : serV N F k + (if sgn F k ≠ sgn W k then (X k : VRing) else 0) = 0 := by
    simp only [serV, sgn, hkW, if_true, show k ≠ 0 by omega, hkN, true_and]
    split_ifs <;> simp_all
  rw [h0, one_mul]
  linear_combination hd + hsum

end Words


section Eval

variable {N : ℕ} {F : Finset ℕ}

/-- `A (1 + Z)` is the boundary solution for `W`, relative to `H = V / A`. -/
theorem isBoundary_A_mul (W : Finset ℕ) (hW : IsCutSet N W) :
    IsBoundary N (Hser N F) W (Aser F * (1 + Zser F W)) where
  zero := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [constantCoeff_Aser, Zser, zp_zero]
  proper := fun i hi _ hiW => by
    rw [coeff_A_noncut F W hi hiW]
  cut := fun k hk => by
    have hk' := Finset.mem_Ioo.mp (hW hk)
    rw [← mul_assoc, Hser_mul_Aser, coeff_V_cut N F W hk'.1 hk'.2 hk]

/-- The ring homomorphism `Λ_ℤ → ℤ[v]` sending `h_j` to `[z^j] (V / A)`. -/
noncomputable def evH (N : ℕ) (F : Finset ℕ) : Lam →+* VRing :=
  MvPolynomial.eval₂Hom (Int.castRingHom VRing)
    fun p : ℕ+ => PowerSeries.coeff (p : ℕ) (Hser N F)

theorem evH_hgen (j : ℕ) : evH N F (hgen j) = PowerSeries.coeff j (Hser N F) := by
  by_cases hj : 0 < j
  · rw [hgen, dif_pos hj, evH, MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂_X _ _ _
  · have : j = 0 := by omega
    subst this
    simp [hgen, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Hser]

theorem map_evH_mk_hgen :
    PowerSeries.map (evH N F) (PowerSeries.mk hgen) = Hser N F := by
  ext j
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, evH_hgen]

/-- `R_U` evaluates to `A (1 + Z)` modulo `z^{N+1}`, for `Z` the recurrence solution of `F`
against the cut set of `U`. -/
theorem evH_Rvec (U : CutList N) :
    ∀ i ≤ N, evH N F (serExt (Rvec hgen U) i) =
      PowerSeries.coeff i (Aser F * (1 + Zser F (cutSetOf U))) := by
  intro i hi
  have h1 := (Rvec_isBoundary hgen hgen_zero U).map (evH N F)
  rw [map_evH_mk_hgen] at h1
  have h2 := isBoundary_A_mul (F := F) (cutSetOf U) (isCutSet_cutSetOf U)
  have := IsBoundary.coeff_eq (constantCoeff_Hser N F) h1 h2 i hi
  rw [← this, PowerSeries.coeff_map]
  simp [ser]

end Eval


section Product

variable {N : ℕ}

theorem zp_self (F : Finset ℕ) (k : ℕ) : zp F F k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact zp_zero F F
    · rw [zp_rec F F hk]
      simp only [ne_eq, not_true_eq_false, if_false, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_Ioo.mp hj
      rw [ih (k - j) (by omega)]
      simp

/-- A ring homomorphism commutes with the product of coefficient columns. -/
theorem map_serMul {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (u v : Fin (N + 1) → K) (i : Fin (N + 1)) :
    f (serMul u v i) =
      PowerSeries.coeff (i : ℕ) (PowerSeries.map f (ser u) * PowerSeries.map f (ser v)) := by
  rw [serMul_apply, ← map_mul, PowerSeries.coeff_map]

/-- The evaluated product `R_U R_{U'}` modulo `z^{N+1}`. -/
theorem evH_serMul_Rvec (F : Finset ℕ) (U U' : CutList N) (i : Fin (N + 1)) :
    evH N F (serMul (Rvec hgen U) (Rvec hgen U') i) =
      PowerSeries.coeff (i : ℕ) ((Aser F * (1 + Zser F (cutSetOf U))) *
        (Aser F * (1 + Zser F (cutSetOf U')))) := by
  rw [map_serMul]
  refine coeff_mul_congr _ (fun j hj => ?_) (fun j hj => ?_)
  · rw [PowerSeries.coeff_map]
    simp only [ser, PowerSeries.coeff_mk]
    exact evH_Rvec U j (by have := i.isLt; omega)
  · rw [PowerSeries.coeff_map]
    simp only [ser, PowerSeries.coeff_mk]
    exact evH_Rvec U' j (by have := i.isLt; omega)

/-- Canceling a series with constant coefficient one modulo `z^{N+1}`. -/
theorem coeff_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] {B D : PowerSeries R}
    (hB : PowerSeries.constantCoeff B = 1) (h : ∀ i ≤ N, PowerSeries.coeff i (B * D) = 0) :
    ∀ i ≤ N, PowerSeries.coeff i D = 0 := by
  have hdvd : (PowerSeries.X : PowerSeries R) ^ (N + 1) ∣ B * D :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => h m (by omega)
  have hinv := PowerSeries.invOfUnit_mul B 1 (by simpa using hB)
  have : (PowerSeries.X : PowerSeries R) ^ (N + 1) ∣ D := by
    have h2 := hdvd.mul_left (PowerSeries.invOfUnit B 1)
    rwa [← mul_assoc, hinv, one_mul] at h2
  intro i hi
  exact PowerSeries.X_pow_dvd_iff.mp this i (by omega)

/-- The coefficient of `(1 + Z)(1 + Z')` for `Z_0 = Z'_0 = 0` in positive degree. -/
theorem coeff_one_add_mul_one_add (z z' : ℕ → VRing) (hz : z 0 = 0) (hz' : z' 0 = 0) {k : ℕ}
    (hk : 0 < k) :
    PowerSeries.coeff k ((1 + PowerSeries.mk z) * (1 + PowerSeries.mk z')) =
      z k + z' k + ∑ a ∈ Finset.Ioo 0 k, z a * z' (k - a) := by
  rw [add_mul, one_mul, map_add, coeff_mk_mul_one_add z z' hz' hk, map_add, PowerSeries.coeff_one,
    if_neg hk.ne', PowerSeries.coeff_mk, hz, zero_mul, zero_add, zero_add]
  ring

end Product

end SkewRibbonClock
