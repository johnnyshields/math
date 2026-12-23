/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Bridge.Eval

/-!
# The product of boundary series with `h_0` an invertible indeterminate

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary`
(`lem:boundary-product`, `eq:boundary-product`, `eq:terminal`).

For a cut set `D ⊆ {1, …, N-1}` and `H = ∑ h_i z^i` with `h_0` a unit, the series `U_D` is the
boundary solution `IsBoundary N H D U_D`; it exists (`exists_isBoundary`) and is unique modulo
`z^{N+1}` (`IsBoundary.coeff_eq_of_isUnit`).  Scaling `H` by a unit does not change the
boundary solutions (`isBoundary_smul_iff`), so the case of a unit `h_0` reduces to `h_0 = 1`,
where the copied `product_eq` and `chi_eq_of_ribbon_eq` apply after the ring homomorphism
`Λ_ℤ → K`, `h_j ↦ h_j / h_0`.  The terminal coefficient `χ_D = [z^N] (H U_D)` is the bordered
determinant `chi` of the copied matrix layer (`chi_eq_coeff`).

`boundary_product` is the lemma for every commutative ring `K` and every sequence `h` with `h 0` a
unit; `boundary_product_universal` is its instance for the universal ring
`ℤ[h_0^{±1}, h_1, h_2, …]`.  Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonAYB SkewRibbonCoarsenings Finset

section Scaling

variable {K : Type*} [CommRing K]

/-- Scaling `H` by a unit does not change the boundary solutions. -/
theorem isBoundary_smul_iff {N : ℕ} {η R : PowerSeries K} {S : Finset ℕ} {c : K}
    (hc : IsUnit c) : IsBoundary N (c • η) S R ↔ IsBoundary N η S R := by
  constructor
  · intro h
    refine ⟨h.zero, h.proper, fun k hk => ?_⟩
    have := h.cut k hk
    rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul] at this
    exact hc.mul_right_eq_zero.mp this
  · intro h
    refine ⟨h.zero, h.proper, fun k hk => ?_⟩
    rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, h.cut k hk, mul_zero]

/-- The boundary solution is unique modulo `z^{N+1}` when `h_0` is a unit. -/
theorem IsBoundary.coeff_eq_of_isUnit {N : ℕ} {η R R' : PowerSeries K} {S : Finset ℕ}
    (hη : IsUnit (PowerSeries.constantCoeff η)) (hR : IsBoundary N η S R)
    (hR' : IsBoundary N η S R') : ∀ i ≤ N, PowerSeries.coeff i R = PowerSeries.coeff i R' := by
  obtain ⟨c, hc⟩ := hη.exists_left_inv
  have hcu : IsUnit c := IsUnit.of_mul_eq_one (PowerSeries.constantCoeff η) hc
  refine IsBoundary.coeff_eq (η := c • η) ?_ ((isBoundary_smul_iff hcu).mpr hR)
    ((isBoundary_smul_iff hcu).mpr hR')
  simp [hc]

/-- The boundary solution exists when `h_0` is a unit. -/
theorem exists_isBoundary {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {h : ℕ → K}
    (hu : IsUnit (h 0)) : ∃ R, IsBoundary N (PowerSeries.mk h) S R := by
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  have hcu : IsUnit c := IsUnit.of_mul_eq_one (h 0) hc
  have hmk : PowerSeries.mk (fun j => c * h j) = c • PowerSeries.mk h := by
    ext n; simp
  have hB := Rvec_isBoundary (fun j => c * h j) hc (CutList.ofFinset N S hS)
  rw [cutSetOf_ofFinset, hmk] at hB
  exact ⟨_, (isBoundary_smul_iff hcu).mp hB⟩

end Scaling

section Terminal

variable {K : Type*} [CommRing K] {N : ℕ}

/-- If `R` is the boundary solution for `S` and `L` the one for the reflected set, the terminal
coefficient of `η R L` is the one of `η R`. -/
theorem coeff_last_mul_pair {η R L : PowerSeries K} {S : Finset ℕ} (hS : IsCutSet N S)
    (hR : IsBoundary N η S R) (hL : IsBoundary N η (revCuts N S) L) :
    PowerSeries.coeff N (η * (R * L)) = PowerSeries.coeff N (η * R) := by
  rw [← mul_assoc, PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (N, 0)]
  · simp [hL.zero]
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hb : 0 < p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | h0
      · exfalso; apply hne; ext <;> simp <;> omega
      · exact h0
    by_cases hmem : p.2 ∈ revCuts N S
    · obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hmem
      have hxN := (Finset.mem_Ioo.mp (hS hx)).2
      have : p.1 = x := by omega
      rw [this, hR.cut x hx, zero_mul]
    · rw [hL.proper p.2 hb (by omega) hmem, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

/-- The bordered determinant is the terminal coefficient `[z^N] (H R_U)`. -/
theorem chi_eq_coeff (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    chi h U = PowerSeries.coeff N (PowerSeries.mk h * ser (Rvec h U)) := by
  have hR := Rvec_isBoundary h h0 U
  have hL : IsBoundary N (PowerSeries.mk h) (revCuts N (cutSetOf U)) (ser (Lvec h U)) := by
    have := Rvec_isBoundary h h0 U.rev
    rwa [cutSetOf_rev] at this
  have e1 := terminal_coeff h0 U
  rw [serMul_apply, Fin.val_last] at e1
  rw [← e1]
  have e2 : PowerSeries.coeff N (ser (N := N) (hFull h) * ser (serMul (Rvec h U) (Lvec h U))) =
      PowerSeries.coeff N (PowerSeries.mk h * (ser (Rvec h U) * ser (Lvec h U))) := by
    refine coeff_mul_congr N (fun j hj => ?_) (fun j hj => ?_)
    · simp [ser, serExt, hFull, show j < N + 1 by omega]
    · have := serMul_apply (Rvec h U) (Lvec h U) ⟨j, by omega⟩
      have h3 := coeff_ser (serMul (Rvec h U) (Lvec h U)) ⟨j, by omega⟩
      simp only at this h3
      rw [h3, this]
  rw [e2]
  exact coeff_last_mul_pair (isCutSet_cutSetOf U) hR hL

end Terminal

section Product

/-- **`lem:boundary-product`, with `h_0` free.**  Let `K` be a commutative ring and `h_0, h_1, …`
elements of `K` with `h_0` a unit, `H = ∑ h_i z^i`.  For cut sets `F, G` of weight `N` with equal
ribbon Schur functions, let `U_F, U_G` be the boundary solutions for the cuts and `U_{F*}, U_{G*}`
those for the reflected cuts.  Then `χ_F = χ_G`, where `χ_D = [z^N] (H U_D)`, and
`U_F U_{F*} = U_G U_{G*}` modulo `z^{N+1}`.  The solutions exist and are unique modulo `z^{N+1}`
(`exists_isBoundary`, `IsBoundary.coeff_eq_of_isUnit`).

Nothing downstream consumes this form: it states the paper's lemma.  The chain to
`consistent_of_G_eq` applies the copied `product_eq` at `h_0 = 1`, which is the case `h 0 = 1`
here. -/
theorem boundary_product {N : ℕ} (hN : 0 < N) {F G : Finset ℕ} (hF : IsCutSet N F)
    (hG : IsCutSet N G) (hs : ribbon N F = ribbon N G) {K : Type*} [CommRing K] (h : ℕ → K)
    (hu : IsUnit (h 0)) {UF UF' UG UG' : PowerSeries K}
    (hUF : IsBoundary N (PowerSeries.mk h) F UF)
    (hUF' : IsBoundary N (PowerSeries.mk h) (revCuts N F) UF')
    (hUG : IsBoundary N (PowerSeries.mk h) G UG)
    (hUG' : IsBoundary N (PowerSeries.mk h) (revCuts N G) UG') :
    PowerSeries.coeff N (PowerSeries.mk h * UF) = PowerSeries.coeff N (PowerSeries.mk h * UG) ∧
      ∀ i ≤ N, PowerSeries.coeff i (UF * UF') = PowerSeries.coeff i (UG * UG') := by
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  have hcu : IsUnit c := IsUnit.of_mul_eq_one (h 0) hc
  set h' : ℕ → K := fun j => c * h j with hh'
  have h'0 : h' 0 = 1 := hc
  have hmk : PowerSeries.mk h' = c • PowerSeries.mk h := by
    ext n; simp [h']
  have hη : PowerSeries.constantCoeff (PowerSeries.mk h') = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; exact h'0
  let φ : Lam →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) fun p : ℕ+ => h' p
  have hφ : ∀ j, φ (hgen j) = h' j := by
    intro j
    by_cases hj : 0 < j
    · have e : hgen j = MvPolynomial.X ⟨j, hj⟩ := by simp [hgen, hj]
      rw [e]; exact MvPolynomial.eval₂_X _ _ _
    · have : j = 0 := by omega
      subst this
      simp [hgen, h'0]
  have hmapH : PowerSeries.map φ (PowerSeries.mk hgen) = PowerSeries.mk h' := by
    ext j; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hφ]
  have bR : ∀ (S : Finset ℕ) (hS : IsCutSet N S),
      IsBoundary N (PowerSeries.mk h') S
        (PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N S hS)))) := by
    intro S hS
    have := (Rvec_isBoundary hgen hgen_zero (CutList.ofFinset N S hS)).map φ
    rwa [cutSetOf_ofFinset, hmapH] at this
  have bL : ∀ (S : Finset ℕ) (hS : IsCutSet N S),
      IsBoundary N (PowerSeries.mk h') (revCuts N S)
        (PowerSeries.map φ (ser (Lvec hgen (CutList.ofFinset N S hS)))) := by
    intro S hS
    have := (Rvec_isBoundary hgen hgen_zero (CutList.ofFinset N S hS).rev).map φ
    rwa [cutSetOf_rev, cutSetOf_ofFinset, hmapH] at this
  have sc : ∀ (S : Finset ℕ) (U : PowerSeries K), IsBoundary N (PowerSeries.mk h) S U →
      IsBoundary N (PowerSeries.mk h') S U := fun S U hU => by
    rw [hmk]; exact (isBoundary_smul_iff hcu).mpr hU
  have eF := IsBoundary.coeff_eq hη (sc _ _ hUF) (bR F hF)
  have eF' := IsBoundary.coeff_eq hη (sc _ _ hUF') (bL F hF)
  have eG := IsBoundary.coeff_eq hη (sc _ _ hUG) (bR G hG)
  have eG' := IsBoundary.coeff_eq hη (sc _ _ hUG') (bL G hG)
  constructor
  · -- terminal coefficients
    have hχ := chi_eq_of_ribbon_eq hN hF hG hs
    rw [chi_eq_coeff hgen hgen_zero, chi_eq_coeff hgen hgen_zero] at hχ
    have m : ∀ (S : Finset ℕ) (hS : IsCutSet N S),
        φ (PowerSeries.coeff N (PowerSeries.mk hgen * ser (Rvec hgen (CutList.ofFinset N S hS)))) =
          PowerSeries.coeff N (PowerSeries.mk h' *
            PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N S hS)))) := by
      intro S hS
      rw [← hmapH, ← map_mul, PowerSeries.coeff_map]
    have hχ' := congrArg φ hχ
    rw [m, m] at hχ'
    have key : ∀ (U : PowerSeries K) (S : Finset ℕ) (hS : IsCutSet N S),
        (∀ i ≤ N, PowerSeries.coeff i U =
          PowerSeries.coeff i (PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N S hS))))) →
        PowerSeries.coeff N (PowerSeries.mk h' * U) =
          PowerSeries.coeff N (PowerSeries.mk h' *
            PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N S hS)))) :=
      fun U S hS e => coeff_mul_congr N (fun _ _ => rfl) e
    rw [← key UF F hF eF, ← key UG G hG eG, hmk, smul_mul_assoc, smul_mul_assoc,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul] at hχ'
    exact hcu.mul_left_cancel hχ'
  · intro i hi
    have hprod := product_eq hN hF hG hs
    have e : φ (serMul (Rvec hgen (CutList.ofFinset N F hF))
          (Lvec hgen (CutList.ofFinset N F hF)) ⟨i, by omega⟩) =
        φ (serMul (Rvec hgen (CutList.ofFinset N G hG))
          (Lvec hgen (CutList.ofFinset N G hG)) ⟨i, by omega⟩) := by rw [hprod]
    rw [map_serMul, map_serMul] at e
    have l1 : PowerSeries.coeff i (UF * UF') =
        PowerSeries.coeff i (PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N F hF))) *
          PowerSeries.map φ (ser (Lvec hgen (CutList.ofFinset N F hF)))) :=
      coeff_mul_congr i (fun j hj => eF j (by omega)) (fun j hj => eF' j (by omega))
    have l2 : PowerSeries.coeff i (UG * UG') =
        PowerSeries.coeff i (PowerSeries.map φ (ser (Rvec hgen (CutList.ofFinset N G hG))) *
          PowerSeries.map φ (ser (Lvec hgen (CutList.ofFinset N G hG)))) :=
      coeff_mul_congr i (fun j hj => eG j (by omega)) (fun j hj => eG' j (by omega))
    rw [l1, l2]
    exact e

/-- The lemma over the universal ring `ℤ[h_0^{±1}, h_1, h_2, …]`: `h_0` is the invertible
indeterminate and `h_i` the others.  Not consumed downstream; it pins `boundary_product` to the
paper's indeterminate `h_0`. -/
theorem boundary_product_universal {N : ℕ} (hN : 0 < N) {F G : Finset ℕ} (hF : IsCutSet N F)
    (hG : IsCutSet N G) (hs : ribbon N F = ribbon N G) :
    let P := MvPolynomial ℕ ℤ
    let L := Localization.Away (MvPolynomial.X 0 : P)
    let η : PowerSeries L := PowerSeries.mk fun j => algebraMap P L (MvPolynomial.X j)
    ∃ UF UF' UG UG' : PowerSeries L,
      IsBoundary N η F UF ∧ IsBoundary N η (revCuts N F) UF' ∧
      IsBoundary N η G UG ∧ IsBoundary N η (revCuts N G) UG' ∧
      PowerSeries.coeff N (η * UF) = PowerSeries.coeff N (η * UG) ∧
      ∀ i ≤ N, PowerSeries.coeff i (UF * UF') = PowerSeries.coeff i (UG * UG') := by
  intro P L η
  let hh : ℕ → L := fun j => algebraMap P L (MvPolynomial.X j)
  have hu : IsUnit (hh 0) := IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)
  obtain ⟨UF, hUF⟩ := exists_isBoundary (h := hh) hF hu
  obtain ⟨UF', hUF'⟩ := exists_isBoundary (h := hh) (revCuts_isCutSet hF) hu
  obtain ⟨UG, hUG⟩ := exists_isBoundary (h := hh) hG hu
  obtain ⟨UG', hUG'⟩ := exists_isBoundary (h := hh) (revCuts_isCutSet hG) hu
  obtain ⟨h1, h2⟩ := boundary_product hN hF hG hs _ hu hUF hUF' hUG hUG'
  exact ⟨UF, UF', UG, UG', hUF, hUF', hUG, hUG', h1, h2⟩

end Product

end SkewRibbonClock
