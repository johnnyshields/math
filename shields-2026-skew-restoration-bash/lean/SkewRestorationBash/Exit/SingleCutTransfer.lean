/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.SingleAnchorRestorationUpper

/-!
# The lower cut transfer at an arbitrary common cut

The two actual exteriors of a matched lower cap carry the same directional module through every
degree below a window that is at most the common cut: the mate's exterior coframe times the
source anchor's coframe equals the source exterior coframe times the mate anchor's coframe.
With the window equal to the cut and a source exterior that agrees with its anchor this is the
band transfer of the classification paper; the ratio form needs no such agreement.
-/

namespace SkewRestorationBash

open SkewAreaInduction SkewCornerDescent.Matrix CornerGluing
open SkewCornerDescent.Matrix.SelectedCoordinate

private theorem cut_residue_coeff_eq_of_physical {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (X Z : Polynomial c.RegularRing) (k : ℕ)
    (h : (X.map c.regularEmbedding).coeff k = (Z.map c.regularEmbedding).coeff k) :
    (X.map c.regularResidue).coeff k = (Z.map c.regularResidue).coeff k := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at h ⊢
  rw [c.regularEmbedding_injective h]

private theorem cut_coframes_mem_lower {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (hP : cellSchur Y hY.1 = P.schur) (k : ℕ) :
    (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k ∈ lowerGeneratorField c.top ∧
      (cellPhysicalCoframe P.cells).coeff k ∈ lowerGeneratorField c.top := by
  have htop : P.xi 0 = (c.top : ℤ) := by
    have h := congrArg polynomialSpan hP
    have h' := polynomialSpan_cellSchur P.isConnectedSkew_cells
    rw [cellSchur_cells, P.span_cells_eq_topVar] at h'
    rw [polynomialSpan_cellSchur hY, h', ← c.span_eq] at h
    have h' : c.top = P.topVar := Subtype.ext h
    rw [h', P.topVar_coe]
  rw [cellPhysicalCoframe_profile_rotate, cellPhysicalCoframe_profile]
  let row := fun i : Fin n => P.xi i.succ
  let col := fun i : Fin n => P.zeta i.castSucc
  let M := vertexBetaMatrix originalMap row col
  have hm : M = originalMap.mapMatrix (jtMatrix row col) := rfl
  have hdet : M.det ≠ 0 := by
    rw [hm, ← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet _ hdet.isUnit
  have hr (i : Fin n) : row i < (c.top : ℤ) := by
    rw [← htop]
    exact P.xi_strictAnti (Fin.succ_pos i)
  have hc (i : Fin n) : 0 < col i := P.zeta_last ▸ P.zeta_strictAnti (Fin.castSucc_lt_last i)
  exact native_endpoint_coeffs_mem_lower c.top row col (P.xi 0) 0
    (fun i j => by have := hr i; have := hc j; omega)
    (fun i => by have := hc i; omega)
    (fun i => by have := hr i; omega) k

private theorem cut_coframe_eq_of_canceled_product {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {p : ℕ}
    (U V : Polynomial c.RegularRing) (L : Polynomial (OtherField c.top))
    (hL : L.coeff 0 = 1)
    (hU : ∀ k < p, c.regularEmbedding (U.coeff k) ∈ lowerGeneratorField c.top)
    (hV : ∀ k < p, c.regularEmbedding (V.coeff k) ∈ lowerGeneratorField c.top)
    (h : ∀ k < p, (U.map c.regularResidue * L).coeff k =
      (V.map c.regularResidue * L).coeff k) :
    ∀ k < p, (U.map c.regularEmbedding).coeff k = (V.map c.regularEmbedding).coeff k := by
  have hh := SkewCoframeRigidity.Coframe.series_eq_of_mul_eq_trunc p L hL
    ((U.map c.regularResidue : Polynomial (OtherField c.top)) : PowerSeries (OtherField c.top))
    (V.map c.regularResidue) (fun k hk => by
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
      exact h k hk)
  intro k hk
  have hr : c.regularResidue (U.coeff k) = c.regularResidue (V.coeff k) := by
    simpa only [Polynomial.coeff_coe, Polynomial.coeff_map] using hh k hk
  rw [Polynomial.coeff_map, Polynomial.coeff_map,
    eq_of_regularResidue_eq_of_lower c (hU k hk) (hV k hk) hr]

private theorem cut_mapped_coeff_mem_of_image {R : Type*} [CommRing R]
    (f : R →+* actualField) {V : Polynomial R} {W : Polynomial actualField}
    (h : V.map f = W) (k : ℕ) (U : Subfield actualField) (hk : W.coeff k ∈ U) :
    f (V.coeff k) ∈ U := by
  rw [← Polynomial.coeff_map, h]
  exact hk

set_option maxHeartbeats 3500000 in
/-- A matched lower cap with a common cut `a` carries the two exteriors through the same
directional module below any window `p ≤ a`, provided `a` does not pass the anchor span: the mate
exterior times the source anchor is the source exterior times the mate anchor. -/
theorem lower_cut_transfer_of_matched_caps {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none))
    {p a : ℕ} (hpa : p ≤ a) (hat : (a : ℤ) ≤ (c.top : ℤ))
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (a : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (a : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    ∀ k < p, (cellPhysicalCoframe Q.cells * cellPhysicalCoframe A.cells).coeff k =
      (cellPhysicalCoframe P.cells * cellPhysicalCoframe B.cells).coeff k := by
  intro A B
  have hA : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
  have hB : cellSchur Y hY.1 = B.schur := (originalSelectedProfile_schur Q d).symm
  obtain ⟨U, hUr, hUp, hUlo⟩ := lower_cap_exterior_regular_lift c P b hP
  obtain ⟨V, hVr, hVp, hVlo⟩ := lower_cap_exterior_regular_lift c Q d hQ
  obtain ⟨_, AR, _, hARp, _, hARr⟩ := selected_core_physical_lifts c A hA
  obtain ⟨_, BR, _, hBRp, _, hBRr⟩ := selected_core_physical_lifts c B hB
  let L₀ := c.selectedCoreLeftPolynomial A hA
  let R₀ := c.selectedCoreRightPolynomial A hA
  let L₁ := c.selectedCoreLeftPolynomial B hB
  let R₁ := c.selectedCoreRightPolynomial B hB
  have hUlo' := hUlo (by rw [ha]; exact hat)
  have hVlo' := hVlo (by rw [hb]; exact hat)
  have E1 (k : ℕ) (hk : k < p) :
      (L₁ * V.map c.regularResidue).coeff k = (L₀ * U.map c.regularResidue).coeff k := by
    let j : ℕ+ := ⟨a + (c.top : ℕ) - k, by omega⟩
    have hj : c.top < j := by change (c.top : ℕ) < a + (c.top : ℕ) - k; omega
    have hjz : (j : ℤ) = (a : ℤ) + (c.top : ℤ) - k := by
      change ((a + (c.top : ℕ) - k : ℕ) : ℤ) = _
      omega
    have h₀ := one_anchor_lower_cap_gradient c P b hP U hUr hj (k := k)
      (by omega) (by omega) (by rwa [ha])
    have h₁ := one_anchor_lower_cap_gradient c Q d hQ V hVr hj (k := k)
      (by omega) (by omega) (by rwa [hb])
    rw [one_anchor_lower_cap_response c P b hP] at h₀
    rw [one_anchor_lower_cap_response c Q d hQ, ← hcap, h₀] at h₁
    exact h₁.symm
  have E2 (k : ℕ) (hk : k < p) : (L₀ * R₀).coeff k = (L₁ * R₁).coeff k :=
    c.selected_core_polynomial_product_coeff_eq A B hA hB k (by omega)
  let u := U.map c.regularResidue
  let v := V.map c.regularResidue
  have hdvd1 : (Polynomial.X : Polynomial (OtherField c.top)) ^ p ∣ L₁ * v - L₀ * u := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, E1 k hk, sub_self]
  have hdvd2 : (Polynomial.X : Polynomial (OtherField c.top)) ^ p ∣ L₀ * R₀ - L₁ * R₁ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, E2 k hk, sub_self]
  have hdvd : (Polynomial.X : Polynomial (OtherField c.top)) ^ p ∣
      (v * R₀ - u * R₁) * (L₀ * L₁) := by
    have : (v * R₀ - u * R₁) * (L₀ * L₁) =
        (L₁ * v - L₀ * u) * (L₀ * R₀) + (L₀ * u) * (L₀ * R₀ - L₁ * R₁) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hdvd1 _) (dvd_mul_of_dvd_right hdvd2 _)
  have hcoef (k : ℕ) (hk : k < p) :
      ((v * R₀) * (L₀ * L₁)).coeff k = ((u * R₁) * (L₀ * L₁)).coeff k := by
    rw [sub_mul] at hdvd
    have := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk
    rw [Polynomial.coeff_sub] at this
    exact sub_eq_zero.mp this
  have hL : (L₀ * L₁).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, c.selected_core_left_constant A hA,
      c.selected_core_left_constant B hB, one_mul]
  have hARlo (k : ℕ) (_ : k < p) : c.regularEmbedding (AR.coeff k) ∈ lowerGeneratorField c.top :=
    cut_mapped_coeff_mem_of_image c.regularEmbedding hARp k _ (cut_coframes_mem_lower c A hA k).2
  have hBRlo (k : ℕ) (_ : k < p) : c.regularEmbedding (BR.coeff k) ∈ lowerGeneratorField c.top :=
    cut_mapped_coeff_mem_of_image c.regularEmbedding hBRp k _ (cut_coframes_mem_lower c B hB k).2
  have hprodlo (X Z : Polynomial c.RegularRing) (q : ℕ)
      (hX : ∀ k < q, c.regularEmbedding (X.coeff k) ∈ lowerGeneratorField c.top)
      (hZ : ∀ k < q, c.regularEmbedding (Z.coeff k) ∈ lowerGeneratorField c.top) :
      ∀ k < q, c.regularEmbedding ((X * Z).coeff k) ∈ lowerGeneratorField c.top := by
    intro k hk
    rw [Polynomial.coeff_mul, map_sum]
    refine Subfield.sum_mem _ fun i hi => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    rw [map_mul]
    exact Subfield.mul_mem _ (hX i.1 (by omega)) (hZ i.2 (by omega))
  have hkey := cut_coframe_eq_of_canceled_product c (V * AR) (U * BR) (L₀ * L₁) hL
    (hprodlo V AR p (fun k hk => hVlo' k) hARlo) (hprodlo U BR p (fun k hk => hUlo' k) hBRlo)
    (fun k hk => by
      rw [Polynomial.map_mul, Polynomial.map_mul, hARr, hBRr]
      exact hcoef k hk)
  intro k hk
  have hk' := hkey k hk
  rw [Polynomial.map_mul, Polynomial.map_mul, hARp, hBRp] at hk'
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hk' ⊢
  have hQc (i : ℕ) (hi : i < p) :
      (cellPhysicalCoframe Q.cells).coeff i = (V.map c.regularEmbedding).coeff i := by
    rw [cellPhysicalCoframe_profile]
    exact (hVp i (by rw [hb]; exact_mod_cast (by omega))).symm
  have hPc (i : ℕ) (hi : i < p) :
      (cellPhysicalCoframe P.cells).coeff i = (U.map c.regularEmbedding).coeff i := by
    rw [cellPhysicalCoframe_profile]
    exact (hUp i (by rw [ha]; exact_mod_cast (by omega))).symm
  have e1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (cellPhysicalCoframe Q.cells).coeff x.1 *
      (cellPhysicalCoframe A.cells).coeff x.2 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (V.map c.regularEmbedding).coeff x.1 *
        (cellPhysicalCoframe A.cells).coeff x.2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hQc x.1 (by omega)]
  have e2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (cellPhysicalCoframe P.cells).coeff x.1 *
      (cellPhysicalCoframe B.cells).coeff x.2 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (U.map c.regularEmbedding).coeff x.1 *
        (cellPhysicalCoframe B.cells).coeff x.2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hPc x.1 (by omega)]
  rw [e1, e2]
  exact hk'

end SkewRestorationBash
