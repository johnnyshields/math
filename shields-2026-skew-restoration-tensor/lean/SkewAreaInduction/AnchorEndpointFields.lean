-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/AnchorEndpointFields.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/AnchorEndpointFields.lean (dependency closure of the cell admission)
import SkewCornerDescent.Matrix.BetaEndpointPolynomial
import SkewCornerDescent.Matrix.ProtectedComponentMinors
import SkewCornerDescent.Matrix.LowerResponses
import SkewCornerDescent.Matrix.RegularMatrices
import SkewCornerDescent.Matrix.OriginalSelectedCoreProfiles
import SkewAreaInduction.HalfBand

/-!
# Endpoint polynomials in the selected local ring

Both complete directed responses specialize without changing their inverse weights or
canceling unit slots. Bounds on the physical entries and on the corresponding border
suffice to place all coefficients in the strict lower generator field.
-/

namespace SkewAreaInduction

open CornerGluing SkewCornerDescent.Matrix
open scoped BigOperators

private theorem map_ordinaryProfile {R S I : Type*} [CommRing R] [CommRing S] [Fintype I]
    (f : R →+* S) (e : I → ℕ) (v : I → R) :
    (ordinaryEndpointProfile e v).map f = ordinaryEndpointProfile e (fun i => f (v i)) := by
  simp only [ordinaryEndpointProfile, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_sum, Polynomial.map_monomial]

private theorem ordinaryProfile_coeff_mem {K I : Type*} [Field K] [Fintype I]
    (S : Subfield K) (e : I → ℕ) {v : I → K} (hv : ∀ i, v i ∈ S) (k : ℕ) :
    (ordinaryEndpointProfile e v).coeff k ∈ S := by
  classical
  rw [ordinaryEndpointProfile, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  apply S.sub_mem
  · simp only [Polynomial.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · apply S.sum_mem
    intro i _
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact hv i
    · exact S.zero_mem

section BetaEndpoints

variable {I R S : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]

/-- Transport both endpoint profiles through a ring homomorphism when the original
whole square matrix is invertible. -/
theorem beta_endpoint_polynomials_map (φ : Lambda →+* R) (f : R →+* S)
    (row col : I → ℤ) (x y : ℤ) [Invertible (vertexBetaMatrix φ row col)] :
    (betaEndpointLeftPolynomial φ row col x).map f =
        betaEndpointLeftPolynomial (f.comp φ) row col x ∧
      (betaEndpointRightPolynomial φ row col y).map f =
        betaEndpointRightPolynomial (f.comp φ) row col y := by
  let M := vertexBetaMatrix φ row col
  have : Invertible M := inferInstanceAs (Invertible (vertexBetaMatrix φ row col))
  let : Invertible (f.mapMatrix M) := Invertible.map f.mapMatrix M
  have hm : M.map f = vertexBetaMatrix (f.comp φ) row col := rfl
  have hi : (M⁻¹).map f = (M.map f)⁻¹ := by
    change f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹
    simpa only [Matrix.invOf_eq_nonsing_inv] using map_invOf f.mapMatrix M
  constructor
  · unfold betaEndpointLeftPolynomial
    rw [map_ordinaryProfile]
    congr 1
    funext i
    have ho : (vertexOutgoing φ col x).map f = vertexOutgoing (f.comp φ) col x := rfl
    calc
      f ((vertexOutgoing φ col x * M⁻¹) () i) =
          ((vertexOutgoing φ col x).map f * (M⁻¹).map f) () i := by
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      _ = _ := by rw [ho, hi, hm]
  · unfold betaEndpointRightPolynomial
    rw [map_ordinaryProfile]
    congr 1
    funext i
    have hv : (vertexIncoming φ row y).map f = vertexIncoming (f.comp φ) row y := rfl
    calc
      f ((M⁻¹ * vertexIncoming φ row y) i ()) =
          ((M⁻¹).map f * (vertexIncoming φ row y).map f) i () := by
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      _ = _ := by rw [hv, hi, hm]

end BetaEndpoints

section SelectedEndpoints

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A nonsingular complete native square matrix strictly below the selected raw has a
produced inverse in the selected local ring. No assumption is needed on its border. -/
@[instance_reducible]
noncomputable def lowEndpointMatrixInverse (row col : I → ℤ)
    (h : ∀ i j, row i - col j < (c.top : ℤ))
    (hne : (vertexBetaMatrix (RingHom.id Lambda) row col).det ≠ 0) :
    Invertible (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col) := by
  let M := vertexBetaMatrix (RingHom.id Lambda) row col
  have hl : M.det ∈ MvPolynomial.supported ℚ {j : ℕ+ | j < c.top} := by
    rw [Matrix.det_apply]
    apply Subalgebra.sum_mem
    intro σ _
    apply Subalgebra.zsmul_mem
    apply Subalgebra.prod_mem
    intro i _
    exact hh_mem_strictly_below c.top _ (h _ _)
  exact c.regularMatrixInverse M (c.not_dvd_lower hne hl)

/-- Whole endpoint polynomials over the local ring embed into the physical field and reduce
into the selected residue field without changing their native frames. -/
theorem low_endpoint_polynomials_specialize (row col : I → ℤ) (x y : ℤ)
    [Invertible (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col)] :
    let φ := algebraMap Lambda c.RegularRing
    ((betaEndpointLeftPolynomial φ row col x).map c.regularEmbedding =
        betaEndpointLeftPolynomial originalMap row col x ∧
      (betaEndpointRightPolynomial φ row col y).map c.regularEmbedding =
        betaEndpointRightPolynomial originalMap row col y) ∧
    ((betaEndpointLeftPolynomial φ row col x).map c.regularResidue =
        betaEndpointLeftPolynomial c.residueMap row col x ∧
      (betaEndpointRightPolynomial φ row col y).map c.regularResidue =
        betaEndpointRightPolynomial c.residueMap row col y) := by
  let φ := algebraMap Lambda c.RegularRing
  have he : c.regularEmbedding.comp φ = originalMap := by
    apply DFunLike.ext
    intro z
    exact c.regularEmbedding_polynomial z
  have hr : c.regularResidue.comp φ = c.residueMap := by
    apply DFunLike.ext
    intro z
    exact c.regularResidue_polynomial z
  exact ⟨he ▸ beta_endpoint_polynomials_map φ c.regularEmbedding row col x y,
    hr ▸ beta_endpoint_polynomials_map φ c.regularResidue row col x y⟩

/-- Low native square entries and low borders give strict lower-field support for the
whole positive and constant coframe coefficients. -/
theorem native_endpoint_coeffs_mem_lower (K : ℕ+) (row col : I → ℤ) (x y : ℤ)
    [Invertible (vertexBetaMatrix originalMap row col)]
    (hm : ∀ i j, row i - col j < (K : ℤ))
    (hl : ∀ i, x - col i < (K : ℤ)) (hr : ∀ i, row i - y < (K : ℤ)) (k : ℕ) :
    (betaEndpointLeftPolynomial originalMap row col x).coeff k ∈ lowerGeneratorField K ∧
      (betaEndpointRightPolynomial originalMap row col y).coeff k ∈ lowerGeneratorField K := by
  let M := vertexBetaMatrix originalMap row col
  let S := lowerGeneratorField K
  have hM (i j : I) : M i j ∈ S := hh_mem_lowerGeneratorField K _ (hm i j)
  have hI (i j : I) : M⁻¹ i j ∈ S := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact inverse_entries_mem_subfield S M hM i j
  constructor <;> apply ordinaryProfile_coeff_mem
  · intro i
    rw [Matrix.mul_apply]
    apply S.sum_mem
    intro j _
    exact S.mul_mem (hh_mem_lowerGeneratorField K _ (hl j)) (hI j i)
  · intro i
    rw [Matrix.mul_apply]
    apply S.sum_mem
    intro j _
    exact S.mul_mem (hI i j) (hh_mem_lowerGeneratorField K _ (hr j))

end SelectedEndpoints

section PhysicalCoframe

open SkewCoframeRigidity.Coframe

private def gluingProfile {n : ℕ} (P : Profile n) : SkewGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

private theorem profile_endpoint_rotation {R : Type*} [CommRing R] (φ : Lambda →+* R)
    {n : ℕ} (P : Profile n) :
    betaEndpointRightPolynomial φ
        (fun i : Fin n => P.rotate.xi i.succ) (fun i => P.rotate.zeta i.castSucc) 0 =
      betaEndpointLeftPolynomial φ
        (fun i : Fin n => P.xi i.succ) (fun i => P.zeta i.castSucc) (P.xi 0) := by
  let e := @Fin.revPerm n
  let row := fun i : Fin n => P.xi i.succ
  let col := fun i : Fin n => P.zeta i.castSucc
  let u := fun i : Fin n => P.rotate.xi i.succ
  let v := fun i : Fin n => P.rotate.zeta i.castSucc
  let M := vertexBetaMatrix φ row col
  let N := vertexBetaMatrix φ u v
  have hu (i : Fin n) : u i = P.xi 0 - col (e i) := by
    change P.rotate.xi i.succ = P.xi 0 - P.zeta i.rev.castSucc
    rw [P.xi_rotate, Fin.rev_succ]
  have hv (i : Fin n) : v i = P.xi 0 - row (e i) := by
    change P.rotate.zeta i.castSucc = P.xi 0 - P.xi i.rev.succ
    rw [P.zeta_rotate, Fin.rev_castSucc]
  have hN : N = M.transpose.submatrix e e := by
    ext i j : 1
    change φ (hh (u i - v j)) = φ (hh (row (e j) - col (e i)))
    rw [hu, hv]
    congr 2
    ring
  have hInv : N⁻¹ = (M⁻¹).transpose.submatrix e e := by
    rw [hN, Matrix.inv_submatrix_equiv, Matrix.transpose_nonsing_inv]
  unfold betaEndpointRightPolynomial betaEndpointLeftPolynomial ordinaryEndpointProfile
  apply congrArg (fun p : Polynomial R => 1 - p)
  apply Fintype.sum_equiv e
  intro i
  change Polynomial.monomial (v i - 0).toNat ((N⁻¹ * vertexIncoming φ u 0) i ()) =
    Polynomial.monomial (P.xi 0 - row (e i)).toNat ((vertexOutgoing φ col (P.xi 0) * M⁻¹) () (e i))
  rw [hv, sub_zero]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro j
  change N⁻¹ i j * φ (hh (u j - 0)) =
    φ (hh (P.xi 0 - col (e j))) * M⁻¹ (e j) (e i)
  rw [hInv, Matrix.submatrix_apply, Matrix.transpose_apply, hu, sub_zero, mul_comm]

private theorem profile_physical_coframe_eq_right {n : ℕ} (P : Profile n) :
    physicalCoframe (profileBetaDiagram (gluingProfile P)) =
      betaEndpointRightPolynomial originalMap
        (fun i : Fin n => P.xi i.succ) (fun i => P.zeta i.castSucc) 0 := by
  let row := fun i : Fin n => P.xi i.succ
  let col := fun i : Fin n => P.zeta i.castSucc
  let B := profileBetaDiagram (gluingProfile P)
  let M := vertexBetaMatrix originalMap row col
  have he (i : Fin n) : colPos B i = (col i - 0).toNat := by
    change (col i - P.zeta (Fin.last n)).toNat = _
    rw [P.zeta_last]
  have hm : properMatrixOf physicalCoframeLetters B = M := by
    ext i j : 1
    exact letterOf_physical (row i - col j)
  have ht (i : Fin n) : topVecOf physicalCoframeLetters B i = originalMap (hh (row i - 0)) := by
    change letterOf physicalCoframeLetters (row i - P.zeta (Fin.last n)) = _
    rw [P.zeta_last]
    exact letterOf_physical _
  unfold physicalCoframe coframeOf betaEndpointRightPolynomial ordinaryEndpointProfile
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he, Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.monomial_neg]
  change Polynomial.monomial (col i - 0).toNat (coframeVecOf physicalCoframeLetters B i) =
    Polynomial.monomial (col i - 0).toNat (-((M⁻¹ * vertexIncoming originalMap row 0) i ()))
  congr 1
  simp only [coframeVecOf, Pi.neg_apply, hm, Matrix.mulVec, dotProduct, Matrix.mul_apply, ht]
  rfl

/-- The native right coframe is the outgoing endpoint polynomial of its entire
proper Jacobi–Trudi matrix in the original field. -/
theorem cellPhysicalCoframe_profile {n : ℕ} (P : Profile n) :
    cellPhysicalCoframe P.cells = betaEndpointRightPolynomial originalMap
      (fun i : Fin n => P.xi i.succ) (fun i => P.zeta i.castSucc) 0 := by
  change cellPhysicalCoframe (gluingProfile P).cells = _
  rw [cellPhysicalCoframe, SkewGluing.cellProfile_cells]
  exact profile_physical_coframe_eq_right P

/-- The right coframe of the rotated native profile is the unrotated incoming
endpoint polynomial, with the entire proper inverse retained. -/
theorem cellPhysicalCoframe_profile_rotate {n : ℕ} (P : Profile n) :
    cellPhysicalCoframe (SkewGluing.rotate P.cells) = betaEndpointLeftPolynomial originalMap
      (fun i : Fin n => P.xi i.succ) (fun i => P.zeta i.castSucc) (P.xi 0) := by
  rw [← profile_endpoint_rotation originalMap P, ← profile_physical_coframe_eq_right]
  change cellPhysicalCoframe (SkewGluing.rotate (gluingProfile P).cells) =
    physicalCoframe (profileBetaDiagram (gluingProfile P).rotate)
  rw [cellPhysicalCoframe, SkewGluing.cellProfile_rotate (gluingProfile P).isConnectedSkew_cells,
    SkewGluing.cellProfile_cells]

/-- The selected actual component's two residue coframes lift to its two physical coframes.
The left lift is the right coframe of the whole reflected component, not a cap surrogate. -/
theorem selected_core_physical_lifts {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n : ℕ} (P : Profile n)
    (hP : cellSchur D hD.1 = P.schur) :
    ∃ L R : Polynomial c.RegularRing,
      L.map c.regularEmbedding = SkewAreaInduction.cellPhysicalCoframe
        (SkewGluing.rotate P.cells) ∧
      R.map c.regularEmbedding = SkewAreaInduction.cellPhysicalCoframe P.cells ∧
      L.map c.regularResidue = c.selectedCoreLeftPolynomial P hP ∧
      R.map c.regularResidue = c.selectedCoreRightPolynomial P hP := by
  let row := fun i : Fin n => P.xi i.succ
  let col := fun i : Fin n => P.zeta i.castSucc
  let φ := algebraMap Lambda c.RegularRing
  let : Invertible (vertexBetaMatrix φ row col) := c.regularMatrixInverse _
    (c.not_dvd_selectedMinor P hP)
  obtain ⟨⟨hl, hr⟩, ⟨hl', hr'⟩⟩ := low_endpoint_polynomials_specialize c row col (P.xi 0) 0
  refine ⟨betaEndpointLeftPolynomial φ row col (P.xi 0),
    betaEndpointRightPolynomial φ row col 0, ?_, ?_, ?_, ?_⟩
  · rw [hl, cellPhysicalCoframe_profile_rotate]
  · rw [hr, cellPhysicalCoframe_profile]
  · rw [hl']
    simp only [betaEndpointLeftPolynomial, SelectedCoordinate.selectedCoreLeftPolynomial,
      SelectedCoordinate.selectedCoreIncoming, Matrix.invOf_eq_nonsing_inv]
    rfl
  · rw [hr']
    simp only [betaEndpointRightPolynomial, SelectedCoordinate.selectedCoreRightPolynomial,
      SelectedCoordinate.selectedCoreOutgoing, Matrix.invOf_eq_nonsing_inv, P.zeta_last]
    rfl

end PhysicalCoframe

end SkewAreaInduction
