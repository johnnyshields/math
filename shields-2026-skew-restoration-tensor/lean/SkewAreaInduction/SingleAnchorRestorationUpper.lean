-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/SingleAnchorRestorationUpper.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/SingleAnchorRestorationUpper.lean (dependency closure of the cell admission)
import SkewAreaInduction.SingleAnchorRestorationCaps

/-!
# The opposite original endpoint of a single selected anchor

The incoming projection is over actual exterior indices in the original profile. A scalar
block remains a matrix index, and the selected corner stays out of the projected inverse.
-/

namespace SkewAreaInduction

open SkewCornerDescent.Matrix CornerGluing
open SkewCornerDescent.Matrix.SelectedCoordinate
open scoped Matrix

private theorem left_endpoint_coeff_prefix {ν α K : Type*} [Fintype ν] [DecidableEq ν]
    [LinearOrder α] [CommRing K] (M : Matrix ν ν K) [Invertible M]
    (label : ν → α) (hM : M.BlockTriangular label) (cut : α)
    (exp : ν → ℕ) (v : ν → K) (k : ℕ) (hsmall : ∀ i, exp i = k → label i < cut) :
    (ordinaryEndpointProfile exp (fun i => ∑ j, v j * M⁻¹ j i)).coeff k =
      (ordinaryEndpointProfile (fun i : {i // label i < cut} => exp i.1)
        (fun i => ∑ j : {i // label i < cut},
          v j.1 * (M.toBlock (fun i => label i < cut) (fun i => label i < cut))⁻¹ j i)).coeff k := by
  classical
  simp only [ordinaryEndpointProfile, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  congr 1
  apply Finset.sum_congr_set {i | label i < cut}
  · intro i hi
    by_cases he : exp i = k
    · rw [ite_eq_left he, ite_eq_left he, incoming_inverse_prefix v M label hM cut i hi]
    · rw [ite_eq_right he, ite_eq_right he]
  · intro i hi
    exact ite_eq_right (fun he => hi (hsmall i he))

private abbrev UpperResidueIndices {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P) :=
  {i : OriginalResponseInterval (hD := hY) P none (some b) //
    interiorBlock P i.1.1.1.val < interiorBlock P b.val.val}

private abbrev UpperExteriorIndices {n : ℕ} (P : Profile n) (a : ℤ) :=
  {i : Fin n // a < P.xi i.succ}

private theorem upper_exterior_row_iff {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P) (i : Fin n) :
    P.xi b.val.val.succ < P.xi i.succ ↔ interiorBlock P i < interiorBlock P b.val.val := by
  constructor
  · intro h
    have hidx : i < b.val.val := by
      by_contra! h'
      exact (not_le_of_gt h) (P.xi_strictAnti.antitone
        (Fin.succ_le_succ_iff.mpr h'))
    have hn := interiorBlock_mono P hidx.le
    refine lt_of_le_of_ne hn ?_
    intro he
    have hm := (mem_interiorBlockFiber_iff P b.val.val i).mp
      ((mem_interiorBlockFiber P b.val.val i).mpr he)
    rw [b.val.property] at hm
    exact hidx.not_ge hm.1
  · intro h
    have hidx := interiorBlock_index_lt P h
    exact P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hidx)

private theorem exists_upper_exterior_indices_equiv {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    ∃ e : UpperResidueIndices P b ≃ UpperExteriorIndices P (P.xi b.val.val.succ),
       (∀ i, originalResponseRows P i.1.1.1 = P.xi (e i).1.succ) ∧
       (∀ i, originalResponseCols P i.1.1.1 = P.zeta (e i).1.castSucc) := by
  classical
  let I := UpperResidueIndices P b
  let a := P.xi b.val.val.succ
  have hsub : Subsingleton (OriginalSelectedBlocks (hD := hY) P) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) P ≤ 1
    omega
  let row := fun i : I =>
    originalRemovedRow (hD := hY) P i.1.1.1.1 i.1.1.1.2
  have hu (i : I) : a < P.xi (row i).succ := by
    apply (upper_exterior_row_iff P b (row i)).mpr
    change interiorBlock P (originalRemovedRow (hD := hY) P i.1.1.1.1 i.1.1.1.2) <
      interiorBlock P b.val.val
    rw [originalRemovedRow_block]
    exact i.2
  let f : I → UpperExteriorIndices P a := fun i => ⟨row i, hu i⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hc : row i = row j := congrArg Subtype.val he
    have hh : originalRowSplitEquiv (hD := hY) P (.inr i.1.1.1) =
        originalRowSplitEquiv (hD := hY) P (.inr j.1.1.1) := by
      rw [originalRowSplitEquiv_removed, originalRowSplitEquiv_removed]
      exact congrArg Fin.succ hc
    exact Subtype.ext (Subtype.ext (Subtype.ext (Sum.inr_injective
      ((originalRowSplitEquiv (hD := hY) P).injective hh))))
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := (originalRowSplitEquiv (hD := hY) P).surjective i.1.succ
    rcases j with (j | j)
    · cases j with
      | none =>
        rw [originalRowSplitEquiv_corner] at hj
        exact (Fin.succ_ne_zero _ hj.symm).elim
      | some d =>
        have : d = b := hsub.allEq d b
        subst d
        rw [originalRowSplitEquiv_selected] at hj
        exact ((lt_irrefl a) (by have := i.2; rw [← hj] at this; exact this)).elim
    · rw [originalRowSplitEquiv_removed] at hj
      have he : originalRemovedRow (hD := hY) P j.1 j.2 = i.1 := by
        apply Fin.ext
        have hh := congrArg (fun k : Fin (n + 1) => k.val) hj
        simp only [Fin.val_succ] at hh
        omega
      have hlabel : interiorBlock P j.1.val < interiorBlock P b.val.val := by
        have h := (upper_exterior_row_iff P b i.1).mp i.2
        rwa [← he, originalRemovedRow_block] at h
      let l : {i : OriginalRemainingIndices (hD := hY) P //
          (interiorBlock P i.1.val : ℤ) < originalResponseUpperCut P (some b)} :=
        ⟨j, by
          change (interiorBlock P j.1.val : ℤ) < (interiorBlock P b.val.val : ℤ) + 1
          omega⟩
      let m : OriginalResponseInterval (hD := hY) P none (some b) := ⟨l, by
        change (-1 : ℤ) < (interiorBlock P j.1.val : ℤ)
        omega⟩
      exact ⟨⟨m, hlabel⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, fun i => rfl, ?_⟩
  intro i
  have hs : ¬ originalBlockSelected (hD := hY) P i.1.1.1.1 := by
    intro h
    have he := congrArg Subtype.val (hsub.allEq ⟨i.1.1.1.1, h⟩ b)
    exact i.2.ne (congrArg (fun k : OriginalBlocks P => interiorBlock P k.val) he)
  change P.zeta (originalRemovedCol (hD := hY) P i.1.1.1.1 i.1.1.1.2).castSucc =
    P.zeta (row i).castSucc
  rw [← originalRemovedRow_eq_col_of_unselected P _ hs]

set_option maxHeartbeats 1200000 in
private theorem upper_cap_incoming_coeff_of_lt_anchor {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) {k : ℕ}
    (hk : (k : ℤ) < P.xi 0 - P.xi b.val.val.succ) :
    let I := UpperResidueIndices P b
    (c.originalResidueLeftEndpointPolynomial P none (some b)).coeff k =
      (betaEndpointLeftPolynomial c.residueMap
        (fun i : I => originalResponseRows P i.1.1.1)
        (fun i : I => originalResponseCols P i.1.1.1) (P.xi 0)).coeff k := by
  classical
  intro I
  let ν := OriginalResponseInterval (hD := hY) P none (some b)
  let label := fun i : ν => interiorBlock P i.1.1.1.val
  let cut := interiorBlock P b.val.val
  let row := fun i : ν => originalResponseRows P i.1.1
  let col := fun i : ν => originalResponseCols P i.1.1
  let M := vertexBetaMatrix c.residueMap row col
  let _ : Invertible M := c.originalResponseResidueIntervalInverse P none (some b)
  have hM : M.BlockTriangular label := by
    intro i j h
    change interiorBlock P j.1.1.1.val < interiorBlock P i.1.1.1.val at h
    have he : (interiorBlock P j.1.1.1.val : ℤ) < interiorBlock P i.1.1.1.val := by exact_mod_cast h
    exact c.originalResponseInterval_residue_blockTriangular P none (some b) he
  have hexp (i : ν) (he : (P.xi 0 - row i).toNat = k) : label i < cut := by
    by_contra! h
    have hrl := originalRemovedRow_gt_selected P b i.1.1 h
    have hn := P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hrl)
    change row i < P.xi b.val.val.succ at hn
    omega
  have he := left_endpoint_coeff_prefix M label hM cut
    (fun i => (P.xi 0 - row i).toNat) (fun i => c.residueMap (hh (P.xi 0 - col i))) k hexp
  have hm : M.toBlock (fun i => label i < cut) (fun i => label i < cut) =
      vertexBetaMatrix c.residueMap (fun i : I => row i.1) (fun i : I => col i.1) := rfl
  rw [hm] at he
  simpa only [SelectedCoordinate.originalResidueLeftEndpointPolynomial,
    SelectedCoordinate.residueIntervalLeftPolynomial, originalRowSplitEquiv_corner,
    betaEndpointLeftPolynomial, Matrix.invOf_eq_nonsing_inv, Matrix.mul_apply, vertexOutgoing,
    Matrix.of_apply, ν, label, cut, row, col, M, I, UpperResidueIndices] using he

/-- Before the upper anchor cut, the residue cap's incoming polynomial is computed
from the literal exterior submatrix, not from the selected component's inverse. -/
theorem upper_cap_incoming_coeff_eq_exterior {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) {k : ℕ}
    (hk : (k : ℤ) < P.xi 0 - P.xi b.val.val.succ) :
    let a := P.xi b.val.val.succ
    let row := fun i : UpperExteriorIndices P a => P.xi i.1.succ
    let col := fun i : UpperExteriorIndices P a => P.zeta i.1.castSucc
    (c.originalResidueLeftEndpointPolynomial P none (some b)).coeff k =
      (betaEndpointLeftPolynomial c.residueMap row col (P.xi 0)).coeff k := by
  classical
  intro a row col
  rw [upper_cap_incoming_coeff_of_lt_anchor c P b hk]
  obtain ⟨e, hr, hc⟩ := exists_upper_exterior_indices_equiv P b hcount
  have hrow : (fun i : UpperResidueIndices P b => originalResponseRows P i.1.1.1) = row ∘ e :=
    funext hr
  have hcol : (fun i : UpperResidueIndices P b => originalResponseCols P i.1.1.1) = col ∘ e :=
    funext hc
  change (betaEndpointLeftPolynomial c.residueMap
    (fun i : UpperResidueIndices P b => originalResponseRows P i.1.1.1)
    (fun i : UpperResidueIndices P b => originalResponseCols P i.1.1.1) (P.xi 0)).coeff k = _
  rw [hrow, hcol, betaEndpointLeftPolynomial_equiv]

private theorem original_incoming_coeff_eq_upper_exterior {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P) {k : ℕ}
    (hk : (k : ℤ) < P.xi 0 - P.xi b.val.val.succ) :
    let a := P.xi b.val.val.succ
    let row := fun i : UpperExteriorIndices P a => P.xi i.1.succ
    let col := fun i : UpperExteriorIndices P a => P.zeta i.1.castSucc
    (betaEndpointLeftPolynomial originalMap (fun i : Fin n => P.xi i.succ)
      (fun i : Fin n => P.zeta i.castSucc) (P.xi 0)).coeff k =
      (betaEndpointLeftPolynomial originalMap row col (P.xi 0)).coeff k := by
  classical
  intro a row col
  let r := fun i : Fin n => P.xi i.succ
  let s := fun i : Fin n => P.zeta i.castSucc
  let M := vertexBetaMatrix originalMap r s
  let label := interiorBlock P
  let cut := interiorBlock P b.val.val
  have hm : M = originalMap.mapMatrix (jtMatrix r s) := rfl
  have hdet : M.det ≠ 0 := by
    rw [hm, ← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet _ hdet.isUnit
  have hM : M.BlockTriangular label := (interior_polynomial_blockTriangular P).map originalMap
  have hexp (i : Fin n) (hi : (P.xi 0 - r i).toNat = k) : label i < cut := by
    apply (upper_exterior_row_iff P b i).mp
    change a < r i
    omega
  let I := {i : Fin n // label i < cut}
  let r₀ : I → ℤ := fun i => r i.1
  let s₀ : I → ℤ := fun i => s i.1
  have hcoeff := left_endpoint_coeff_prefix M label hM cut (fun i => (P.xi 0 - r i).toNat)
    (fun i => originalMap (hh (P.xi 0 - s i))) k hexp
  have hblock : M.toBlock (fun i => label i < cut) (fun i => label i < cut) =
      vertexBetaMatrix originalMap r₀ s₀ := rfl
  rw [hblock] at hcoeff
  have hproj : (betaEndpointLeftPolynomial originalMap r s (P.xi 0)).coeff k =
      (betaEndpointLeftPolynomial originalMap r₀ s₀ (P.xi 0)).coeff k := by
    simpa only [betaEndpointLeftPolynomial, Matrix.mul_apply, vertexOutgoing, Matrix.of_apply,
      r₀, s₀, M] using hcoeff
  let e : I ≃ UpperExteriorIndices P a :=
    Equiv.subtypeEquivRight (fun i => (upper_exterior_row_iff P b i).symm)
  exact hproj.trans (congrArg (fun R : Polynomial actualField => R.coeff k)
    (betaEndpointLeftPolynomial_equiv originalMap row col (P.xi 0) e))

private theorem upper_exterior_det_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let a := P.xi b.val.val.succ
    let row := fun i : UpperExteriorIndices P a => P.xi i.1.succ
    let col := fun i : UpperExteriorIndices P a => P.zeta i.1.castSucc
    ¬ cellSchur Y hY.1 ∣ (vertexBetaMatrix (RingHom.id Lambda) row col).det := by
  classical
  intro a row col
  obtain ⟨e, hr, hc⟩ := exists_upper_exterior_indices_equiv P b hcount
  let ν := OriginalResponseInterval (hD := hY) P none (some b)
  let label := fun i : ν => interiorBlock P i.1.1.1.val
  let cut := interiorBlock P b.val.val
  let row₀ := fun i : ν => originalResponseRows P i.1.1
  let col₀ := fun i : ν => originalResponseCols P i.1.1
  let M := vertexBetaMatrix c.residueMap row₀ col₀
  let W := M.toBlock (fun i => label i < cut) (fun i => label i < cut)
  let Q := vertexBetaMatrix c.residueMap row col
  let _ : Invertible M := c.originalResponseResidueIntervalInverse P none (some b)
  have htri : M.BlockTriangular label := by
    intro i j h
    change interiorBlock P j.1.1.1.val < interiorBlock P i.1.1.1.val at h
    have he : (interiorBlock P j.1.1.1.val : ℤ) < interiorBlock P i.1.1.1.val := by exact_mod_cast h
    exact c.originalResponseInterval_residue_blockTriangular P none (some b) he
  let _ : Invertible W := htri.invertibleToBlock cut
  have he : W = Q.submatrix e e := by
    ext i j
    change c.residueMap (hh (row₀ i.1 - col₀ j.1)) =
      c.residueMap (hh (row (e i) - col (e j)))
    have hx : row₀ i.1 = row (e i) := hr i
    have hy : col₀ j.1 = col (e j) := hc j
    rw [hx, hy]
  have hq : Q.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e Q, ← he]
    exact (Matrix.isUnit_det_of_invertible W).ne_zero
  apply (c.residueMap_ne_zero_iff _).mp
  rw [RingHom.map_det]
  exact hq

/-- The complete upper exterior returns both its local and physical coframe. The
lower-field claim is separate and requires that this exterior is no wider than the
selected anchor, not that the whole upper cap is smaller. -/
theorem upper_cap_exterior_regular_lift {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let x := P.xi 0
    let a := x - P.xi b.val.val.succ
    ∃ L : Polynomial c.RegularRing,
      (∀ k : ℕ, (k : ℤ) < a →
        (L.map c.regularResidue).coeff k =
          (c.originalResidueLeftEndpointPolynomial P none (some b)).coeff k) ∧
      (∀ k : ℕ, (k : ℤ) < a →
        (L.map c.regularEmbedding).coeff k =
          (betaEndpointLeftPolynomial originalMap (fun i : Fin n => P.xi i.succ)
            (fun i : Fin n => P.zeta i.castSucc) x).coeff k) ∧
      (a ≤ (c.top : ℤ) → ∀ k, c.regularEmbedding (L.coeff k) ∈ lowerGeneratorField c.top) := by
  intro x a
  classical
  let top := P.xi b.val.val.succ
  let row := fun i : UpperExteriorIndices P top => P.xi i.1.succ
  let col := fun i : UpperExteriorIndices P top => P.zeta i.1.castSucc
  let M := vertexBetaMatrix (RingHom.id Lambda) row col
  have hr : ¬ cellSchur Y hY.1 ∣ M.det := upper_exterior_det_regular c P b hcount
  let _ : Invertible (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col) :=
    c.regularMatrixInverse M hr
  have hspec := low_endpoint_polynomials_specialize c row col x top
  refine ⟨betaEndpointLeftPolynomial (algebraMap Lambda c.RegularRing) row col x, ?_, ?_, ?_⟩
  · intro k hk
    rw [hspec.2.1]
    exact (upper_cap_incoming_coeff_eq_exterior c P b hcount hk).symm
  · intro k hk
    rw [hspec.1.1]
    exact (original_incoming_coeff_eq_upper_exterior P b hk).symm
  · intro ha k
    rw [← Polynomial.coeff_map, hspec.1.1]
    let N := vertexBetaMatrix originalMap row col
    have hm : N = c.regularEmbedding.mapMatrix
        (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col) := by
      ext i j
      exact (c.regularEmbedding_polynomial (hh (row i - col j))).symm
    let _ : Invertible N := hm ▸ (Invertible.map c.regularEmbedding.mapMatrix
      (vertexBetaMatrix (algebraMap Lambda c.RegularRing) row col))
    have hrow (i : UpperExteriorIndices P top) : row i < x := P.xi_strictAnti (Fin.succ_pos _)
    have hcol (i : UpperExteriorIndices P top) : top < col i :=
      interior_block_endpoint_separation P b.val.val i.1 ((upper_exterior_row_iff P b i.1).mp i.2)
    exact (native_endpoint_coeffs_mem_lower c.top row col x top
      (fun i j => by have := hrow i; have := hcol j; omega)
      (fun i => by have := hcol i; omega)
      (fun i => by have := hrow i; omega) k).1

private theorem endpoint_product_laurent_coeff {K : Type*} [CommRing K]
    (P : Polynomial K) (j : ℕ) :
    P.toLaurent.coeff (j : ℤ) = P.coeff j := by
  change (Finsupp.mapDomain (fun z : ℕ => (z : ℤ)) P.toFinsupp.coeff) (j : ℤ) = _
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ j

/-- Safe higher-raw derivatives of the upper cap compare the complete incoming exterior
to the outgoing coframe of the actual selected anchor. -/
theorem one_anchor_upper_cap_gradient {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hn : originalSelectedCount (hD := hY) P = 1)
    (L : Polynomial c.RegularRing)
    (hL : ∀ k : ℕ, (k : ℤ) < P.xi 0 - P.xi b.val.val.succ →
      (L.map c.regularResidue).coeff k =
        (c.originalResidueLeftEndpointPolynomial P none (some b)).coeff k)
    {j : ℕ+} (hj : c.top < j) {k : ℕ}
    (hk : (k : ℤ) < P.xi 0 - P.xi b.val.val.succ)
    (hkS : k ≤ (c.top : ℕ))
    (hjpos : (j : ℤ) = P.xi 0 - P.xi b.val.val.succ + (c.top : ℤ) - k) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let hA : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
      (c.regularResidue (c.originalHessenbergResponse P 0 0)) =
      (L.map c.regularResidue * c.selectedCoreRightPolynomial A hA).coeff k := by
  intro A hA
  rw [one_anchor_upper_cap_response c P b hn]
  have hg := c.originalLocalResponse_residue_profile_gradient P none (some b) j hj
  have htop := c.originalSelected_endpoint_distance P b
  rw [originalRowSplitEquiv_corner, originalColSplitEquiv_selected,
    show P.xi 0 - P.zeta (interiorBlockLast P b.val.val).castSucc - (j : ℤ) = k by omega,
    endpoint_product_laurent_coeff] at hg
  rw [hg, Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hsum : i.1 + i.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [hL i.1 (by omega), c.original_right_profile_low_strip P none b i.2 (by omega)]
  have hlower : originalResponseLowerCut (hD := hY) P none < (interiorBlock P b.val.val : ℤ) := by
    change (-1 : ℤ) < (interiorBlock P b.val.val : ℤ)
    omega
  rw [c.original_right_strip_eq_selected_core P none b hlower]

private theorem local_residue_coeff_eq_of_physical {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (X Z : Polynomial c.RegularRing) (k : ℕ)
    (h : (X.map c.regularEmbedding).coeff k = (Z.map c.regularEmbedding).coeff k) :
    (X.map c.regularResidue).coeff k = (Z.map c.regularResidue).coeff k := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at h ⊢
  rw [c.regularEmbedding_injective h]

private theorem selected_physical_coframes_mem_lower {Y : Diagram} {hY : IsConnectedSkew Y}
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

private theorem local_coframe_eq_of_canceled_product {Y : Diagram} {hY : IsConnectedSkew Y}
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

private theorem mapped_coeff_mem_of_image {R : Type*} [CommRing R]
    (f : R →+* actualField) {V : Polynomial R} {W : Polynomial actualField}
    (h : V.map f = W) (k : ℕ) (U : Subfield actualField) (hk : W.coeff k ∈ U) :
    f (V.coeff k) ∈ U := by
  rw [← Polynomial.coeff_map, h]
  exact hk

-- The kernel checks both signed cap transports in their dependent original index types.
set_option maxHeartbeats 4500000 in
/-- At equal true short margins, cap separation and the high physical gradients
give both directed native bands on the uncharted mate. Either cap order is allowed:
the two actual source gradients have the same selected-core product. -/
theorem one_anchor_two_bands_of_source_windows {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (haP : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (haQ : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ))
    (hbP : P.xi 0 - P.xi b.val.val.succ = (p : ℤ))
    (hbQ : Q.xi 0 - Q.xi d.val.val.succ = (p : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ k < p,
      (cellPhysicalCoframe P.cells).coeff k = (cellPhysicalCoframe A.cells).coeff k ∧
      (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate A.cells)).coeff k) →
    ∀ k < p,
      (cellPhysicalCoframe Q.cells).coeff k = (cellPhysicalCoframe B.cells).coeff k ∧
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate B.cells)).coeff k := by
  intro A B hsource
  have hA : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
  have hB : cellSchur Y hY.1 = B.schur := (originalSelectedProfile_schur Q d).symm
  have hBd (k : ℕ) :
      (cellPhysicalCoframe (SkewGluing.rotate B.cells)).coeff k ∈ lowerGeneratorField c.top ∧
        (cellPhysicalCoframe B.cells).coeff k ∈ lowerGeneratorField c.top :=
    selected_physical_coframes_mem_lower c B hB k
  obtain ⟨UL, hULr, hULp, _⟩ := upper_cap_exterior_regular_lift c P b hP
  obtain ⟨UR, hURr, hURp, _⟩ := lower_cap_exterior_regular_lift c P b hP
  obtain ⟨VL, hVLr, hVLp, hVLlo⟩ := upper_cap_exterior_regular_lift c Q d hQ
  obtain ⟨VR, hVRr, hVRp, hVRlo⟩ := lower_cap_exterior_regular_lift c Q d hQ
  obtain ⟨AL, AR, hALp, hARp, hALr, hARr⟩ := selected_core_physical_lifts c A hA
  obtain ⟨BL, BR, hBLp, hBRp, hBLr, hBRr⟩ := selected_core_physical_lifts c B hB
  let L₀ := c.selectedCoreLeftPolynomial A hA
  let R₀ := c.selectedCoreRightPolynomial A hA
  let L₁ := c.selectedCoreLeftPolynomial B hB
  let R₁ := c.selectedCoreRightPolynomial B hB
  have hUL (k : ℕ) (hk : k < p) : (UL.map c.regularResidue).coeff k = L₀.coeff k := by
    rw [← show AL.map c.regularResidue = L₀ from hALr]
    apply local_residue_coeff_eq_of_physical c
    rw [hULp k (by omega), ← cellPhysicalCoframe_profile_rotate, hALp]
    exact (hsource k hk).2
  have hUR (k : ℕ) (hk : k < p) : (UR.map c.regularResidue).coeff k = R₀.coeff k := by
    rw [← show AR.map c.regularResidue = R₀ from hARr]
    apply local_residue_coeff_eq_of_physical c
    rw [hURp k (by omega), ← cellPhysicalCoframe_profile, hARp]
    exact (hsource k hk).1
  have matched := one_anchor_cap_residue_pair c P Q hP hQ hPmax hQmax hwhole
  have hproduct (k : ℕ) (hk : k < p) :
      (VL.map c.regularResidue * R₁).coeff k = (L₁ * R₁).coeff k ∧
      (L₁ * VR.map c.regularResidue).coeff k = (L₁ * R₁).coeff k := by
    let j : ℕ+ := ⟨p + (c.top : ℕ) - k, by omega⟩
    have hj : c.top < j := by change (c.top : ℕ) < p + (c.top : ℕ) - k; omega
    have hjz : (j : ℤ) = (p : ℤ) + (c.top : ℤ) - k := by
      change ((p + (c.top : ℕ) - k : ℕ) : ℤ) = _
      omega
    have hgP₁ := one_anchor_upper_cap_gradient c P b hP UL hULr hj (k := k)
      (by omega) (by omega) (by rwa [hbP])
    have hgP₂ := one_anchor_lower_cap_gradient c P b hP UR hURr hj (k := k)
      (by omega) (by omega) (by rwa [haP])
    have hgQ₁ := one_anchor_upper_cap_gradient c Q d hQ VL hVLr hj (k := k)
      (by omega) (by omega) (by rwa [hbQ])
    have hgQ₂ := one_anchor_lower_cap_gradient c Q d hQ VR hVRr hj (k := k)
      (by omega) (by omega) (by rwa [haQ])
    change _ = (UL.map c.regularResidue * R₀).coeff k at hgP₁
    change _ = (L₀ * UR.map c.regularResidue).coeff k at hgP₂
    change _ = (VL.map c.regularResidue * R₁).coeff k at hgQ₁
    change _ = (L₁ * VR.map c.regularResidue).coeff k at hgQ₂
    have he₁ : (UL.map c.regularResidue * R₀).coeff k = (L₀ * R₀).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      rw [hUL i.1 (by omega)]
    have he₂ : (L₀ * UR.map c.regularResidue).coeff k = (L₀ * R₀).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      rw [hUR i.2 (by omega)]
    have hcores : (L₀ * R₀).coeff k = (L₁ * R₁).coeff k :=
      c.selected_core_polynomial_product_coeff_eq A B hA hB k (by omega)
    let deriv := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
    rcases matched with h | h
    · have h1 := congrArg Prod.snd h.1
      have h2 := congrArg Prod.snd h.2
      exact ⟨hgQ₁.symm.trans ((congrArg deriv h1.symm).trans (hgP₁.trans (he₁.trans hcores))),
        hgQ₂.symm.trans ((congrArg deriv h2.symm).trans (hgP₂.trans (he₂.trans hcores)))⟩
    · have h1 := congrArg Prod.snd h.1
      have h2 := congrArg Prod.snd h.2
      exact ⟨hgQ₁.symm.trans ((congrArg deriv h2.symm).trans (hgP₂.trans (he₂.trans hcores))),
        hgQ₂.symm.trans ((congrArg deriv h1.symm).trans (hgP₁.trans (he₁.trans hcores)))⟩
  have hBLlo (k : ℕ) (_ : k < p) : c.regularEmbedding (BL.coeff k) ∈ lowerGeneratorField c.top :=
    mapped_coeff_mem_of_image c.regularEmbedding hBLp k _ (hBd k).1
  have hBRlo (k : ℕ) (_ : k < p) : c.regularEmbedding (BR.coeff k) ∈ lowerGeneratorField c.top :=
    mapped_coeff_mem_of_image c.regularEmbedding hBRp k _ (hBd k).2
  have hleft := local_coframe_eq_of_canceled_product c VL BL R₁
    (c.selected_core_right_constant B hB) (fun k _ => hVLlo (by omega) k) hBLlo
    (fun k hk => by rw [hBLr]; exact (hproduct k hk).1)
  have hright := local_coframe_eq_of_canceled_product c VR BR L₁
    (c.selected_core_left_constant B hB) (fun k _ => hVRlo (by omega) k) hBRlo
    (fun k hk => by rw [mul_comm, hBRr, mul_comm _ L₁]; exact (hproduct k hk).2)
  intro k hk
  specialize hleft k hk
  specialize hright k hk
  rw [hVLp k (by omega), ← cellPhysicalCoframe_profile_rotate, hBLp] at hleft
  rw [hVRp k (by omega), ← cellPhysicalCoframe_profile, hBRp] at hright
  exact ⟨hright, hleft⟩

set_option maxHeartbeats 3500000 in
/-- An ordered short-cap residue returns the mate's actual outgoing band
at its short exterior, without any bound on either other margin. -/
theorem one_anchor_lower_band_of_source_window {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none))
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ k < p, (cellPhysicalCoframe P.cells).coeff k = (cellPhysicalCoframe A.cells).coeff k) →
    ∀ k < p, (cellPhysicalCoframe Q.cells).coeff k = (cellPhysicalCoframe B.cells).coeff k := by
  intro A B hsource
  have hA : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
  have hB : cellSchur Y hY.1 = B.schur := (originalSelectedProfile_schur Q d).symm
  obtain ⟨U, hUr, hUp, _⟩ := lower_cap_exterior_regular_lift c P b hP
  obtain ⟨V, hVr, hVp, hVlo⟩ := lower_cap_exterior_regular_lift c Q d hQ
  obtain ⟨_, AR, _, hARp, _, hARr⟩ := selected_core_physical_lifts c A hA
  obtain ⟨_, BR, _, hBRp, _, hBRr⟩ := selected_core_physical_lifts c B hB
  let L₀ := c.selectedCoreLeftPolynomial A hA
  let R₀ := c.selectedCoreRightPolynomial A hA
  let L₁ := c.selectedCoreLeftPolynomial B hB
  let R₁ := c.selectedCoreRightPolynomial B hB
  have hU (k : ℕ) (hk : k < p) : (U.map c.regularResidue).coeff k = R₀.coeff k := by
    rw [← show AR.map c.regularResidue = R₀ from hARr]
    apply local_residue_coeff_eq_of_physical c
    rw [hUp k (by omega), ← cellPhysicalCoframe_profile, hARp]
    exact hsource k hk
  have hprod (k : ℕ) (hk : k < p) :
      (L₁ * V.map c.regularResidue).coeff k = (L₁ * R₁).coeff k := by
    let j : ℕ+ := ⟨p + (c.top : ℕ) - k, by omega⟩
    have hj : c.top < j := by change (c.top : ℕ) < p + (c.top : ℕ) - k; omega
    have hjz : (j : ℤ) = (p : ℤ) + (c.top : ℤ) - k := by
      change ((p + (c.top : ℕ) - k : ℕ) : ℤ) = _
      omega
    have h₀ := one_anchor_lower_cap_gradient c P b hP U hUr hj (k := k)
      (by omega) (by omega) (by rwa [ha])
    have h₁ := one_anchor_lower_cap_gradient c Q d hQ V hVr hj (k := k)
      (by omega) (by omega) (by rwa [hb])
    rw [one_anchor_lower_cap_response c P b hP] at h₀
    rw [one_anchor_lower_cap_response c Q d hQ, ← hcap, h₀] at h₁
    refine h₁.symm.trans ?_
    change (L₀ * U.map c.regularResidue).coeff k = _
    have he : (L₀ * U.map c.regularResidue).coeff k = (L₀ * R₀).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      rw [hU i.2 (by omega)]
    exact he.trans (c.selected_core_polynomial_product_coeff_eq A B hA hB k (by omega))
  have hBRlo (k : ℕ) (_ : k < p) : c.regularEmbedding (BR.coeff k) ∈ lowerGeneratorField c.top :=
    mapped_coeff_mem_of_image c.regularEmbedding hBRp k _ (selected_physical_coframes_mem_lower c B hB k).2
  have hright := local_coframe_eq_of_canceled_product c V BR L₁
    (c.selected_core_left_constant B hB) (fun k _ => hVlo (by omega) k) hBRlo
    (fun k hk => by rw [mul_comm, hBRr, mul_comm _ L₁]; exact hprod k hk)
  intro k hk
  specialize hright k hk
  rw [hVp k (by omega), ← cellPhysicalCoframe_profile, hBRp] at hright
  exact hright

end SkewAreaInduction
