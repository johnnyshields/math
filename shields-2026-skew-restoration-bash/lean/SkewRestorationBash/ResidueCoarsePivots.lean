/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.TransportCoefficient
import SkewCornerDescent.Matrix.ResidueEndpointGradient
import SkewRestorationBash.RegularNativeStencil

/-!
# Physical pivot equations in the selected residue field

The retained input rows give the pivot system by multiplying the actual
creation column by the reduced raw Toeplitz matrix. The selected physical
generator is evaluated in its residue, not introduced as a free variable.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial

section ActualResidue

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)

/-- The raw positive alphabet reduced at this one original selected prime. -/
noncomputable def residuePhysicalLetters (k : ℕ) : OtherField c.top :=
  c.residueMap (CornerGluing.hh k)

@[simp] theorem residuePhysicalLetters_zero : residuePhysicalLetters c 0 = 1 := by
  simp [residuePhysicalLetters, CornerGluing.hh_zero]

/-- The actual raw Toeplitz matrix reduced at the one original prime. -/
noncomputable def residuePhysicalRawMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (OtherField c.top) :=
  Shields.toeplitzLower (residuePhysicalLetters c) n

/-- The matrix uses the signed physical row--column difference, including all
literal units and zeros of the reduced raw alphabet. -/
theorem residuePhysicalRawMatrix_apply {n : ℕ} (i j : Fin n) :
    residuePhysicalRawMatrix c n i j =
      c.residueMap (CornerGluing.hh ((i.val : ℤ) - (j.val : ℤ))) := by
  unfold residuePhysicalRawMatrix
  rw [Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, residuePhysicalLetters, Nat.cast_sub h]
  · rw [ite_eq_right h, CornerGluing.hh_of_neg (by omega), map_zero]

/-- A lawful surviving raw derivative has its actual elementary direction in
the residue field. At the selected top it is zero for the protected directions
being used here; no selected coordinate is treated as a free variable. -/
theorem residue_physical_letter_higher_derivative (j : ℕ+) (hj : c.top < j) (k : ℕ) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (residuePhysicalLetters c k) =
      if k = (j : ℕ) then 1 else 0 := by
  simpa only [residuePhysicalLetters, Int.natCast_inj] using
    c.residue_hh_higher_derivative j hj (k : ℤ)

end ActualResidue

section PivotSystem

variable {K : Type*} [CommRing K] {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) K
local notation "Vec" => Fin (n + 1) → K

private noncomputable def placedGridColumn {J : Type*} [Fintype J]
    (grid : J ↪ Fin (n + 1)) (x : J → K) : Vec :=
  ∑ j : J, Pi.single (grid j) (x j)

private theorem placed_grid_column_at {J : Type*} [Fintype J]
    (grid : J ↪ Fin (n + 1)) (x : J → K) (j : J) :
    placedGridColumn grid x (grid j) = x j := by
  classical
  simp only [placedGridColumn, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro k _ hk
    have hne : grid j ≠ grid k := fun h => hk (grid.injective h.symm)
    rw [Pi.single_eq_of_ne hne]
  · simp

private theorem mul_placed_grid_column {J : Type*} [Fintype J] (A : Mat)
    (grid : J ↪ Fin (n + 1)) (x : J → K) (i : Fin (n + 1)) :
    (A *ᵥ placedGridColumn grid x) i = ∑ j : J, A i (grid j) * x j := by
  classical
  simp only [placedGridColumn, Matrix.mulVec_sum, Matrix.mulVec_single, Finset.sum_apply,
    Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- Place the nonconstant coefficients of the native quotient in their literal
retained grid positions. The constant coefficient is the fixed unit. -/
noncomputable def gridQuotientColumn {J : Type*} [Fintype J]
    (grid : J ↪ Fin (n + 1)) (x : J → K) : Vec :=
  Pi.single 0 1 + placedGridColumn grid x

/-- The pivot matrix consists of the actual retained rows and locally allowed
positive grid coefficients of the convolved raw multiplier. -/
noncomputable def coarsePivotMatrix {I J : Type*} (raw gamma : ℕ → K)
    (rows : I ↪ Fin (n + 1)) (grid : J ↪ Fin (n + 1)) : Matrix I J K :=
  (Shields.toeplitzLower (Shields.convCoeff raw gamma) (n + 1)).submatrix rows grid

/-- The actual right-hand side is minus the raw--native multiplier applied to
the true starting unit; it is not a picked coefficient of the whole. -/
noncomputable def coarsePivotConstant {I : Type*} (raw gamma : ℕ → K)
    (rows : I ↪ Fin (n + 1)) : I → K :=
  fun i => -Shields.convCoeff raw gamma (rows i).val

private theorem mul_grid_quotient_column {J : Type*} [Fintype J] (A : Mat)
    (grid : J ↪ Fin (n + 1)) (x : J → K) (i : Fin (n + 1)) :
    (A *ᵥ gridQuotientColumn grid x) i = A i 0 + ∑ j : J, A i (grid j) * x j := by
  classical
  simp only [gridQuotientColumn, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, mul_placed_grid_column]

/-- Read the actual finite pivot equations on the retained physical input
rows. The hypothesis is a native module factorization of the actual creation
column. The equations themselves are a consequence of the real submatrix
inverse, not an additional native recognition hypothesis. -/
theorem actual_coarse_pivot_equations {I C J : Type*} [Fintype I] [Fintype C]
    [Fintype J] [DecidableEq I] (raw gamma : ℕ → K) (rows : I ↪ Fin (n + 1))
    (cols : C ↪ Fin (n + 1)) (grid : J ↪ Fin (n + 1)) (B : Matrix C I K)
    (x : J → K)
    (hAB : (Shields.toeplitzLower raw (n + 1)).submatrix rows cols * B = 1)
    (hfactor : creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (n + 1)) (Pi.single 0 1) =
      Shields.toeplitzLower gamma (n + 1) *ᵥ gridQuotientColumn grid x) :
    coarsePivotMatrix raw gamma rows grid *ᵥ x = coarsePivotConstant raw gamma rows := by
  classical
  have h := creation_column_on_retained_rows rows cols (Shields.toeplitzLower raw (n + 1))
    B (Pi.single 0 1) hAB
  rw [hfactor, Matrix.mulVec_mulVec, Shields.toeplitzLower_mul] at h
  funext i
  have hi := congrFun h i
  change (Shields.toeplitzLower (Shields.convCoeff raw gamma) (n + 1) *ᵥ
    gridQuotientColumn grid x) (rows i) = 0 at hi
  have hfirst : Shields.toeplitzLower (Shields.convCoeff raw gamma) (n + 1) (rows i) 0 =
      Shields.convCoeff raw gamma (rows i).val := by
    simp only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [mul_grid_quotient_column, hfirst] at hi
  change (∑ j : J, Shields.toeplitzLower (Shields.convCoeff raw gamma) (n + 1)
    (rows i) (grid j) * x j) = -Shields.convCoeff raw gamma (rows i).val
  exact eq_neg_of_add_eq_zero_right hi

/-- Literal coefficient of a grid-shifted native raw column on a retained
row; it is zero above the physical diagonal. -/
theorem coarsePivotMatrix_apply {I J : Type*} (raw gamma : ℕ → K)
    (rows : I ↪ Fin (n + 1)) (grid : J ↪ Fin (n + 1)) (i : I) (j : J) :
    coarsePivotMatrix raw gamma rows grid i j =
      if (grid j).val ≤ (rows i).val then
        Shields.convCoeff raw gamma ((rows i).val - (grid j).val) else 0 := rfl

private theorem submatrix_mul_supported {I C : Type*} [Fintype C]
    (H : Mat) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (v : Vec)
    (hv : ∀ j ∉ Set.range cols, v j = 0) :
    H.submatrix rows cols *ᵥ (v ∘ cols) = (H *ᵥ v) ∘ rows := by
  classical
  funext i
  change (∑ c : C, H (rows i) (cols c) * v (cols c)) = ∑ j, H (rows i) j * v j
  calc
    _ = ∑ j ∈ (Finset.univ : Finset C).image cols, H (rows i) j * v j :=
      (Finset.sum_image cols.injective.injOn).symm
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      rw [hv j (fun ⟨c, hc⟩ => hj (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)),
        mul_zero]

/-- The homogeneous grid system is injective, with no new inverse assumption.
Every allowed shifted native column must be supported on actual retained
physical columns; the original full inverse then kills the homogeneous solve. -/
theorem coarse_pivot_homogeneous_zero {I C J : Type*} [Fintype I] [Finite C]
    [Fintype J] [DecidableEq C] (raw gamma : ℕ → K) (rows : I ↪ Fin (n + 1))
    (cols : C ↪ Fin (n + 1)) (grid : J ↪ Fin (n + 1)) (B : Matrix C I K)
    (hBA : B * (Shields.toeplitzLower raw (n + 1)).submatrix rows cols = 1)
    (hgamma : gamma 0 = 1)
    (hsupp : ∀ j ∉ Set.range cols, ∀ k : J,
      Shields.toeplitzLower gamma (n + 1) j (grid k) = 0)
    (x : J → K) (hx : coarsePivotMatrix raw gamma rows grid *ᵥ x = 0) :
    x = 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let H : Mat := Shields.toeplitzLower raw (n + 1)
  let G := toeplitzGaugeUnit (n + 1) hgamma
  let u : Vec := placedGridColumn grid x
  let v : Vec := (G : Mat) *ᵥ u
  have hv (j : Fin (n + 1)) (hj : j ∉ Set.range cols) : v j = 0 := by
    change (Shields.toeplitzLower gamma (n + 1) *ᵥ placedGridColumn grid x) j = _
    rw [mul_placed_grid_column]
    exact Finset.sum_eq_zero fun k _ => by rw [hsupp j hj k, zero_mul]
  have hrow : (H *ᵥ v) ∘ rows = 0 := by
    funext i
    change (Shields.toeplitzLower raw (n + 1) *ᵥ
      (Shields.toeplitzLower gamma (n + 1) *ᵥ placedGridColumn grid x)) (rows i) = 0
    rw [Matrix.mulVec_mulVec, Shields.toeplitzLower_mul, mul_placed_grid_column]
    exact congrFun hx i
  have hret : H.submatrix rows cols *ᵥ (v ∘ cols) = 0 :=
    (submatrix_mul_supported H rows cols v hv).trans hrow
  have hcol : v ∘ cols = 0 := by
    have h := congrArg (B *ᵥ ·) hret
    rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  have hv0 : v = 0 := by
    funext j
    by_cases hj : j ∈ Set.range cols
    · obtain ⟨k, rfl⟩ := hj
      exact congrFun hcol k
    · exact hv j hj
  have hu : u = 0 := by
    have h := congrArg ((↑G⁻¹ : Mat) *ᵥ ·) hv0
    change (↑G⁻¹ : Mat) *ᵥ ((G : Mat) *ᵥ u) = _ at h
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  funext j
  exact (placed_grid_column_at grid x j).symm.trans (congrFun hu (grid j))

/-- The actual coefficients are fixed whenever the physical finite pivot
equations have fixed entries and right side. Homogeneous uniqueness is
supplied by the original cap, not by a second stipulated coarse inverse. -/
theorem fixed_actual_coarse_quotient {R : Type*} [CommSemiring R] [Algebra R K]
    {I C J : Type*} [Fintype I] [Fintype C] [Fintype J] [DecidableEq I] [DecidableEq C]
    (δ : Derivation R K K) (raw gamma : ℕ → K) (rows : I ↪ Fin (n + 1))
    (cols : C ↪ Fin (n + 1)) (grid : J ↪ Fin (n + 1)) (B : Matrix C I K)
    (hAB : (Shields.toeplitzLower raw (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (n + 1)).submatrix rows cols = 1)
    (hgamma : gamma 0 = 1)
    (hsupp : ∀ j ∉ Set.range cols, ∀ k : J,
      Shields.toeplitzLower gamma (n + 1) j (grid k) = 0)
    (x : J → K)
    (hfactor : creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (n + 1)) (Pi.single 0 1) =
      Shields.toeplitzLower gamma (n + 1) *ᵥ gridQuotientColumn grid x)
    (hentry : ∀ i j, δ (coarsePivotMatrix raw gamma rows grid i j) = 0)
    (hconstant : ∀ i, δ (coarsePivotConstant raw gamma rows i) = 0) :
    ∀ j, δ (x j) = 0 := by
  have h := actual_coarse_pivot_equations raw gamma rows cols grid B x hAB hfactor
  have hM : matrixDerivative δ (coarsePivotMatrix raw gamma rows grid) = 0 :=
    Matrix.ext hentry
  have hconst : columnDerivative δ (coarsePivotConstant raw gamma rows) = 0 :=
    funext hconstant
  have hd := congrArg (columnDerivative δ) h
  rw [column_derivative_mulVec, hM, Matrix.zero_mulVec, zero_add, hconst] at hd
  exact congrFun (coarse_pivot_homogeneous_zero raw gamma rows cols grid B hBA hgamma
    hsupp (columnDerivative δ x) hd)

end PivotSystem

section CoarseConstancy

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)

/-- Over the actual residue, a row-probe monic quotient is fixed when the
spectator fixes its original coarse image and the low leading coefficient. -/
theorem residue_monic_row_quotient_fixed {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (m M : ℕ+)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hy : δ (c.residueMap (ω.modifiedGenerator hω m)) = 0)
    (hc : δ (c.residueMap (pderiv M (ω.modifiedGenerator hω m))) = 0) :
    δ (c.residueMap (ω.modifiedGenerator hω m) /
      c.residueMap (pderiv M (ω.modifiedGenerator hω m))) = 0 := by
  rw [δ.leibniz_div_const _ _ hc, hy, smul_zero]

/-- A finite compensated spectator in the original residue. All nonzero
directions use surviving generators strictly above the selected prime. -/
noncomputable def protectedResidueSpectator {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) :
    Derivation ℚ (OtherField c.top) (OtherField c.top) :=
  ∑ i : I, weight i • residueGeneratorDeriv c.top ⟨index i, ne_of_gt (hindex i)⟩

theorem protectedResidueSpectator_apply {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top)
    (x : OtherField c.top) :
    protectedResidueSpectator c index hindex weight x =
      ∑ i : I, weight i * residueGeneratorDeriv c.top ⟨index i, ne_of_gt (hindex i)⟩ x := by
  let ev : Derivation ℚ (OtherField c.top) (OtherField c.top) →+ OtherField c.top :=
    ⟨⟨fun f => f x, rfl⟩, fun _ _ => Derivation.add_apply x⟩
  change ev (∑ i : I, weight i • residueGeneratorDeriv c.top
    ⟨index i, ne_of_gt (hindex i)⟩) = _
  rw [map_sum]
  rfl

/-- The complete raw tangent of the compensated spectator, including the
selected slot and the fixed physical unit. -/
theorem protected_residue_spectator_raw {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top)
    (k : ℕ) :
    protectedResidueSpectator c index hindex weight (residuePhysicalLetters c k) =
      ∑ i : I, if k = (index i : ℕ) then weight i else 0 := by
  rw [protectedResidueSpectator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [residue_physical_letter_higher_derivative c (index i) (hindex i) k]
  split_ifs <;> simp

/-- The spectator kills low polynomial coefficients after their exact
original residue evaluation, even if they use the selected top. -/
theorem protected_residue_spectator_fixes_low {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top)
    (f : CornerGluing.Lambda) (hf : polynomialSpan f ≤ (c.top : ℕ)) :
    protectedResidueSpectator c index hindex weight (c.residueMap f) = 0 := by
  rw [protectedResidueSpectator_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hlow := residueLowerField_mono (hindex i).le (c.residue_span_mem_lower hf)
  rw [residueGeneratorDeriv_lower c.top ⟨index i, ne_of_gt (hindex i)⟩ hlow, mul_zero]

/-- The low leading coefficient of every actual coarse image is fixed by a
protected spectator; only constancy of the coarse images themselves remains
in the hypothesis. The result uses the actual row-function normalization. -/
theorem protected_residue_monic_coarse_fixed {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ)) (m M : ℕ+)
    (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width)
    {I : Type*} [Fintype I] (index : I → ℕ+) (hindex : ∀ i, c.top < index i)
    (weight : I → OtherField c.top)
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap (ω.modifiedGenerator hω m)) = 0) :
    protectedResidueSpectator c index hindex weight
      (c.residueMap (ω.modifiedGenerator hω m) /
        c.residueMap (pderiv M (ω.modifiedGenerator hω m))) = 0 := by
  let δ := protectedResidueSpectator c index hindex weight
  have hlow (f : CornerGluing.Lambda) (hf : (polynomialSpan f : ℤ) < ω.period) :
      δ (c.residueMap f) = 0 := by
    have hS : (polynomialSpan f : ℤ) ≤ (c.top : ℤ) := hf.le.trans hp
    exact protected_residue_spectator_fixes_low c index hindex weight f (by exact_mod_cast hS)
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  have hA := hlow _ (hω.normal_mark_spans.1.trans_lt hw)
  have hB := hlow _ (hω.normal_mark_spans.2.trans_lt hw)
  have hT := hlow _ (hω.normalTheta_span_le.trans_lt (max_lt hp₀ (by omega)))
  have hC := hlow _ (hω.normalC_span_le.trans_lt (max_lt hp₀ (by omega)))
  apply residue_monic_row_quotient_fixed c hω m M δ hy
  rw [hω.pderiv_modifiedGenerator_top m M hM]
  simp only [map_mul, map_pow, map_neg, map_one]
  simp [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hT, hC]

end CoarseConstancy

end SkewRestorationBash
