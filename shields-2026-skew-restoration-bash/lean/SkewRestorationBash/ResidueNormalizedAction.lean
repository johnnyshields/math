/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueCoarsePivots

/-!
# Actual normalized spectator action in the selected residue

The same original residue alphabet is used in both moving gauges. The full
negative submatrix inverses remain in the response; no differentiated inverse
or gauge is held fixed by fiat.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

private theorem residue_toeplitz_commute {K : Type*} [CommRing K] (n : ℕ) (a b : ℕ → K) :
    Commute (Shields.toeplitzLower a (n + 1)) (Shields.toeplitzLower b (n + 1)) := by
  have h (f : ℕ → K) : powerSeriesToeplitz n (PowerSeries.mk f) =
      Shields.toeplitzLower f (n + 1) := by
    change Shields.toeplitzLower (fun i => PowerSeries.coeff i (PowerSeries.mk f)) (n + 1) = _
    simp only [PowerSeries.coeff_mk]
  change Shields.toeplitzLower a (n + 1) * Shields.toeplitzLower b (n + 1) = _
  rw [← h a, ← h b, ← map_mul, ← map_mul, mul_comm]

-- The matrix identities use the algebra-induced module, independently of the
-- rational residue construction's choice of scalar action.
noncomputable local instance (priority := 1100) residueActionIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

private noncomputable def residueDerivationAsInteger (N : ℕ+)
    (δ : Derivation ℚ (OtherField N) (OtherField N)) :
    Derivation ℤ (OtherField N) (OtherField N) := by
  let K := OtherField N
  let f : K →+ K := δ.toLinearMap.toAddMonoidHom
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro q x
        rw [RingHom.id_apply]
        have hsource := int_smul_eq_zsmul
          ((inferInstance : Algebra ℤ (OtherField N)).toModule) q x
        have htarget := int_smul_eq_zsmul (residueActionIntModule (K := OtherField N)) q (f x)
        exact (congrArg f hsource).trans ((map_zsmul f q x).trans htarget.symm)
      map_one_eq_zero' := δ.map_one_eq_zero'
      leibniz' := δ.leibniz' }

private theorem normalized_raw_response_of_fixed_quotient {K : Type*} [CommRing K] [Algebra ℤ K]
    {n : ℕ} {I C J D : Type*} [Fintype I] [Fintype C] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq C] [DecidableEq J] [DecidableEq D]
    (raw : ℕ → K) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I K)
    (rows' : J ↪ Fin (n + 1)) (cols' : D ↪ Fin (n + 1)) (B' : Matrix D J K)
    (G G' : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ)
    (hAB : (Shields.toeplitzLower raw (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (n + 1)).submatrix rows cols = 1)
    (hAB' : (Shields.toeplitzLower raw (n + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower raw (n + 1)).submatrix rows' cols' = 1)
    (d : Derivation ℤ K K) (u : ℕ → K) (hu : u 0 = 1)
    (hfix : ∀ k < n + 1, d (u k) = 0)
    (hquotient : G = G' * toeplitzGaugeUnit (n + 1) hu)
    (hG : ↑G = Shields.toeplitzLower (columnCoefficients
      (creationColumn (embeddedNegativeInverse rows cols B) (Shields.toeplitzLower raw (n + 1))
        (Pi.single 0 1))) (n + 1))
    (hG' : ↑G' = Shields.toeplitzLower (columnCoefficients
      (creationColumn (embeddedNegativeInverse rows' cols' B') (Shields.toeplitzLower raw (n + 1))
        (Pi.single 0 1))) (n + 1)) :
    let v : Fin (n + 1) → K := fun k => d (raw k.val)
    normalizedInverse G (embeddedNegativeInverse rows cols B) *ᵥ v =
      normalizedInverse G' (embeddedNegativeInverse rows' cols' B') *ᵥ v := by
  let Mat := Matrix (Fin (n + 1)) (Fin (n + 1)) K
  let H := Shields.toeplitzLower raw (n + 1)
  let T := matrixDerivative d H
  let e : Fin (n + 1) → K := Pi.single 0 1
  let U := toeplitzGaugeUnit (n + 1) hu
  have hT : T = Shields.toeplitzLower (fun k => d (raw k)) (n + 1) :=
    matrix_derivative_toeplitz_lower d raw (n + 1)
  have hv : T *ᵥ e = fun k : Fin (n + 1) => d (raw k.val) := by
    rw [hT]
    exact toeplitz_lower_mulVec_first _ n
  have hU : matrixDerivative d (U : Mat) = 0 := by
    change matrixDerivative d (Shields.toeplitzLower u (n + 1)) = 0
    rw [matrix_derivative_toeplitz_lower]
    apply Matrix.ext
    intro i j
    by_cases hij : j.val ≤ i.val
    · rw [Shields.toeplitzLower_apply, ite_eq_left hij,
        hfix _ ((Nat.sub_le _ _).trans_lt i.isLt)]
      rfl
    · rw [Shields.toeplitzLower_apply, ite_eq_right hij]
      rfl
  have hcreate (g : Fin (n + 1) → K) :
      Shields.toeplitzLower (columnCoefficients g) (n + 1) *ᵥ e = g := by
    rw [toeplitz_lower_mulVec_first]
    funext i
    simp only [columnCoefficients, dite_eq_left i.isLt]
  change normalizedInverse G (embeddedNegativeInverse rows cols B) *ᵥ
    (fun k : Fin (n + 1) => d (raw k.val)) = _
  rw [← hv]
  exact normalized_direction_eq_of_fixed_quotient d G G' U
    (embeddedNegativeInverse rows cols B) (embeddedNegativeInverse rows' cols' B') H e
    hquotient hU (by rw [hG']; exact residue_toeplitz_commute _ _ _) (column_derivative_basis d 0)
    (embedded_negative_inverse_derivative d rows cols H B hAB hBA)
    (embedded_negative_inverse_derivative d rows' cols' H B' hAB' hBA')
    (by rw [hG]; exact hcreate _) (by rw [hG']; exact hcreate _)
    (by
      change Commute (↑G : Mat) T
      rw [hG, hT]
      exact residue_toeplitz_commute _ _ _)
    (by
      change Commute (↑G' : Mat) T
      rw [hG', hT]
      exact residue_toeplitz_commute _ _ _)

/-- The fixed relative Toeplitz quotient gives equality of the complete
normalized action on the original compensated tangent in its selected
residue. Both inverses are the actual independently retained submatrices. -/
theorem residue_actual_normalized_response_of_fixed_quotient
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n : ℕ} {I C J D : Type*} [Fintype I] [Fintype C] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq C] [DecidableEq J] [DecidableEq D]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top))
    (rows' : J ↪ Fin (n + 1)) (cols' : D ↪ Fin (n + 1)) (B' : Matrix D J (OtherField c.top))
    (h0 : 0 ∉ Set.range cols) (h0' : 0 ∉ Set.range cols')
    (hAB : (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols = 1)
    (hAB' : (residuePhysicalRawMatrix c (n + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (residuePhysicalRawMatrix c (n + 1)).submatrix rows' cols' = 1)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (u : ℕ → OtherField c.top) (hu : u 0 = 1)
    (hfix : ∀ k < n + 1, δ (u k) = 0)
    (hquotient : physicalCapGauge (residuePhysicalRawMatrix c (n + 1)) rows cols B h0 =
      physicalCapGauge (residuePhysicalRawMatrix c (n + 1)) rows' cols' B' h0' *
        toeplitzGaugeUnit (n + 1) hu) :
    let H := residuePhysicalRawMatrix c (n + 1)
    let v : Fin (n + 1) → OtherField c.top := fun k => δ (residuePhysicalLetters c k.val)
    normalizedInverse (physicalCapGauge H rows cols B h0)
        (embeddedNegativeInverse rows cols B) *ᵥ v =
      normalizedInverse (physicalCapGauge H rows' cols' B' h0')
        (embeddedNegativeInverse rows' cols' B') *ᵥ v := by
  let K := OtherField c.top
  let d : Derivation ℤ K K := residueDerivationAsInteger c.top δ
  let H := residuePhysicalRawMatrix c (n + 1)
  let G := physicalCapGauge H rows cols B h0
  let G' := physicalCapGauge H rows' cols' B' h0'
  have hd (x : K) : d x = δ x := rfl
  have hf (k : ℕ) (hk : k < n + 1) : d (u k) = 0 := (hd _).trans (hfix k hk)
  have h := normalized_raw_response_of_fixed_quotient (residuePhysicalLetters c)
    rows cols B rows' cols' B' G G' hAB hBA hAB' hBA' d u hu hf hquotient rfl rfl
  simpa only [hd] using h

end SkewRestorationBash
