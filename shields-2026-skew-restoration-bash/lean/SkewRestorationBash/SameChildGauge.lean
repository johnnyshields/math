/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeProfileFactorization
import SkewRestorationBash.ResidueNormalizedAction

/-!
# Relative gauges on the complete native child window

The actual grid factorization yields an equality of the moving Toeplitz
units. Their relative multiplier retains grid support under both the exact
reciprocal and convolution. The full child inverse is conjugated, not
replaced by a square minor on an internal band.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section Coefficients

variable {K : Type*} [CommRing K]

/-- The support condition for a series in the original coarse variable. -/
def NativeGridSupported (p : ℕ) (a : ℕ → K) : Prop := ∀ k, ¬ p ∣ k → a k = 0

/-- The actual finite Toeplitz convolution preserves grid support. -/
theorem native_grid_conv_supported {p : ℕ} {a b : ℕ → K}
    (ha : NativeGridSupported p a) (hb : NativeGridSupported p b) :
    NativeGridSupported p (Shields.convCoeff a b) := by
  intro k hk
  unfold Shields.convCoeff
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hd : p ∣ j
  · have hd' : ¬ p ∣ k - j := by
      intro he
      exact hk (by rw [← Nat.sub_add_cancel hjk]; exact dvd_add he hd)
    rw [ha _ hd', zero_mul]
  · rw [hb _ hd, mul_zero]

/-- Forming the actual reciprocal coefficients never introduces a
non-grid coefficient. -/
theorem native_grid_reciprocal_supported {p : ℕ} {a : ℕ → K}
    (ha : NativeGridSupported p a) : NativeGridSupported p (Shields.recipCoeff a) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact (hk (dvd_zero _)).elim
    | succ k =>
      rw [Shields.recipCoeff_succ, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      by_cases hd : p ∣ j
      · have hd' : ¬ p ∣ k + 1 - j := by
          intro he
          exact hk (by rw [← Nat.sub_add_cancel hjk.le]; exact dvd_add he hd)
        rw [ha _ hd', zero_mul]
      · rw [ih j hjk hd, mul_zero]

/-- The common native probe cancels from two actual moving gauges. The
resulting relative unit is again normalized and grid-supported. -/
theorem native_relative_toeplitz_unit {n p : ℕ}
    (G Gref Gprobe : (Matrix (Fin n) (Fin n) K)ˣ) (a b : ℕ → K)
    (ha : a 0 = 1) (hb : b 0 = 1)
    (hag : NativeGridSupported p a) (hbg : NativeGridSupported p b)
    (hG : G = Gprobe * toeplitzGaugeUnit n ha)
    (hR : Gref = Gprobe * toeplitzGaugeUnit n hb) :
    ∃ (u : ℕ → K) (hu : u 0 = 1), NativeGridSupported p u ∧
      G = Gref * toeplitzGaugeUnit n hu := by
  let u := Shields.convCoeff (Shields.recipCoeff b) a
  have hu : u 0 = 1 := by simp [u, Shields.convCoeff, ha]
  have hU : toeplitzGaugeUnit n hu = (toeplitzGaugeUnit n hb)⁻¹ * toeplitzGaugeUnit n ha := by
    apply Units.ext
    change Shields.toeplitzLower u n = Shields.toeplitzLower (Shields.recipCoeff b) n *
      Shields.toeplitzLower a n
    exact (Shields.toeplitzLower_mul (Shields.recipCoeff b) a n).symm
  refine ⟨u, hu, native_grid_conv_supported (native_grid_reciprocal_supported hbg) hag, ?_⟩
  rw [hG, hR, hU, mul_assoc, ← mul_assoc (toeplitzGaugeUnit n hb), mul_inv_cancel, one_mul]

end Coefficients

section QuotientColumn

variable {K : Type*} [CommRing K] {n : ℕ} {J : Type*} [Fintype J]
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) K
local notation "Vec" => Fin (n + 1) → K

/-- The quotient coefficients are placed at the actual variable columns and
extended by zero beyond the whole closed window. -/
noncomputable def nativeGridQuotientCoeffs (grid : J ↪ Fin (n + 1)) (x : J → K) : ℕ → K :=
  columnCoefficients (gridQuotientColumn grid x)

private theorem native_grid_column_def (grid : J ↪ Fin (n + 1)) (x : J → K) :
    gridQuotientColumn grid x = Pi.single 0 1 + ∑ j : J, Pi.single (grid j) (x j) := rfl

private theorem native_grid_coeff_at_fin (grid : J ↪ Fin (n + 1)) (x : J → K)
    (i : Fin (n + 1)) : nativeGridQuotientCoeffs grid x i.val = gridQuotientColumn grid x i := by
  simp only [nativeGridQuotientCoeffs, columnCoefficients, dite_eq_left i.isLt]

/-- The variable grid does not include the fixed unit. -/
theorem native_grid_quotient_coeff_zero (grid : J ↪ Fin (n + 1)) (x : J → K)
    (hz : 0 ∉ Set.range grid) : nativeGridQuotientCoeffs grid x 0 = 1 := by
  change nativeGridQuotientCoeffs grid x (0 : Fin (n + 1)).val = 1
  rw [native_grid_coeff_at_fin, native_grid_column_def]
  have h (j : J) : (0 : Fin (n + 1)) ≠ grid j := fun he => hz ⟨j, he.symm⟩
  simp only [Pi.add_apply, Pi.single_eq_same, Finset.sum_apply, Pi.single_eq_of_ne (h _),
    Finset.sum_const_zero, add_zero]

/-- The finite quotient is supported only on its native grid, including the
fixed starting unit. -/
theorem native_grid_quotient_coeff_supported {p : ℕ} (grid : J ↪ Fin (n + 1)) (x : J → K)
    (hg : ∀ j, p ∣ (grid j).val) : NativeGridSupported p (nativeGridQuotientCoeffs grid x) := by
  intro k hk
  by_cases hb : k < n + 1
  · let i : Fin (n + 1) := ⟨k, hb⟩
    change nativeGridQuotientCoeffs grid x i.val = 0
    rw [native_grid_coeff_at_fin, native_grid_column_def]
    have h0 : i ≠ 0 := by
      intro h
      apply hk
      have e := congrArg Fin.val h
      change k = 0 at e
      rw [e]
      exact dvd_zero _
    have h (j : J) : i ≠ grid j := by
      intro he
      have hd : p ∣ i.val := by rw [he]; exact hg j
      exact hk hd
    simp only [Pi.add_apply, Pi.single_eq_of_ne h0, Finset.sum_apply,
      Pi.single_eq_of_ne (h _), Finset.sum_const_zero, add_zero]
  · rw [nativeGridQuotientCoeffs, columnCoefficients, dite_eq_right hb]

/-- Fixing the actual grid solve fixes every coefficient of its normalized
quotient, including the constant one. -/
theorem native_grid_quotient_coeff_fixed
    (δ : K →+ K) (hOne : δ 1 = 0) (grid : J ↪ Fin (n + 1)) (x : J → K)
    (hx : ∀ j, δ (x j) = 0) (k : ℕ) : δ (nativeGridQuotientCoeffs grid x k) = 0 := by
  by_cases hb : k < n + 1
  · let i : Fin (n + 1) := ⟨k, hb⟩
    change δ (nativeGridQuotientCoeffs grid x i.val) = 0
    rw [native_grid_coeff_at_fin, native_grid_column_def, Pi.add_apply, Finset.sum_apply,
      map_add, map_sum]
    have h0 : δ ((Pi.single (0 : Fin (n + 1)) (1 : K) : Vec) i) = 0 := by
      by_cases hi : i = 0
      · rw [hi, Pi.single_eq_same, hOne]
      · rw [Pi.single_eq_of_ne hi, map_zero]
    rw [h0, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : i = grid j
    · rw [hj, Pi.single_eq_same, hx]
    · rw [Pi.single_eq_of_ne hj, map_zero]
  · rw [nativeGridQuotientCoeffs, columnCoefficients, dite_eq_right hb, map_zero]

/-- The proved physical coframe factorization is an equality of actual
Toeplitz units, not just of their tested action or of their entries below a
cut. All three leading coefficients are the physical unit. -/
theorem native_grid_vector_factorization_to_gauge
    (G Gprobe : Matˣ) (g gprobe : Vec) (grid : J ↪ Fin (n + 1)) (x : J → K)
    (hz : 0 ∉ Set.range grid)
    (hG : (G : Mat) = Shields.toeplitzLower (columnCoefficients g) (n + 1))
    (hprobe : (Gprobe : Mat) = Shields.toeplitzLower (columnCoefficients gprobe) (n + 1))
    (hfactor : g = (Gprobe : Mat) *ᵥ gridQuotientColumn grid x) :
    G = Gprobe * toeplitzGaugeUnit (n + 1) (native_grid_quotient_coeff_zero grid x hz) := by
  apply Units.ext
  rw [Units.val_mul, hG, hprobe]
  let u := nativeGridQuotientCoeffs grid x
  let b := columnCoefficients gprobe
  let a := columnCoefficients g
  change Shields.toeplitzLower a (n + 1) =
    Shields.toeplitzLower b (n + 1) * Shields.toeplitzLower u (n + 1)
  rw [Shields.toeplitzLower_mul]
  let e : Vec := Pi.single 0 1
  have he : Shields.toeplitzLower u (n + 1) *ᵥ e = gridQuotientColumn grid x := by
    rw [show e = Pi.single 0 1 from rfl, toeplitz_lower_mulVec_first]
    exact funext (native_grid_coeff_at_fin grid x)
  have hcol : Shields.toeplitzLower (Shields.convCoeff b u) (n + 1) *ᵥ e = g := by
    rw [← Shields.toeplitzLower_mul, ← Matrix.mulVec_mulVec, he]
    rw [hprobe] at hfactor
    exact hfactor.symm
  rw [show e = Pi.single 0 1 from rfl, toeplitz_lower_mulVec_first] at hcol
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h]
    let k : Fin (n + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk := congrFun hcol k
    change a k.val = Shields.convCoeff b u k.val
    rw [hk]
    simp only [a, columnCoefficients, dite_eq_left k.isLt]
  · rw [ite_eq_right h, ite_eq_right h]

end QuotientColumn

open SkewCornerDescent.Matrix

/-- Apply the exact moving-gauge identity to the reference and the actual
same-span row probe. The factorization is the checked native vector
factorization, and the fixed coordinates are the actual coarse solve. -/
theorem residue_reference_action_of_native_factorization
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ}
    {I C I₀ C₀ J : Type*} [Fintype I] [Fintype C] [Fintype I₀] [Fintype C₀]
    [Fintype J] [DecidableEq I] [DecidableEq C] [DecidableEq I₀] [DecidableEq C₀]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top))
    (rows₀ : I₀ ↪ Fin (n + 1)) (cols₀ : C₀ ↪ Fin (n + 1))
    (B₀ : Matrix C₀ I₀ (OtherField c.top))
    (hzero : 0 ∉ Set.range cols) (hzero₀ : 0 ∉ Set.range cols₀)
    (grid : J ↪ Fin (n + 1)) (hzgrid : 0 ∉ Set.range grid) (x : J → OtherField c.top)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hx : ∀ j, δ (x j) = 0) :
    let H := residuePhysicalRawMatrix c (n + 1)
    let G := physicalCapGauge H rows cols B hzero
    let G₀ := physicalCapGauge H rows₀ cols₀ B₀ hzero₀
    let P := embeddedNegativeInverse rows cols B
    let P₀ := embeddedNegativeInverse rows₀ cols₀ B₀
    let e : Fin (n + 1) → OtherField c.top := Pi.single 0 1
    let v : Fin (n + 1) → OtherField c.top := fun k => δ (residuePhysicalLetters c k.val)
    H.submatrix rows cols * B = 1 →
    B * H.submatrix rows cols = 1 →
    H.submatrix rows₀ cols₀ * B₀ = 1 →
    B₀ * H.submatrix rows₀ cols₀ = 1 →
    creationColumn P H e = (G₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (OtherField c.top)) *ᵥ
      gridQuotientColumn grid x →
    normalizedInverse G P *ᵥ v = normalizedInverse G₀ P₀ *ᵥ v := by
  intro H G G₀ P P₀ e v hAB hBA hAB₀ hBA₀ hfactor
  have h := native_grid_vector_factorization_to_gauge G G₀
    (creationColumn P H e) (creationColumn P₀ H e) grid x hzgrid rfl rfl hfactor
  exact residue_actual_normalized_response_of_fixed_quotient c rows cols B rows₀ cols₀ B₀
    hzero hzero₀ hAB hBA hAB₀ hBA₀ δ (nativeGridQuotientCoeffs grid x)
    (native_grid_quotient_coeff_zero grid x hzgrid)
    (fun k _ => native_grid_quotient_coeff_fixed δ.toLinearMap.toAddMonoidHom
      δ.map_one_eq_zero grid x hx k) h

/-- The relative-grid stencil on the common full child inverse. Two
factorizations through the literal native row-probe gauge produce the
relative unit; no internal cut of the child is assumed. -/
theorem same_child_stencil_from_native_gauge_factors {K I : Type*} [Field K]
    [Fintype I] [DecidableEq I]
    {d p lo driver cut : ℕ}
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (rows cols : I ↪ Fin (d + 1)) (B : Matrix I I K)
    (G Gref Gprobe : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ)
    (a b : ℕ → K) (ha : a 0 = 1) (hb : b 0 = 1)
    (hag : NativeGridSupported p a) (hbg : NativeGridSupported p b)
    (hG : G = Gprobe * toeplitzGaugeUnit (d + 1) ha)
    (hR : Gref = Gprobe * toeplitzGaugeUnit (d + 1) hb)
    (hAB : H.submatrix rows cols * B = 1)
    (Qprobe : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (v : Fin (d + 1) → K)
    (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver) (hlo' : lo ≤ cut)
    (hleft : HasPhysicalInverseCut Qprobe lo) (hright : HasPhysicalInverseCut Qprobe cut)
    (hv : ∀ j, j.val < driver → v j = 0) :
    let P := embeddedNegativeInverse rows cols (H.submatrix rows cols)⁻¹
    let Qref := normalizedInverse Gref P
    (∀ i : Fin (d + 1), i.val < cut → (Qref *ᵥ v) i = (Qprobe *ᵥ v) i) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Qref *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i =
        (Qprobe *ᵥ (ordinaryStrideShift K (d + 1) q *ᵥ v)) i) →
    ∀ i : Fin (d + 1), i.val < cut →
      (normalizedInverse G (embeddedNegativeInverse rows cols B) *ᵥ v) i = (Qprobe *ᵥ v) i := by
  intro P Qref hbase hshift
  have hB : (H.submatrix rows cols)⁻¹ = B := Matrix.inv_eq_right_inv hAB
  obtain ⟨u, hu, hug, hrel⟩ := native_relative_toeplitz_unit G Gref Gprobe a b ha hb hag hbg hG hR
  have htt : normalizedInverse G (embeddedNegativeInverse rows cols B) =
      normalizedInverse (toeplitzGaugeUnit (d + 1) hu) Qref := by
    rw [← hB, hrel]
    simp only [P, Qref, normalizedInverse, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [htt]
  exact regular_grid_stencil_of_native_prefix (toeplitzGaugeUnit (d + 1) hu)
    u Qref Qprobe v hwidth hlo hlo' hleft hright rfl hu
    (fun q _ hq => Classical.byContradiction (fun hn => hq (hug q hn))) hv hbase hshift

end SkewRestorationBash
