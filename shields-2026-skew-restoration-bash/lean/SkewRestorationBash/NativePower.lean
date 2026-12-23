/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import SkewRestorationBash.CoframeCentering
import SkewRestorationBash.CoframeProductGradient
import SkewRestorationBash.PositiveShift
import SkewRestorationBash.UpperRecognition

/-!
# Native power rigidity for complete weak caps

The original product at retained precision determines the weighted normalized
inverse. The physical differential identities give the centered shifted
defects in `a24cap:positive-shift-defects`; the raw contraction recovers the
zero shift without differentiating the constant letter. The weighted
Rota–Baxter obstruction gives the upper entries needed for literal flag
recognition in `a24cap:native-power`.
-/

namespace SkewRestorationBash

open scoped BigOperators Matrix
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

variable {n : ℕ} {ι : Type*}
local notation "Idx" => Fin (n + 1)
local notation "Vec" => Idx → CohField
local notation "Mat" => Matrix Idx Idx CohField
local notation "H" => physicalRawMatrix (n + 1)

/-- The actual raw column is formed with constant term one. -/
abbrev physicalRawColumn (n : ℕ) : Fin (n + 1) → CohField :=
  fun t => physicalLetters t.val

private theorem physical_raw_mulVec_first : H *ᵥ Pi.single 0 1 = physicalRawColumn n :=
  toeplitz_lower_mulVec_first physicalLetters n

/-- Truncated lower Toeplitz multiplication as a linear function of its column coordinates. -/
def columnMultiplier : Vec →ₗ[CohField] Mat where
  toFun v := Shields.toeplitzLower (columnCoefficients v) (n + 1)
  map_add' x y := by
    ext i j
    by_cases h : j.val ≤ i.val
    · have hd := lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt
      simp only [Shields.toeplitzLower_apply, ite_eq_left h, columnCoefficients, dite_eq_left hd,
        Pi.add_apply, Matrix.add_apply]
    · simp only [Shields.toeplitzLower_apply, ite_eq_right h, Matrix.add_apply, add_zero]
  map_smul' c x := by
    ext i j
    by_cases h : j.val ≤ i.val
    · have hd := lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt
      simp only [Shields.toeplitzLower_apply, ite_eq_left h, columnCoefficients, dite_eq_left hd,
        Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    · simp only [Shields.toeplitzLower_apply, ite_eq_right h, Matrix.smul_apply, smul_zero]

/-- The coordinate multiplier uses the actual zero-extended first column. -/
theorem column_multiplier_apply (v : Vec) :
    columnMultiplier v = Shields.toeplitzLower (columnCoefficients v) (n + 1) := rfl

private theorem column_multiplier_from_sequence (a : ℕ → CohField) :
    columnMultiplier (fun t : Idx => a t.val) = Shields.toeplitzLower a (n + 1) := by
  ext i j
  by_cases h : j.val ≤ i.val
  · have hd := lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt
    simp only [column_multiplier_apply, Shields.toeplitzLower_apply, ite_eq_left h,
      columnCoefficients, dite_eq_left hd]
  · simp only [column_multiplier_apply, Shields.toeplitzLower_apply, ite_eq_right h]

/-- The multiplier by a retained monomial is its physical truncated shift. -/
theorem column_multiplier_monomial (t : Idx) :
    columnMultiplier (truncatedMonomial t) = physicalShift (n + 1) t.val := by
  have he : (fun j : Idx => if j.val = t.val then (1 : CohField) else 0) = truncatedMonomial t := by
    funext j
    simpa only [truncated_coefficient_fin] using
      (truncated_coefficient_monomial (K := CohField) t j.val).symm
  rw [physicalShift, ← column_multiplier_from_sequence, he]

/-- The multiplier acts by the native truncated coefficient product. -/
theorem column_multiplier_mulVec (x y : Vec) :
    columnMultiplier x *ᵥ y = truncatedMul x y := by
  rw [column_multiplier_apply, toeplitz_lower_mulVec_eq_truncated_mul]
  congr 1
  funext j
  simp only [columnCoefficients, dite_eq_left j.isLt]

private theorem sum_raw_monomials :
    (∑ t : Idx, physicalRawColumn n t • truncatedMonomial t) = physicalRawColumn n := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [truncatedMonomial, Pi.single_eq_same, mul_one]
  · intro t _ ht
    rw [truncatedMonomial, Pi.single_eq_of_ne (Ne.symm ht), mul_zero]

/-- The physical matrix is the raw-letter combination of the retained shifts;
the shift at zero carries the fixed unit coefficient. -/
theorem physical_raw_sum_shifts (n : ℕ) :
    (∑ t : Fin (n + 1), physicalRawColumn n t • physicalShift (n + 1) t.val) =
      physicalRawMatrix (n + 1) := by
  have h := congrArg (fun v => (columnMultiplier (n := n)) v) (sum_raw_monomials (n := n))
  change columnMultiplier (∑ t : Fin (n + 1), physicalRawColumn n t • truncatedMonomial t) =
    columnMultiplier (physicalRawColumn n) at h
  simpa only [map_sum, map_smul, column_multiplier_monomial, physicalRawColumn,
    column_multiplier_from_sequence, physicalRawMatrix] using h

private def contractBilin (T : Mat) : Mat →ₗ[CohField] Mat →ₗ[CohField] Mat :=
  (mulLinearMap CohField).compl₁₂ (mulRightLinearMap Idx CohField T) LinearMap.id

private theorem contract_bilin_apply (T A B : Mat) : contractBilin T A B = A * T * B := rfl

private def commutatorBilin : Mat →ₗ[CohField] Mat →ₗ[CohField] Mat :=
  mulLinearMap CohField - (mulLinearMap CohField).flip

/-- Polarize the shifted contraction and the moving connection in their two operator inputs. -/
def shiftDefectBilin (t : Idx) : Mat →ₗ[CohField] Mat →ₗ[CohField] Mat :=
  contractBilin (physicalShift (n + 1) t.val) + commutatorBilin.compl₂
    (columnMultiplier.comp ((Matrix.mulVecBilin CohField CohField).flip (truncatedMonomial t)))

/-- The shifted contraction plus the moving multiplier commutator, as in
`a24cap:positive-shift-defects`. This expression also makes sense at zero. -/
def physicalShiftDefect (t : Idx) (A : Mat) : Mat := shiftDefectBilin t A A

/-- The diagonal is the physical shift term plus the own moving commutator. -/
theorem shift_defect_eq (t : Idx) (A : Mat) :
    physicalShiftDefect t A = A * physicalShift (n + 1) t.val * A +
      (A * columnMultiplier (A *ᵥ truncatedMonomial t) -
        columnMultiplier (A *ᵥ truncatedMonomial t) * A) := rfl

/-- The entrywise derivative at a single tied raw, bundled as an additive map. -/
def matrixDerivativeAdd (t : ℕ) : Mat →+ Mat where
  toFun := matrixDerivative (rawLetterDerivation t)
  map_zero' := by
    ext i j
    simp only [matrixDerivative, Matrix.map_apply, Matrix.zero_apply, map_zero]
  map_add' A B := by
    ext i j
    simp only [matrixDerivative, Matrix.map_apply, Matrix.add_apply, map_add]

/-- The additive-map evaluation is the actual entrywise derivative. -/
theorem matrix_derivative_add_apply (t : ℕ) (A : Mat) :
    matrixDerivativeAdd t A = matrixDerivative (rawLetterDerivation t) A := rfl

section Weighted

variable [Fintype ι]

private theorem center_diagonal (B : Mat →ₗ[CohField] Mat →ₗ[CohField] Mat)
    (w : ι → CohField) (base : Mat) (Q : ι → Mat)
    (hQ : ∑ i, w i • Q i = (∑ i, w i) • base)
    (hB : ∑ i, w i • B (Q i) (Q i) = (∑ i, w i) • B base base) :
    ∑ i, w i • B (Q i - base) (Q i - base) = 0 := by
  have hc : ∑ i, w i • (Q i - base) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hQ, sub_self]
  have ha (i : ι) : base + (Q i - base) = Q i := by abel
  have h := sum_bilinear_diagonal_of_centered B Finset.univ w base (fun i => Q i - base) hc
  simp only [ha, hB] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem weighted_derivative (weight : ι → ℕ) (base : Mat) (Q : ι → Mat)
    (hQ : ∑ i, (weight i : CohField) • Q i = (∑ i, (weight i : CohField)) • base)
    (t : ℕ) :
    ∑ i, (weight i : CohField) • matrixDerivative (rawLetterDerivation t) (Q i) =
      (∑ i, (weight i : CohField)) • matrixDerivative (rawLetterDerivation t) base := by
  have hsmul (k : ℕ) (A : Mat) :
      matrixDerivativeAdd t ((k : CohField) • A) =
        (k : CohField) • matrixDerivativeAdd t A := by
    simp only [Nat.cast_smul_eq_nsmul CohField, map_nsmul]
  rw [Finset.sum_smul] at hQ ⊢
  have h := congrArg (matrixDerivativeAdd (n := n) t) hQ
  simp only [map_sum, hsmul] at h
  simpa only [matrix_derivative_add_apply] using h

/-- The weighted shift sum becomes the full raw contraction on the annihilated raw column. -/
theorem sum_raw_shift_defect (R : Mat) (hR : R *ᵥ physicalRawColumn n = 0) :
    (∑ t : Idx, physicalRawColumn n t • physicalShiftDefect t R) = R * H * R := by
  let L : Vec →ₗ[CohField] Mat := columnMultiplier.comp (Matrix.mulVecLin R)
  have hL (v : Vec) : L v = columnMultiplier (R *ᵥ v) := rfl
  have hz' :
      ∑ t : Idx, physicalRawColumn n t • columnMultiplier (R *ᵥ truncatedMonomial t) = 0 := by
    calc
      _ = ∑ t : Idx, L (physicalRawColumn n t • truncatedMonomial t) := by
        exact Finset.sum_congr rfl fun t _ => by rw [map_smul, hL]
      _ = 0 := by rw [← map_sum, sum_raw_monomials, hL, hR, map_zero]
  have hcontract : (∑ t : Idx, physicalRawColumn n t • (R * physicalShift (n + 1) t.val * R)) =
      R * H * R := by
    rw [← physical_raw_sum_shifts n, Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hLeft : (∑ t : Idx, physicalRawColumn n t •
      (R * columnMultiplier (R *ᵥ truncatedMonomial t))) =
      R * (∑ t : Idx, physicalRawColumn n t • columnMultiplier (R *ᵥ truncatedMonomial t)) := by
    simp only [Finset.mul_sum, Matrix.mul_smul]
  have hRight : (∑ t : Idx, physicalRawColumn n t •
      (columnMultiplier (R *ᵥ truncatedMonomial t) * R)) =
      (∑ t : Idx, physicalRawColumn n t • columnMultiplier (R *ᵥ truncatedMonomial t)) * R := by
    simp only [Finset.sum_mul, Matrix.smul_mul]
  simp only [shift_defect_eq, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcontract, hLeft, hRight, hz', Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]

private theorem shift_defect_mulVec (t : Idx) (A : Mat) (y : Vec) :
    physicalShiftDefect t A *ᵥ y =
      -truncatedRBDefect (Matrix.mulVecLin A) (truncatedMonomial t) y := by
  rw [shift_defect_eq, ← column_multiplier_monomial]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    column_multiplier_mulVec, truncatedRBDefect, Matrix.mulVecLin_apply, Matrix.mulVec_add]
  abel

/-- The positive-column equality leads to an actual weighted truncated defect,
including the zero shift from the raw contraction, and therefore to equality of
the upper entries of every physical normalized inverse (`a24cap:native-power`). -/
theorem physical_Q_upper_of_weighted_columns
    (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i) (base : Mat) (Q : ι → Mat)
    (hcols : ∀ t : Idx, t ≠ 0 →
      (∑ i, (weight i : CohField) • Q i) *ᵥ truncatedMonomial t =
        ((∑ i, (weight i : CohField)) • base) *ᵥ truncatedMonomial t)
    (ha₀ : base *ᵥ physicalRawColumn n = 0) (ha : ∀ i, Q i *ᵥ physicalRawColumn n = 0)
    (hc₀ : base * H * base = -base) (hc : ∀ i, Q i * H * Q i = -Q i)
    (hd₀ : ∀ t : Idx, t ≠ 0 →
      matrixDerivative (rawLetterDerivation t.val) base = physicalShiftDefect t base)
    (hd : ∀ (i : ι) (t : Idx), t ≠ 0 →
      matrixDerivative (rawLetterDerivation t.val) (Q i) = physicalShiftDefect t (Q i)) :
    ∀ (i : ι) (p q : Idx), p ≤ q → Q i p q = base p q := by
  let w (i : ι) : CohField := weight i
  let U : Mat := (∑ i, w i • Q i) - (∑ i, w i) • base
  have hU : U = 0 := by
    apply matrix_eq_zero_of_mulVec_and_basis_columns U (physicalRawColumn n) 0
    · simp [physicalRawColumn, physicalLetters]
    · simp only [U, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, ha₀, ha,
        smul_zero, Finset.sum_const_zero, sub_zero]
    · intro t ht
      change U *ᵥ truncatedMonomial t = 0
      simp only [U, w, Matrix.sub_mulVec, hcols t ht, sub_self]
  have hQ : ∑ i, w i • Q i = (∑ i, w i) • base := sub_eq_zero.mp hU
  let R (i : ι) := Q i - base
  have hAnn (i : ι) : R i *ᵥ physicalRawColumn n = 0 := by
    simp only [R, Matrix.sub_mulVec, ha, ha₀, sub_self]
  have hContract : ∑ i, w i • (R i * H * R i) = 0 := by
    have hB : ∑ i, w i • contractBilin H (Q i) (Q i) =
        (∑ i, w i) • contractBilin H base base := by
      simp only [contract_bilin_apply, hc, hc₀]
      simpa only [smul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg hQ
    simpa only [contract_bilin_apply] using center_diagonal (contractBilin H) w base Q hQ hB
  have hShift (t : Idx) (ht : t ≠ 0) : ∑ i, w i • physicalShiftDefect t (R i) = 0 := by
    have hB : ∑ i, w i • shiftDefectBilin t (Q i) (Q i) =
        (∑ i, w i) • shiftDefectBilin t base base := by
      change (∑ i, w i • physicalShiftDefect t (Q i)) =
        (∑ i, w i) • physicalShiftDefect t base
      have hdt (i : ι) := hd i t ht
      simpa only [w, hd₀ t ht, hdt] using weighted_derivative weight base Q hQ t.val
    exact center_diagonal (shiftDefectBilin t) w base Q hQ hB
  have hAll : ∀ t : Idx, ∑ i, w i • physicalShiftDefect t (R i) = 0 := by
    intro t
    by_cases ht : t = 0
    · subst t
      have hRaw :
          ∑ s : Idx, physicalRawColumn n s • (∑ i, w i • physicalShiftDefect s (R i)) = 0 := by
        calc
          _ = ∑ s : Idx, ∑ i, physicalRawColumn n s • (w i • physicalShiftDefect s (R i)) := by
            simp only [Finset.smul_sum]
          _ = ∑ i, ∑ s : Idx, physicalRawColumn n s • (w i • physicalShiftDefect s (R i)) :=
            Finset.sum_comm
          _ = ∑ i, w i • (∑ s : Idx, physicalRawColumn n s • physicalShiftDefect s (R i)) := by
            simp only [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
            rw [smul_smul, smul_smul, mul_comm (physicalRawColumn n s) (w i)]
          _ = 0 := by
            have hR (i : ι) := sum_raw_shift_defect (R i) (hAnn i)
            simpa only [hR] using hContract
      rw [Finset.sum_eq_single_of_mem (0 : Idx) (Finset.mem_univ _)] at hRaw
      · simpa [physicalRawColumn, physicalLetters] using hRaw
      · intro s _ hs
        rw [hShift s hs, smul_zero]
    · exact hShift t ht
  have hRB (t k : Idx) : weightedTruncatedRB (fun i => Matrix.mulVecLin (R i)) weight
      (truncatedMonomial t) (truncatedMonomial k) = 0 := by
    have h := congrArg (fun A : Mat => A *ᵥ truncatedMonomial k) (hAll t)
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
      shift_defect_mulVec, smul_neg, Finset.sum_neg_distrib, neg_eq_zero, w, weightedTruncatedRB]
      using h
  intro i p q hpq
  have hu := coh_positive_rb_strictly_raises_of_monomials
    (fun i => Matrix.mulVecLin (R i)) weight hpos hRB i p q (show p.val ≤ q.val from hpq)
  exact sub_eq_zero.mp (by simpa only [Matrix.mulVecLin_apply, truncatedMonomial,
    Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, R, Matrix.sub_apply] using hu)

end Weighted

/-- The physical differentiation and two static identities in the actual cap gauge. -/
theorem physical_cap_identities (B : PhysicalCoframeCap n) (t : Idx) (ht : t ≠ 0) :
    matrixDerivative (rawLetterDerivation t.val) B.normalized = physicalShiftDefect t B.normalized ∧
      B.normalized * H * B.normalized = -B.normalized ∧
      B.normalized *ᵥ physicalRawColumn n = 0 := by
  have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
  have h := physical_embedded_inverse_identities B.rowEmbedding B.colEmbedding B.inverse
    B.colEmbedding_ne_zero t hpos B.raw_mul_inverse B.inverse_mul_raw
  refine ⟨?_, h.2.2.2.1, ?_⟩
  · rw [shift_defect_eq, column_multiplier_apply]
    exact h.2.2.1
  · rw [← physical_raw_mulVec_first]
    exact h.2.2.2.2

/-- The native-power conclusion for actual caps, starting from the positive
weighted log-gradient columns of `a24cap:native-power-observation`. All
remaining differential and static identities are supplied by the actual caps. -/
theorem native_power_flags_of_weighted_columns [Fintype ι]
    (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i) (base : PhysicalCoframeCap n)
    (caps : ι → PhysicalCoframeCap n)
    (hcols : ∀ t : Idx, t ≠ 0 →
      (∑ i, (weight i : CohField) • (caps i).normalized) *ᵥ truncatedMonomial t =
        ((∑ i, (weight i : CohField)) • base.normalized) *ᵥ truncatedMonomial t) :
    ∀ i, (caps i).rows = base.rows ∧ (caps i).cols = base.cols := by
  cases n with
  | zero =>
    intro i
    have hempty (s : Finset (Fin 1)) (hs : 0 ∉ s) : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he : j = 0 := Subsingleton.elim _ _
      exact hs (he ▸ hj)
    rw [hempty (caps i).rows (caps i).row_zero_absent, hempty base.rows base.row_zero_absent,
      hempty (caps i).cols (caps i).column_zero_absent, hempty base.cols base.column_zero_absent]
    exact ⟨rfl, rfl⟩
  | succ n =>
    let t : Fin (n + 2) := ⟨1, by omega⟩
    have ht : t ≠ 0 := fun h => by have he := congrArg Fin.val h; simp [t] at he
    have hb := physical_cap_identities base t ht
    have hs (i : ι) := physical_cap_identities (caps i) t ht
    have hup := physical_Q_upper_of_weighted_columns weight hpos base.normalized
      (fun i => (caps i).normalized) hcols hb.2.2 (fun i => (hs i).2.2) hb.2.1
      (fun i => (hs i).2.1) (fun s hs => (physical_cap_identities base s hs).1)
      (fun i s hs => (physical_cap_identities (caps i) s hs).1)
    have hH : (physicalRawMatrix (n + 2)).IsLowerTriangular := by
      intro p q hpq
      change Shields.toeplitzLower physicalLetters (n + 2) p q = 0
      rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show p.val < q.val from hpq))]
    intro i
    let B := caps i
    obtain ⟨hr, hc, _, _⟩ := physical_upper_recognition _ hH
      B.rowEmbedding B.colEmbedding base.rowEmbedding base.colEmbedding B.inverse base.inverse
      B.raw_mul_inverse B.inverse_mul_raw base.raw_mul_inverse base.inverse_mul_raw
      B.zero_notMem_range_colEmbedding base.zero_notMem_range_colEmbedding (hup i)
    simp only [PhysicalCoframeCap.range_rowEmbedding] at hr
    simp only [PhysicalCoframeCap.range_colEmbedding] at hc
    exact ⟨Finset.coe_injective hr, Finset.coe_injective hc⟩

/-- The original weighted product modulo the actual native truncation determines
both full sets of flags of every complete weak cap (`a24cap:native-power`). -/
theorem native_power_flags_of_coframe_product [Fintype ι]
    (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i) (base : PhysicalCoframeCap n)
    (caps : ι → PhysicalCoframeCap n)
    (hproduct : coframeCoefficients (weightedCoframeProduct Finset.univ weight caps) =
      coframeCoefficients (base.gauge ^ (∑ i, weight i))) :
    ∀ i, (caps i).rows = base.rows ∧ (caps i).cols = base.cols := by
  have hQ := weighted_normalized_eq_of_coframe_product Finset.univ weight caps base hproduct
  have hQ' : ∑ i, (weight i : CohField) • (caps i).normalized =
      (∑ i, (weight i : CohField)) • base.normalized := by
    simpa only [Finset.sum_smul, Nat.cast_smul_eq_nsmul CohField] using hQ
  exact native_power_flags_of_weighted_columns weight hpos base caps
    (fun t _ => congrArg (fun A : Mat => A *ᵥ truncatedMonomial t) hQ')

private theorem gauge_eq_of_flags (B base : PhysicalCoframeCap n)
    (hr : B.rows = base.rows) (hc : B.cols = base.cols) : B.gauge = base.gauge := by
  have hP : B.negativeInverse = base.negativeInverse :=
    embedded_inverse_eq_of_flag_ranges B.rowEmbedding B.colEmbedding base.rowEmbedding
      base.colEmbedding H B.inverse base.inverse B.inverse_mul_raw base.raw_mul_inverse
      (by simp only [PhysicalCoframeCap.range_rowEmbedding, hr])
      (by simp only [PhysicalCoframeCap.range_colEmbedding, hc])
  apply Units.ext
  change Shields.toeplitzLower B.coefficients (n + 1) =
    Shields.toeplitzLower base.coefficients (n + 1)
  simp only [PhysicalCoframeCap.coefficients, hP]

/-- A square of the retained base coframe has no distinct complete weak-cap
factors, either as coframes or as full flag sets (`a24cap:square`). -/
theorem native_square (U V base : PhysicalCoframeCap n)
    (hproduct : truncatedMul (coframeCoefficients U.gauge) (coframeCoefficients V.gauge) =
      truncatedMul (coframeCoefficients base.gauge) (coframeCoefficients base.gauge)) :
    (coframeCoefficients U.gauge = coframeCoefficients base.gauge ∧
      coframeCoefficients V.gauge = coframeCoefficients base.gauge) ∧
    (U.rows = base.rows ∧ U.cols = base.cols) ∧ (V.rows = base.rows ∧ V.cols = base.cols) := by
  let caps : Bool → PhysicalCoframeCap n := fun b => if b then U else V
  let weight : Bool → ℕ := fun _ => 1
  have huniv : (Finset.univ : Finset Bool) = insert true {false} := Fintype.univ_bool
  have htotal : (∑ b : Bool, weight b) = 2 := by simp [huniv, weight]
  have hsingle : weightedCoframeProduct ({false} : Finset Bool) weight caps = V.gauge := by
    rw [weightedCoframeProduct, Finset.noncommProd_singleton]
    simp [weight, caps]
  have hpair : coframeCoefficients (weightedCoframeProduct Finset.univ weight caps) =
      truncatedMul (coframeCoefficients U.gauge) (coframeCoefficients V.gauge) := by
    rw [huniv, weighted_coframe_coefficients_insert _ _ (by simp), hsingle]
    simp [weight, caps]
  have hsquare : coframeCoefficients (base.gauge ^ 2) =
      truncatedMul (coframeCoefficients base.gauge) (coframeCoefficients base.gauge) := by
    simpa only [pow_one] using coframe_power_coefficients_succ base 1
  have hweighted : coframeCoefficients (weightedCoframeProduct Finset.univ weight caps) =
      coframeCoefficients (base.gauge ^ (∑ b : Bool, weight b)) := by
    rw [hpair, htotal, hsquare]
    exact hproduct
  have hflags := native_power_flags_of_coframe_product weight (fun _ => Nat.one_pos)
    base caps hweighted
  have hU : U.rows = base.rows ∧ U.cols = base.cols := by simpa [caps] using hflags true
  have hV : V.rows = base.rows ∧ V.cols = base.cols := by simpa [caps] using hflags false
  exact ⟨⟨congrArg coframeCoefficients (gauge_eq_of_flags U base hU.1 hU.2),
    congrArg coframeCoefficients (gauge_eq_of_flags V base hV.1 hV.2)⟩, hU, hV⟩

end

end SkewRestorationBash
