/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedCalibration

/-!
# The true padded terminal projection in ordinary balanced calibration

`a25mixed:fixed-unit-convolution` recovers the coefficient of the whole coframe product at the
true terminal label. The padded physical whole retains the same proper row and column flags;
its last ambient row and column are zero before normalization. The physical positive-raw
motion and the adjacent cuts are projected in those inclusive coordinates for
`rs:balanced-calibration`. No normalization convention sets the last output row of
the normalized matrix to zero.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (CohField letterOf)

section FixedUnit

/-- The whole physical raw series with the actual `h₀ = 1`, in the original fraction field. -/
noncomputable def wholeFixedUnitRaw : PowerSeries LamK :=
  PowerSeries.mk (fun n : ℕ => iota (hh n))

private theorem whole_fixed_unit_raw_coeff (n : ℕ) :
    PowerSeries.coeff n wholeFixedUnitRaw = iota (hh n) := by
  rw [wholeFixedUnitRaw, PowerSeries.coeff_mk]

private theorem whole_fixed_unit_raw_constant :
    PowerSeries.constantCoeff wholeFixedUnitRaw = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, whole_fixed_unit_raw_coeff,
    Nat.cast_zero, hh_zero, map_one]

private theorem whole_raw_monomial_top (N k : ℕ) (a : LamK) :
    PowerSeries.coeff N (wholeFixedUnitRaw * ((monomial k a : Polynomial LamK) :
      PowerSeries LamK)) =
      a * iota (hh ((N : ℤ) - k)) := by
  rw [PowerSeries.coeff_mul]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single (N - k, k)]
    · simp only [Polynomial.coeff_coe, Polynomial.coeff_monomial_same,
        whole_fixed_unit_raw_coeff]
      rw [Nat.cast_sub hk, mul_comm]
    · intro p hp hne
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hpk : k ≠ p.2 := by
        intro he
        exact hne (Prod.ext (by omega) he.symm)
      rw [Polynomial.coeff_coe, Polynomial.coeff_monomial_of_ne a (Ne.symm hpk), mul_zero]
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · have hneg : (N : ℤ) - k < 0 := by omega
    rw [hh_of_neg hneg, map_zero, mul_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hpk : k ≠ p.2 := by omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_monomial_of_ne a (Ne.symm hpk), mul_zero]

/-- Static whole Schur contraction, including the degree of the true top. This reads
both borders and the full proper submatrix; it is not a derivative at `h₀`. -/
theorem profile_fixed_unit_convolution {r N : ℕ} (P : Profile r) (hN : (N : ℤ) = P.xi 0) :
    PowerSeries.coeff N (wholeFixedUnitRaw *
      ((profileForwardCoframe P * profileReflectedCoframe P : Polynomial LamK) :
        PowerSeries LamK)) = profileMonicWhole P := by
  let I := wholeProperRowFlags P
  let C := wholeProperColFlags P
  let A := srcMat I C
  let b := srcB I
  let v := srcW C (N : ℤ)
  let u := srcU I C
  let l := srcV I C (N : ℤ)
  let p : Polynomial LamK := ∑ j, monomial (C j).toNat (u j)
  let q : Polynomial LamK := ∑ i, monomial ((N : ℤ) - I i).toNat (l i)
  have hc (j : Fin r) : 0 ≤ C j := P.zeta_nonneg _
  have hi (i : Fin r) : I i ≤ (N : ℤ) := by
    rw [hN]
    exact (P.xi_strictAnti (Fin.succ_pos i)).le
  have hR : profileForwardCoframe P = 1 - p := by
    simp only [profileForwardCoframe, srcR, p, Polynomial.C_mul_X_pow_eq_monomial, I, C, u]
  have hL : profileReflectedCoframe P = 1 - q := by
    rw [profile_reflected_coframe_eq, ← hN]
    simp only [srcL, q, Polynomial.C_mul_X_pow_eq_monomial, I, C, l]
  have hM : (profileForwardCoframe P * profileReflectedCoframe P) = 1 - p - q + p * q := by
    rw [hR, hL]
    ring
  let f : Polynomial LamK →ₗ[LamK] LamK :=
    { toFun := fun z => PowerSeries.coeff N (wholeFixedUnitRaw * (z : PowerSeries LamK))
      map_add' := fun x y => by
        simp only [Polynomial.coe_add, mul_add, map_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Polynomial.coe_smul, mul_smul_comm, PowerSeries.coeff_smul] }
  have hf (z : Polynomial LamK) : f z =
      PowerSeries.coeff N (wholeFixedUnitRaw * (z : PowerSeries LamK)) := rfl
  have hp : f p = v ⬝ᵥ u := by
    change f (∑ j, monomial (C j).toNat (u j)) = _
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf, whole_raw_monomial_top, Int.toNat_of_nonneg (hc j)]
    exact mul_comm _ _
  have hq : f q = l ⬝ᵥ b := by
    change f (∑ i, monomial ((N : ℤ) - I i).toNat (l i)) = _
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf, whole_raw_monomial_top, Int.toNat_of_nonneg (sub_nonneg.mpr (hi i))]
    have he : (N : ℤ) - ((N : ℤ) - I i) = I i := by ring
    rw [he]
    rfl
  have hpq : f (p * q) = l ⬝ᵥ (A *ᵥ u) := by
    change f ((∑ j, monomial (C j).toNat (u j)) *
      (∑ i, monomial ((N : ℤ) - I i).toNat (l i))) = _
    rw [Finset.sum_mul_sum, dotProduct]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.monomial_mul_monomial, hf, whole_raw_monomial_top, Nat.cast_add,
      Int.toNat_of_nonneg (hc j), Int.toNat_of_nonneg (sub_nonneg.mpr (hi i))]
    have he : (N : ℤ) - (C j + ((N : ℤ) - I i)) = I i - C j := by ring
    rw [he]
    change (u j * l i) * iota (hh (I i - C j)) =
      l i * (iota (hh (I i - C j)) * u j)
    ring
  have hu : A *ᵥ u = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    have hUnit : IsUnit A.det := srcMat_unit _ _ (SkewRibbonPeriod.kappa_ne_zero_profile P)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hUnit, Matrix.one_mulVec]
  have hone : f 1 = iota (hh N) := by
    rw [hf, Polynomial.coe_one, mul_one, whole_fixed_unit_raw_coeff]
  change f (profileForwardCoframe P * profileReflectedCoframe P) = profileMonicWhole P
  rw [hM, map_add, map_sub, map_sub, hone, hp, hq, hpq, hu]
  rw [profileMonicWhole, ← hN]
  change iota (hh N) - (v ⬝ᵥ u) - (l ⬝ᵥ b) + (l ⬝ᵥ b) = iota (hh N) - (v ⬝ᵥ u)
  exact sub_add_cancel _ _

/-- The actual coequal whole products agree through degree `N`, not only below it.
Positive gradients give the lower coefficients; the fixed unit pays the final one. -/
theorem profile_whole_product_inclusive {r s N : ℕ} (F : Profile r) (H : Profile s)
    (hN : 0 < N) (hF : (N : ℤ) = F.xi 0) (hH : (N : ℤ) = H.xi 0)
    (hwhole : F.schur = H.schur) :
    ∀ k ≤ N, (profileForwardCoframe F * profileReflectedCoframe F).coeff k =
      (profileForwardCoframe H * profileReflectedCoframe H).coeff k := by
  let d : ℕ+ := ⟨N, hN⟩
  have hF' : ((d : ℕ) : ℤ) = F.xi 0 := hF
  have hH' : ((d : ℕ) : ℤ) = H.xi 0 := hH
  have hscalar : profileMonicWhole F = profileMonicWhole H := by
    rw [profile_monic_whole_eq_div F d hF', profile_monic_whole_eq_div H d hH', hwhole]
  have hl (k : ℕ) (hk : k < N) :
      PowerSeries.coeff k ((profileForwardCoframe F * profileReflectedCoframe F :
        Polynomial LamK) : PowerSeries LamK) =
      PowerSeries.coeff k ((profileForwardCoframe H * profileReflectedCoframe H :
        Polynomial LamK) : PowerSeries LamK) := by
    simpa only [Polynomial.coeff_coe] using profile_paired_product_coeff_eq F H d hF' hH' hwhole
      (⟨k, hk⟩ : Fin (d : ℕ))
  have hs := balanced_centered_product_inclusive (w := N) wholeFixedUnitRaw
    (profileForwardCoframe F : PowerSeries LamK) (profileReflectedCoframe F : PowerSeries LamK)
    (profileForwardCoframe H : PowerSeries LamK) (profileReflectedCoframe H : PowerSeries LamK)
    whole_fixed_unit_raw_constant (by simpa only [Polynomial.coe_mul] using hl)
    (by rw [← Polynomial.coe_mul, ← Polynomial.coe_mul,
      profile_fixed_unit_convolution F hF, profile_fixed_unit_convolution H hH, hscalar])
  intro k hk
  simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using hs k hk

end FixedUnit

section Padded

variable {n r s : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Idx" => Fin (n + 1)
local notation "Idx₊" => Fin (n + 1 + 1)
local notation "Mat" => Matrix Idx Idx CohField
local notation "Mat₊" => Matrix Idx₊ Idx₊ CohField

private def paddedRows (P : Profile r) (hP : P.xi 0 = Top) : Fin r ↪ Idx₊ :=
  (wholeProperRows P hP).trans Fin.castSuccEmb

private def paddedCols (P : Profile r) (hP : P.xi 0 = Top) : Fin r ↪ Idx₊ :=
  (wholeProperCols P hP).trans Fin.castSuccEmb

private theorem padded_rows_ne_zero (P : Profile r) (hP : P.xi 0 = Top) (i : Fin r) :
    paddedRows P hP i ≠ 0 := by
  intro hi
  apply whole_proper_rows_ne_zero P hP i
  exact Fin.ext (congrArg (fun k : Idx₊ => k.val) hi)

private theorem padded_cols_ne_zero (P : Profile r) (hP : P.xi 0 = Top) (i : Fin r) :
    paddedCols P hP i ≠ 0 := by
  intro hi
  apply whole_proper_cols_ne_zero P hP i
  exact Fin.ext (congrArg (fun k : Idx₊ => k.val) hi)

private theorem padded_raw_restrict (i j : Idx) :
    physicalRawMatrix (n + 1 + 1) i.castSucc j.castSucc = physicalRawMatrix (n + 1) i j := by
  rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
  rfl

private theorem padded_matrix_laws (P : Profile r) (hP : P.xi 0 = Top) :
    let A := (physicalRawMatrix (n + 1 + 1)).submatrix (paddedRows P hP) (paddedCols P hP)
    A * wholeProperInverse P = 1 ∧ wholeProperInverse P * A = 1 := by
  have he : (physicalRawMatrix (n + 1 + 1)).submatrix (paddedRows P hP) (paddedCols P hP) =
      (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hP) (wholeProperCols P hP) := by
    apply Matrix.ext
    intro i j
    exact padded_raw_restrict _ _
  dsimp only
  rw [he]
  exact whole_proper_inverse_laws P hP

/-- The actual whole proper cap on `0, …, n+1` when its top label is `n+1`.
The new seat is retained in the ambient index, not in either flag list. -/
noncomputable def paddedWholeCoframeCap (P : Profile r) (hP : P.xi 0 = Top) :
    PhysicalCoframeCap (n + 1) :=
  physicalCoframeCapOfEmbeddings (paddedRows P hP) (paddedCols P hP) (wholeProperInverse P)
    (fun ⟨i, hi⟩ => padded_rows_ne_zero P hP i hi)
    (fun ⟨i, hi⟩ => padded_cols_ne_zero P hP i hi)
    (padded_matrix_laws P hP).1 (padded_matrix_laws P hP).2

private theorem padded_whole_raw_eq (P : Profile r) (hP : P.xi 0 = Top) :
    (paddedWholeCoframeCap P hP).negativeInverse =
      embeddedNegativeInverse (paddedRows P hP) (paddedCols P hP) (wholeProperInverse P) :=
  (physical_coframe_cap_of_embeddings_preserves (paddedRows P hP) (paddedCols P hP)
    (wholeProperInverse P) (fun ⟨i, hi⟩ => padded_rows_ne_zero P hP i hi)
    (fun ⟨i, hi⟩ => padded_cols_ne_zero P hP i hi)
    (padded_matrix_laws P hP).1 (padded_matrix_laws P hP).2).2.2

private theorem padded_embedded_restrict {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Idx) (cols : J ↪ Idx) (B : Matrix J I CohField) (i j : Idx) :
    embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      i.castSucc j.castSucc = embeddedNegativeInverse rows cols B i j := by
  classical
  change
    (-(((1 : Mat₊).submatrix (cols.trans Fin.castSuccEmb) id).transpose *
      B * (1 : Mat₊).submatrix (rows.trans Fin.castSuccEmb) id)) i.castSucc j.castSucc =
    (-(((1 : Mat).submatrix cols id).transpose * B * (1 : Mat).submatrix rows id)) i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  simp [Matrix.one_apply, Fin.castSucc_inj]

private theorem padded_embedded_no_last {I J : Type*} [Fintype I] [Fintype J]
    (rows : I ↪ Idx) (cols : J ↪ Idx) (B : Matrix J I CohField) :
    (∀ j, embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      (Fin.last (n + 1)) j = 0) ∧
    (∀ i, embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
      i (Fin.last (n + 1)) = 0) := by
  have hrow (i : I) : (rows i).castSucc ≠ Fin.last (n + 1) := by
    intro h
    have hval := congrArg Fin.val h
    have hlt := (rows i).isLt
    change (rows i).val = n + 1 at hval
    omega
  have hcol (j : J) : Fin.last (n + 1) ≠ (cols j).castSucc := by
    intro h
    have hval := congrArg Fin.val h
    have hlt := (cols j).isLt
    change n + 1 = (cols j).val at hval
    omega
  constructor
  · intro j
    change
      (-(((1 : Mat₊).submatrix (cols.trans Fin.castSuccEmb) id).transpose *
        B * (1 : Mat₊).submatrix (rows.trans Fin.castSuccEmb) id)) (Fin.last (n + 1)) j = 0
    simp [Matrix.mul_apply, Matrix.one_apply, hcol]
  · intro i
    change
      (-(((1 : Mat₊).submatrix (cols.trans Fin.castSuccEmb) id).transpose *
        B * (1 : Mat₊).submatrix (rows.trans Fin.castSuccEmb) id)) i (Fin.last (n + 1)) = 0
    simp [Matrix.mul_apply, Matrix.one_apply, hrow]

/-- The raw inverse has both rows and columns zero at the actual padded terminal.
This is stated before any Toeplitz conjugation. -/
theorem padded_whole_true_terminal_padding (P : Profile r) (hP : P.xi 0 = Top) :
    (∀ j, (paddedWholeCoframeCap P hP).negativeInverse (Fin.last (n + 1)) j = 0) ∧
    (∀ i, (paddedWholeCoframeCap P hP).negativeInverse i (Fin.last (n + 1)) = 0) := by
  rw [padded_whole_raw_eq]
  exact padded_embedded_no_last (wholeProperRows P hP) (wholeProperCols P hP) (wholeProperInverse P)

private theorem padded_coefficients_at {m : ℕ} (a : Fin m → CohField) (i : Fin m) :
    columnCoefficients a i.val = a i := dite_eq_left i.isLt

private theorem padded_creation_restrict (P : Profile r) (hP : P.xi 0 = Top) (k : Idx) :
    (paddedWholeCoframeCap P hP).coefficients k.val = wholeCreationCoefficients P hP k.val := by
  let E := embeddedNegativeInverse (paddedRows P hP) (paddedCols P hP) (wholeProperInverse P)
  let B := embeddedNegativeInverse (wholeProperRows P hP) (wholeProperCols P hP)
    (wholeProperInverse P)
  let u : Idx₊ → CohField := Pi.single 0 1
  let v : Idx → CohField := Pi.single 0 1
  have hpad := (padded_embedded_no_last (wholeProperRows P hP) (wholeProperCols P hP)
    (wholeProperInverse P)).2
  have he : u k.castSucc = v k := by
    by_cases h : k = 0
    · subst k; simp [u, v]
    · have h' : k.castSucc ≠ 0 := fun he =>
        h (Fin.ext (congrArg (fun i : Idx₊ => i.val) he))
      simp [u, v, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
  rw [padded_whole_raw_eq]
  change columnCoefficients (creationColumn E (physicalRawMatrix (n + 1 + 1)) u) k.val =
    columnCoefficients (creationColumn B (physicalRawMatrix (n + 1)) v) k.val
  have hread := padded_coefficients_at (creationColumn E (physicalRawMatrix (n + 1 + 1)) u)
    k.castSucc
  change columnCoefficients (creationColumn E (physicalRawMatrix (n + 1 + 1)) u) k.val = _ at hread
  rw [hread]
  change creationColumn E (physicalRawMatrix (n + 1 + 1)) u k.castSucc =
    columnCoefficients (creationColumn B (physicalRawMatrix (n + 1)) v) k.val
  rw [padded_coefficients_at]
  change u k.castSucc + (E *ᵥ (physicalRawMatrix (n + 1 + 1) *ᵥ u)) k.castSucc =
    v k + (B *ᵥ (physicalRawMatrix (n + 1) *ᵥ v)) k
  rw [he]
  congr 1
  rw [show u = Pi.single 0 1 from rfl, show v = Pi.single 0 1 from rfl,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
  rw [Fin.sum_univ_castSucc (fun j : Idx₊ => E k.castSucc j * physicalRawMatrix (n + 1 + 1) j 0)]
  rw [show E k.castSucc (Fin.last (n + 1)) = 0 from hpad _, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show E k.castSucc j.castSucc = B k j from
    padded_embedded_restrict (wholeProperRows P hP) (wholeProperCols P hP)
      (wholeProperInverse P) k j, ← padded_raw_restrict j 0]
  rfl

private theorem padded_creation_at_top (P : Profile r) (hP : P.xi 0 = Top) :
    (paddedWholeCoframeCap P hP).coefficients (n + 1) = 0 := by
  let t := Fin.last (n + 1)
  have hp : ∀ j, (paddedWholeCoframeCap P hP).negativeInverse t j = 0 :=
    (padded_whole_true_terminal_padding P hP).1
  unfold PhysicalCoframeCap.coefficients
  change columnCoefficients _ t.val = _
  rw [padded_coefficients_at]
  have ht : t ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change n + 1 = 0 at he
    omega
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_of_ne ht, Matrix.mulVec, dotProduct,
    hp, zero_mul, Finset.sum_const_zero, add_zero]

private theorem profile_coframe_at_top_zero (P : Profile r) (hP : P.xi 0 = Top) :
    (profileForwardCoframe P).coeff (n + 1) = 0 := by
  have hc (i : Fin r) : (wholeProperColFlags P i).toNat ≠ n + 1 := by
    have h := whole_proper_col_int P hP i
    have hlt := (wholeProperCols P hP i).isLt
    omega
  rw [profileForwardCoframe, srcR, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), Polynomial.finsetSum_coeff]
  suffices (∑ i, (C (srcU (wholeProperRowFlags P) (wholeProperColFlags P) i) *
      X ^ (wholeProperColFlags P i).toNat : Polynomial LamK).coeff (n + 1)) = 0 by
    rw [this, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm (hc i))]

private theorem padded_coframe_coeff (P : Profile r) (hP : P.xi 0 = Top) :
    coframeCoefficients (paddedWholeCoframeCap P hP).gauge =
      fun k : Idx₊ => ((profileForwardCoframe P).map positiveRawEmbedding).coeff k.val := by
  funext k
  have hcoeff : coframeCoefficients (paddedWholeCoframeCap P hP).gauge k =
      (paddedWholeCoframeCap P hP).coefficients k.val := by
    change (Shields.toeplitzLower (paddedWholeCoframeCap P hP).coefficients
      (n + 1 + 1) *ᵥ Pi.single 0 1) k = _
    rw [toeplitz_lower_mulVec_first]
  rw [hcoeff]
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.val_last, padded_creation_at_top P hP, Polynomial.coeff_map,
      profile_coframe_at_top_zero P hP, map_zero]
  | cast k =>
    change (paddedWholeCoframeCap P hP).coefficients k.val = _
    rw [padded_creation_restrict P hP k, whole_creation_coefficients_eq P hP k]
    rfl

/-- The actual original paired whole sum on the true terminal-inclusive space. The
additional product coefficient is supplied by `profile_fixed_unit_convolution`. -/
theorem padded_whole_normalized_pair (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur) :
    (paddedWholeCoframeCap H hH).normalized +
      (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized =
    (paddedWholeCoframeCap F hF).normalized +
      (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized := by
  apply normalized_pair_eq_of_truncated_product
  rw [padded_coframe_coeff, padded_coframe_coeff, padded_coframe_coeff, padded_coframe_coeff]
  funext k
  simp only [truncated_mul_polynomial_coeff]
  have h := profile_whole_product_inclusive F H (Nat.zero_lt_succ n) hF.symm hH.symm
    hwhole k.val (Nat.lt_succ_iff.mp k.isLt)
  simpa only [← Polynomial.map_mul, Polynomial.coeff_map, profileReflectedCoframe] using
    congrArg positiveRawEmbedding h.symm

private theorem padded_whole_normalized_eq (P : Profile r) (hP : P.xi 0 = Top) :
    let Praw := embeddedNegativeInverse (paddedRows P hP) (paddedCols P hP) (wholeProperInverse P)
    let g := creationColumn Praw (physicalRawMatrix (n + 1 + 1)) (Pi.single 0 1)
    (paddedWholeCoframeCap P hP).normalized =
      normalizedInverse
        (toeplitzGaugeUnit (n + 1 + 1) (a := columnCoefficients g)
          (embedded_creation_coefficient_zero (paddedRows P hP) (paddedCols P hP)
            (wholeProperInverse P) (padded_cols_ne_zero P hP))) Praw := by
  let B := paddedWholeCoframeCap P hP
  let E := embeddedNegativeInverse (paddedRows P hP) (paddedCols P hP) (wholeProperInverse P)
  let g := columnCoefficients (creationColumn E (physicalRawMatrix (n + 1 + 1)) (Pi.single 0 1))
  have hp : B.negativeInverse = E := padded_whole_raw_eq P hP
  have hcoeff : B.coefficients = g := by
    unfold PhysicalCoframeCap.coefficients
    rw [hp]
  have hG : B.gauge = toeplitzGaugeUnit (n + 1 + 1) (a := g)
      (embedded_creation_coefficient_zero (paddedRows P hP) (paddedCols P hP)
        (wholeProperInverse P) (padded_cols_ne_zero P hP)) := by
    apply Units.ext
    change Shields.toeplitzLower B.coefficients (n + 1 + 1) = Shields.toeplitzLower g (n + 1 + 1)
    rw [hcoeff]
  dsimp only
  change normalizedInverse B.gauge B.negativeInverse = _
  rw [hG, hp]

/-- The complete positive-raw derivative of the original padded normalized whole. The
genuine last output row is included, as are both own moving-gauge terms. -/
theorem padded_whole_unit_motion (P : Profile r) (hP : P.xi 0 = Top) (u : Idx₊)
    (hu : 0 < u.val) :
    matrixDerivative (rawLetterDerivation u.val) (paddedWholeCoframeCap P hP).normalized =
      ordinaryUnitMotion (paddedWholeCoframeCap P hP).normalized u := by
  rw [padded_whole_normalized_eq P hP]
  exact ordinary_unit_motion_of_embedded_derivative (paddedRows P hP) (paddedCols P hP)
    (wholeProperInverse P) (padded_cols_ne_zero P hP) u hu
    (padded_matrix_laws P hP).1 (padded_matrix_laws P hP).2

/-- The cut of the same original proper flags survives padding and its own physical
normalization. The new coordinate is not interpreted as a flag or a scalar unit. -/
theorem padded_whole_cut (P : Profile r) (hP : P.xi 0 = Top) (L : ℕ)
    (hc : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun j => (wholeProperCols P hP j).val) L) :
    ordinarySeatCut (paddedWholeCoframeCap P hP).normalized L := by
  rw [padded_whole_normalized_eq P hP]
  exact ordinary_normalized_cut_of_square_flags (paddedRows P hP) (paddedCols P hP)
    (wholeProperInverse P) (padded_matrix_laws P hP).2 L hc _
    (embedded_creation_coefficient_zero (paddedRows P hP) (paddedCols P hP)
      (wholeProperInverse P) (padded_cols_ne_zero P hP))

/-- Supplies the exact original whole and derivative inputs of the terminal-inclusive
balanced projection. All four normalized matrices come from the actual unchanged pair. -/
theorem balanced_inclusive_whole_motion_of_profiles (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (u : Idx₊) (hu : 0 < u.val) :
    BalancedInclusiveWholeMotion (rawLetterDerivation u.val) u
      (paddedWholeCoframeCap F hF).normalized
      (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
      (paddedWholeCoframeCap H hH).normalized
      (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized :=
  ⟨padded_whole_normalized_pair F H hF hH hwhole,
    padded_whole_unit_motion F hF u hu,
    padded_whole_unit_motion F.rotate ((profile_rotate_top F).trans hF) u hu,
    padded_whole_unit_motion H hH u hu,
    padded_whole_unit_motion H.rotate ((profile_rotate_top H).trans hH) u hu⟩

/-- The normalized whole retains terminal input zero. The corresponding output row is
not claimed to vanish. -/
theorem padded_whole_normalized_last_input (P : Profile r) (hP : P.xi 0 = Top) :
    ∀ i, (paddedWholeCoframeCap P hP).normalized i (Fin.last (n + 1)) = 0 := by
  let B := paddedWholeCoframeCap P hP
  let t := Fin.last (n + 1)
  let e : Idx₊ → CohField := Pi.single t 1
  have hrawLast : B.negativeInverse *ᵥ e = 0 := by
    rw [Matrix.mulVec_single_one]
    exact funext (padded_whole_true_terminal_padding P hP).2
  have hG : (B.gauge : Mat₊) *ᵥ e = e := by
    rw [Matrix.mulVec_single_one]
    funext i
    change Shields.toeplitzLower B.coefficients (n + 1 + 1) i t = e i
    rw [Shields.toeplitzLower_apply]
    by_cases hi : i = t
    · subst i
      have h0 : B.coefficients 0 = 1 := by
        unfold PhysicalCoframeCap.coefficients
        exact embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse
          B.colEmbedding_ne_zero
      simp [h0, e]
    · have hlt : ¬ t.val ≤ i.val := by
        intro hle
        apply hi
        apply Fin.ext
        have hiN := i.isLt
        change n + 1 ≤ i.val at hle
        change i.val = n + 1
        omega
      simp [hlt, e, Pi.single_eq_of_ne hi]
  have hQ : B.normalized *ᵥ e = 0 := by
    change ((↑B.gauge⁻¹ : Mat₊) * B.negativeInverse * (B.gauge : Mat₊)) *ᵥ e = 0
    rw [← Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec, hrawLast, Matrix.mulVec_zero]
  rw [Matrix.mulVec_single_one] at hQ
  exact congrFun hQ

/-- Three specified square cuts on a directed original proper flag list are exactly
the cut inputs needed to project one physical adjacent edge. -/
def PaddedEdgeFlagCuts (P : Profile r) (hP : P.xi 0 = Top) (a b ell : ℕ) : Prop :=
  let cut (L : ℕ) := HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
    (fun i => (wholeProperCols P hP i).val) L
  cut a ∧ cut b ∧ cut ell

/-- The two original padded whole derivatives have the exact paired adjacent restriction;
the target may be the terminal cap ending at the true padded seat. The only projection
inputs are the three actual square cuts on each original proper flag list. -/
theorem padded_balanced_adjacent_of_original {a ell d : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (u : Idx₊) (hu : 0 < u.val) (q : ℕ) (hraw : u.val = ell + q)
    (ha : a + d ≤ n + 1 + 1) (hb : a + ell + d ≤ n + 1 + 1)
    (cF : PaddedEdgeFlagCuts F hF a (a + ell + d) ell)
    (cFr : PaddedEdgeFlagCuts F.rotate ((profile_rotate_top F).trans hF) a (a + ell + d) ell)
    (cH : PaddedEdgeFlagCuts H hH a (a + ell + d) ell)
    (cHr : PaddedEdgeFlagCuts H.rotate ((profile_rotate_top H).trans hH) a (a + ell + d) ell) :
    let edge (Q : Mat₊) :=
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun j => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + j)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    edge (paddedWholeCoframeCap H hH).normalized +
      edge (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized =
    edge (paddedWholeCoframeCap F hF).normalized +
      edge (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized := by
  have cuts {k : ℕ} (P : Profile k) (hP : P.xi 0 = Top)
      (h : PaddedEdgeFlagCuts P hP a (a + ell + d) ell) :
      ordinarySeatCut (paddedWholeCoframeCap P hP).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap P hP).normalized (a + ell + d) ∧
      ordinarySeatCut (paddedWholeCoframeCap P hP).normalized ell :=
    ⟨padded_whole_cut P hP _ h.1, padded_whole_cut P hP _ h.2.1, padded_whole_cut P hP _ h.2.2⟩
  exact balanced_inclusive_projected_edge u q hraw ha hb _ _ _ _
    (balanced_inclusive_whole_motion_of_profiles F H hF hH hwhole u hu)
    (cuts F hF cF) (cuts F.rotate ((profile_rotate_top F).trans hF) cFr)
    (cuts H hH cH) (cuts H.rotate ((profile_rotate_top H).trans hH) cHr)

/-- The original inclusive same-index comparison restricted to one true marked band.
In particular the paired endpoint matrices compare even at their last physical column. -/
theorem padded_balanced_same_index {a d : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (ha : a + d ≤ n + 1 + 1) :
    let read (Q : Mat₊) := Q.submatrix (strideWindow ha) (strideWindow ha)
    read (paddedWholeCoframeCap H hH).normalized +
      read (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized =
    read (paddedWholeCoframeCap F hF).normalized +
      read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized := by
  intro read
  apply Matrix.ext
  intro i j
  exact congrArg (fun Q : Mat₊ => Q (strideWindow ha i) (strideWindow ha j))
    (padded_whole_normalized_pair F H hF hH hwhole)

/-- At a balanced pair of original marked windows, the two-live case has zero defects
and the two-zero case has opposite defects with zero extreme corners. It uses the
complete inclusive same-index projection, not an assumed local paired sum. The
only head-specific receipts here are the real live-pole allocation and the individual
zero corners, not a return of either actual zero board. -/
theorem padded_balanced_head_defects_of_original {a w : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (ha : a + (w + 1) ≤ n + 1 + 1) (live : Bool)
    (V W Z Q ZF QF : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hRef : Z + Q = ZF + QF)
    (hZ : Z 0 (Fin.last w) = 0) (hQ : Q 0 (Fin.last w) = 0) :
    let read (Q : Mat₊) := Q.submatrix (strideWindow ha) (strideWindow ha)
    let Am := read (paddedWholeCoframeCap H hH).normalized
    let Ap := read (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized
    let Sm := read (paddedWholeCoframeCap F hF).normalized
    let Sp := read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    (live = true → Am = V ∧ Ap = W) →
    (live = false → Sm = ZF ∧ Sp = QF) →
    (live = false → Am 0 (Fin.last w) = 0 ∧ Ap 0 (Fin.last w) = 0) →
    let Xm := Am - (if live then V else Z)
    let Xp := Ap - (if live then W else Q)
    Xm + Xp = 0 ∧ Xm 0 (Fin.last w) = 0 ∧ Xp 0 (Fin.last w) = 0 := by
  intro read Am Ap Sm Sp hLive hSource hCorner
  have hp : Am + Ap = Sm + Sp := padded_balanced_same_index F H hF hH hwhole ha
  apply ordinary_balanced_head_defects hLive _ hRef hZ hQ
  intro hz
  obtain ⟨hm, hpos⟩ := hSource hz
  exact ⟨by rw [hp, hm, hpos], (hCorner hz).1, (hCorner hz).2⟩

private theorem padded_profile_cut_from_diagram {D : Diagram} (L : ℕ)
    (hD : (cellProfile D).2.xi 0 = Top) (h : HasPhysicalSquareCutBefore D L) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun j => (wholeProperCols (cellProfile D).2 hD j).val) L := by
  let S := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram S
  have hc : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
      (SkewCoframeRigidity.Coframe.colPos B) L := h
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  have hk := SkewCoframeRigidity.Coframe.colPos_cast B i
  change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
    wholeProperRowFlags S i - S.zeta (Fin.last _) at hr
  change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
    wholeProperColFlags S i - S.zeta (Fin.last _) at hk
  rw [S.zeta_last, sub_zero] at hr hk
  have hri : (wholeProperRows S hD i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
    exact_mod_cast (whole_proper_row_int S hD i).trans hr.symm
  have hci : (wholeProperCols S hD i).val = SkewCoframeRigidity.Coframe.colPos B i := by
    exact_mod_cast (whole_proper_col_int S hD i).trans hk.symm
  change (wholeProperRows S hD i).val < L ↔ (wholeProperCols S hD i).val < L
  rw [hri, hci]
  exact hc i

private theorem padded_actual_grid_edge_cuts {D : Diagram} (hD : IsConnectedSkew D)
    {M p w j : ℕ} (hSpan : n + 1 = M * p + w) (hj : j < M)
    (q : (cellProfile D).2.xi 0 = Top)
    (g : OrdinaryRibbonGridCuts D M p w) (g' : OrdinaryRibbonGridCuts (rotate D) M p w) :
    PaddedEdgeFlagCuts (cellProfile D).2 q (j * p) (j * p + p + (w + 1)) p ∧
    PaddedEdgeFlagCuts (cellProfile D).2.rotate ((profile_rotate_top (cellProfile D).2).trans q)
      (j * p) (j * p + p + (w + 1)) p := by
  let A := (cellProfile D).2
  let q' := (profile_rotate_top A).trans q
  have hcut {k : ℕ} (S : Profile k) (hS : S.xi 0 = Top) :
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) 0 ∧
      HasSquareCutBefore (fun i => (wholeProperRows S hS i).val)
        (fun i => (wholeProperCols S hS i).val) (n + 1 + 1) := by
    constructor
    · intro i
      simp
    · intro i
      exact iff_of_true ((wholeProperRows S hS i).isLt.trans (Nat.lt_succ_self _))
        ((wholeProperCols S hS i).isLt.trans (Nat.lt_succ_self _))
  have hforward (L : ℕ) (h : HasPhysicalSquareCutBefore D L) :=
    padded_profile_cut_from_diagram L q h
  have hback (L : ℕ) (h : HasPhysicalSquareCutBefore (rotate D) L) :
      HasSquareCutBefore (fun i => (wholeProperRows A.rotate q' i).val)
        (fun i => (wholeProperCols A.rotate q' i).val) L := by
    have e := cellProfile_rotate hD
    let B := SkewAreaInduction.profileBetaDiagram A.rotate
    have hB : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
        (SkewCoframeRigidity.Coframe.colPos B) L := by
      let cut (P : Σ k, Profile k) :=
        HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos
          (SkewAreaInduction.profileBetaDiagram P.2))
          (SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram P.2)) L
      change cut (cellProfile (rotate D)) at h
      rw [e] at h
      exact h
    have hr (i : Fin (cellProfile D).1) :
        (wholeProperRows A.rotate q' i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
      have h := SkewCoframeRigidity.Coframe.rowPos_cast B i
      change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
        wholeProperRowFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_row_int A.rotate q' i).trans h.symm
    have hc (i : Fin (cellProfile D).1) :
        (wholeProperCols A.rotate q' i).val = SkewCoframeRigidity.Coframe.colPos B i := by
      have h := SkewCoframeRigidity.Coframe.colPos_cast B i
      change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
        wholeProperColFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
      rw [A.rotate.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_col_int A.rotate q' i).trans h.symm
    intro i
    change (wholeProperRows A.rotate q' i).val < L ↔ (wholeProperCols A.rotate q' i).val < L
    rw [hr, hc]
    exact hB i
  have hM : 1 ≤ M := by omega
  have hp0 : HasPhysicalSquareCutBefore D p := by simpa only [one_mul] using g.1 1 (by decide) hM
  have hp1 : HasPhysicalSquareCutBefore (rotate D) p := by
    simpa only [one_mul] using g'.1 1 (by decide) hM
  refine ⟨⟨?_, ?_, hforward p hp0⟩, ⟨?_, ?_, hback p hp1⟩⟩
  · by_cases h : j = 0
    · simpa [h] using (hcut A q).1
    · exact hforward _ (g.1 j (Nat.pos_of_ne_zero h) hj.le)
  · by_cases h : j + 1 = M
    · have he : j * p + p + (w + 1) = n + 1 + 1 := by
        have hmul : j * p + p = M * p := by
          simpa only [Nat.add_mul, one_mul] using congrArg (· * p) h
        rw [hmul, hSpan]
        omega
      rw [he]
      exact (hcut A q).2
    · have hnext := hforward _ (g.2 (j + 1) (by omega))
      simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hnext
  · by_cases h : j = 0
    · simpa [h] using (hcut A.rotate q').1
    · exact hback _ (g'.1 j (Nat.pos_of_ne_zero h) hj.le)
  · by_cases h : j + 1 = M
    · have he : j * p + p + (w + 1) = n + 1 + 1 := by
        have hmul : j * p + p = M * p := by
          simpa only [Nat.add_mul, one_mul] using congrArg (· * p) h
        rw [hmul, hSpan]
        omega
      rw [he]
      exact (hcut A.rotate q').2
    · have hnext := hback _ (g'.2 (j + 1) (by omega))
      simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hnext

/-- The adjacent edge of the original legal ordinary compiler and its actual connected
mate. The square cuts on both directed whole pairs are obtained from the original
private pins and transported across the whole equality. -/
theorem padded_balanced_adjacent_of_ordinary_chart {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = Top)
    (hHTop : (cellProfile H).2.xi 0 = Top)
    (j : ℕ) (hj : j < span D) (u : Idx₊) (q : ℕ)
    (hraw : u.val = ω.period.toNat + q)
    (ha : j * ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1)
    (hb : j * ω.period.toNat + ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let edge (Q : Mat₊) :=
      pathEdge (ordinaryStrideShift CohField (ω.width + 1) q)
        (Shields.toeplitzLower
          (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (ω.period.toNat + k)) (ω.width + 1))
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    edge (paddedWholeCoframeCap G hHTop).normalized +
      edge (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized =
    edge (paddedWholeCoframeCap F hFTop).normalized +
      edge (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized := by
  let p := ω.period.toNat
  let w := ω.width
  have hFc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  obtain ⟨hSpan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω hp hD hI
  have hpZ : (p : ℤ) = ω.period := hω.period_toNat_cast
  have hw : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hFc hH hWhole hSpan hw cF cFr
  have htop : n + 1 = span D * p + w := by
    have h := (SkewRibbonPeriod.span_eq_xi_zero hFc).trans hFTop
    have h' : span (ω.compose D) = n + 1 := by exact_mod_cast h
    exact h'.symm.trans hSpan
  have hSchur : (cellProfile (ω.compose D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hFc).symm.trans (hWhole.trans (cellSchur_of_isConnectedSkew hH))
  have hu : 0 < u.val := by
    change u.val = p + q at hraw
    omega
  obtain ⟨f, fr⟩ := padded_actual_grid_edge_cuts hFc htop hj hFTop cF cFr
  obtain ⟨h, hr⟩ := padded_actual_grid_edge_cuts hH htop hj hHTop cH cHr
  exact padded_balanced_adjacent_of_original _ _ hFTop hHTop hSchur u hu q hraw ha hb f fr h hr

end Padded

end SkewRestorationBash
