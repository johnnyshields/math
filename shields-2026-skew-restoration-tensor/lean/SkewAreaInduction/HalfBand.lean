-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/HalfBand.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/HalfBand.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Coframe.CoequalData
import SkewCoframeRigidity.Stationary.Deriv
import SkewCoframeRigidity.Stationary.UnitCase.Embed
import SkewCoframeRigidity.Unshifted.Components
import SkewCoframeRigidity.Unshifted.Exclusion.Shift
import SkewCoframeRigidity.FixedCap.BoundaryDet
import SkewMarkedFactor.CompositionArea
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.Conormal.ProbeCut
import SkewRibbonPeriod.Aligned.LiftSection.WindowOrientTransfer
import SkewGluing.Decoder.Native
import SkewGluing.Decoder.Ports
import SkewAreaInduction.RootTransport
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Directed coframes on a half-span window

Both directed coframes use the full physical fraction field. Their opposite first coefficients
come from differentiating the common normalized whole, with all occurrences of each raw tied.
The two directed windows see the low and high native flags; the only unseen position is a
possible midpoint, whose flags are fixed by the common native rank.
-/

namespace SkewAreaInduction

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped BigOperators Polynomial

/-- The field of rational functions in all positive complete generators. -/
abbrev PhysicalCoframeField := FractionRing SkewGluing.Lambda

/-- Physical letters, with the actual unit at index zero. -/
noncomputable def physicalCoframeLetters (k : ℕ) : PhysicalCoframeField :=
  algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewGluing.hPos k)

@[simp] theorem physicalCoframeLetters_zero : physicalCoframeLetters 0 = 1 := by
  simp [physicalCoframeLetters]

/-- The complete right coframe in the physical coefficient field. -/
noncomputable def physicalCoframe {r : ℕ} (D : BetaDiagram (r + 1)) :
    Polynomial PhysicalCoframeField := coframeOf physicalCoframeLetters D

private noncomputable def scaleRawField : CohField →+* CohField :=
  IsFractionRing.lift (g := (algebraMap CohRing CohField).comp thetaScale.toRingHom)
    ((IsFractionRing.injective CohRing CohField).comp thetaScale_injective)

private theorem scaleRawField_letter (k : ℕ) :
    scaleRawField (cohLetters k) =
      if k = 0 then cohLetters 0 else cohLetters 0 * cohLetters k := by
  unfold scaleRawField cohLetters
  rw [IsFractionRing.lift_algebraMap]
  by_cases hk : k = 0 <;> simp [thetaScale, hk]

private noncomputable def normInclude : SkewGluing.Lambda →+* CohField :=
  (MvPolynomial.aeval fun k : ℕ+ => SkewCoframeRigidity.UnitCase.normLetters (k : ℕ)).toRingHom

private theorem normInclude_hPos (k : ℕ) :
    normInclude (SkewGluing.hPos k) = SkewCoframeRigidity.UnitCase.normLetters k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [SkewCoframeRigidity.UnitCase.normLetters,
      SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero]
  · let j : ℕ+ := ⟨k, hk⟩
    rw [show SkewGluing.hPos k = MvPolynomial.X j from SkewGluing.hPos_pnat j]
    exact MvPolynomial.aeval_X (fun j : ℕ+ => SkewCoframeRigidity.UnitCase.normLetters j) j

private theorem normInclude_injective : Function.Injective normInclude := by
  have h : scaleRawField.comp normInclude =
      (algebraMap CohRing CohField).comp physInclude.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      exact (eq_ratCast ((scaleRawField.comp normInclude).comp MvPolynomial.C) q).trans
        ((eq_ratCast (((algebraMap CohRing CohField).comp physInclude.toRingHom).comp
          MvPolynomial.C) q).symm)
    · intro k
      have hk : (k : ℕ) ≠ 0 := k.pos.ne'
      have hX : normInclude (MvPolynomial.X k) =
          SkewCoframeRigidity.UnitCase.normLetters (k : ℕ) := by simp [normInclude]
      have hr : physInclude (MvPolynomial.X k) = MvPolynomial.X (k : ℕ) :=
        MvPolynomial.rename_X _ _
      have hθ : scaleRawField (cohLetters 0) = cohLetters 0 := by
        simpa using scaleRawField_letter 0
      have hn : scaleRawField (cohLetters k) = cohLetters 0 * cohLetters k := by
        simpa only [ite_eq_right hk] using scaleRawField_letter (k : ℕ)
      change scaleRawField (normInclude (MvPolynomial.X k)) =
        (algebraMap CohRing CohField) (physInclude (MvPolynomial.X k))
      rw [hX, hr, SkewCoframeRigidity.UnitCase.normLetters, map_div₀, hn, hθ]
      change (cohLetters 0 * cohLetters k) / cohLetters 0 = cohLetters k
      field_simp [SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero]
  intro a b hab
  apply physInclude_injective
  apply IsFractionRing.injective CohRing CohField
  have ha := congrArg (fun f : SkewGluing.Lambda →+* CohField => f a) h
  have hb := congrArg (fun f : SkewGluing.Lambda →+* CohField => f b) h
  exact ha.symm.trans ((congrArg scaleRawField hab).trans hb)

/-- Faithful inclusion of the physical coefficient field into the normalized coherent field. -/
noncomputable def physicalEmbed : PhysicalCoframeField →+* CohField :=
  IsFractionRing.lift (g := normInclude) normInclude_injective

/-- The physical complete letters enter the coherent field with unit normalized to one. -/
theorem physicalEmbed_letter (k : ℕ) :
    physicalEmbed (physicalCoframeLetters k) = SkewCoframeRigidity.UnitCase.normLetters k := by
  unfold physicalEmbed physicalCoframeLetters
  rw [IsFractionRing.lift_algebraMap, normInclude_hPos]

/-- The coherent coframe is the image of the complete physical coframe. -/
theorem physicalCoframe_map {r : ℕ} (D : BetaDiagram (r + 1)) :
    (physicalCoframe D).map physicalEmbed = coframe D := by
  rw [physicalCoframe, ← SkewCoframeRigidity.UnitCase.coframeOf_map]
  rw [show (fun k => physicalEmbed (physicalCoframeLetters k)) =
      SkewCoframeRigidity.UnitCase.normLetters from funext physicalEmbed_letter,
    SkewCoframeRigidity.UnitCase.coframeOf_normLetters]

@[simp] theorem physicalCoframe_coeff_zero {r : ℕ} (D : BetaDiagram (r + 1)) :
    (physicalCoframe D).coeff 0 = 1 :=
  uniPoly_coeff_zero_of_pos _ _ (colPos_pos D)

/-- A one-row board has no proper flags: its entire physical coframe is one. -/
theorem physicalCoframe_of_one_row (D : BetaDiagram 1) : physicalCoframe D = 1 := by
  simp [physicalCoframe, coframeOf]

private theorem dRaw_letterOf (m : ℕ) (k : ℤ) :
    dRaw m (letterOf cohLetters k) = if k = (m : ℤ) then 1 else 0 := by
  by_cases hk : k < 0
  · rw [letterOf_of_neg _ hk, dRaw_zero, ite_eq_right (by omega)]
  · rw [letterOf_of_nonneg _ (by omega), dRaw_letter]
    by_cases h : k = (m : ℤ)
    · simp [h]
    · have ht : k.toNat ≠ m := by omega
      simp [h, ht]

section Native

variable {r : ℕ}

private theorem beta_eq_of_row_col {D E : BetaDiagram (r + 1)}
    (hr : D.row = E.row) (hc : D.col = E.col) : D = E := by
  cases D
  cases E
  cases hr
  cases hc
  rfl

private noncomputable def rightWeights (D : BetaDiagram (r + 1)) : Fin (r + 1) → CohField :=
  Fin.snoc (coframeVec D) 1

private def rightPosition (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) : ℕ :=
  (D.col j - D.col (Fin.last r)).toNat

private theorem rightPosition_cast (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) :
    (rightPosition D j : ℤ) = D.col j - D.col (Fin.last r) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (D.col_strictAnti.antitone (Fin.le_last j)))

private theorem coframe_eq_sum (D : BetaDiagram (r + 1)) :
    coframe D = ∑ j : Fin (r + 1), C (rightWeights D j) * X ^ rightPosition D j := by
  rw [Fin.sum_univ_castSucc]
  simp only [rightWeights, Fin.snoc_castSucc, Fin.snoc_last, rightPosition, sub_self,
    Int.toNat_zero, pow_zero, C_1, mul_one]
  rw [add_comm]
  rfl

private theorem native_right_solve (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (i : Fin (r + 1)) :
    ∑ j : Fin (r + 1), fullMatrixOf cohLetters D i j * rightWeights D j =
      if i = 0 then topQuotient D else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [rightWeights, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  cases i using Fin.cases with
  | zero =>
    simp only [ite_true]
    change (∑ j : Fin r, letterOf cohLetters (D.row 0 - D.col j.castSucc) * coframeVec D j) +
      letterOf cohLetters D.largestLabel = topQuotient D
    rw [show topQuotient D = PowerSeries.coeff (span D)
        (PowerSeries.mk cohLetters * (uniPoly (coframeVec D) (colPos D) : PowerSeries CohField))
        from rfl, coeff_span, add_comm]
    exact congrArg (letterOf cohLetters D.largestLabel + ·)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  | succ i =>
    simp only [Fin.succ_ne_zero, ite_false]
    have h := congrFun
      (properMatrix_mulVec_coframeVecOf cohLetters D (properDet_cohLetters_ne_zero hD)) i
    simp only [Matrix.mulVec, dotProduct, properMatrixOf, Matrix.of_apply, Pi.neg_apply,
      topVecOf] at h
    change (∑ j : Fin r, letterOf cohLetters (D.row i.succ - D.col j.castSucc) *
      coframeVecOf cohLetters D j) + letterOf cohLetters (D.row i.succ - D.col (Fin.last r)) = 0
    rw [h, neg_add_cancel]

private theorem native_left_solve (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (j : Fin (r + 1)) :
    ∑ i : Fin (r + 1), rightWeights D.rotation i.rev * fullMatrixOf cohLetters D i j =
      if j = Fin.last r then topQuotient D.rotation else 0 := by
  have h := native_right_solve D.rotation hD.rotation j.rev
  rw [fullMatrixOf_rotation] at h
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.rev_rev] at h
  calc
    _ = ∑ i : Fin (r + 1), fullMatrixOf cohLetters D i.rev j * rightWeights D.rotation i := by
      rw [← Equiv.sum_comp Fin.revPerm
        (fun i => fullMatrixOf cohLetters D i.rev j * rightWeights D.rotation i)]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    _ = _ := by
      have hrev : j.rev = 0 ↔ j = Fin.last r := by
        rw [← Fin.rev_last, Fin.rev_inj]
      simpa only [hrev] using h

private theorem topQuotient_dRaw (D : BetaDiagram (r + 1)) (hD : D.Connected) (m : ℕ) :
    dRaw m (topQuotient D) =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), rightWeights D.rotation i.rev *
        (dRaw m (fullMatrixOf cohLetters D i j) * rightWeights D j) := by
  let a := fullMatrixOf cohLetters D
  let v := rightWeights D
  let u : Fin (r + 1) → CohField := fun i => rightWeights D.rotation i.rev
  have hright (i : Fin (r + 1)) :
      (∑ j, dRaw m (a i j) * v j) + (∑ j, a i j * dRaw m (v j)) =
        if i = 0 then dRaw m (topQuotient D) else 0 := by
    have h := congrArg (dRaw m) (native_right_solve D hD i)
    change dRaw m (∑ j, a i j * v j) = _ at h
    rw [dRaw_sum] at h
    simp only [dRaw_mul, Finset.sum_add_distrib] at h
    rw [h]
    split_ifs <;> simp [dRaw_zero]
  have hleft (j : Fin (r + 1)) :
      (∑ i, u i * a i j) = if j = Fin.last r then topQuotient D.rotation else 0 :=
    native_left_solve D hD j
  have hu : u 0 = 1 := by simp [u, rightWeights]
  have hv : v (Fin.last r) = 1 := by simp [v, rightWeights]
  have hvanish : (∑ i, u i * ∑ j, a i j * dRaw m (v j)) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hleft, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hv, dRaw_one, mul_zero]
  have hsum := congrArg
    (fun f : Fin (r + 1) → CohField => ∑ i, u i * f i) (funext hright)
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hu, one_mul] at hsum
  rw [hvanish, add_zero] at hsum
  change dRaw m (topQuotient D) = ∑ i, ∑ j, u i * (dRaw m (a i j) * v j)
  simpa only [Finset.mul_sum] using hsum.symm

private theorem left_right_position (D : BetaDiagram (r + 1)) (i j : Fin (r + 1)) :
    ((rightPosition D.rotation i.rev : ℤ) + rightPosition D j) =
      (span D : ℤ) - (D.row i - D.col j) := by
  rw [rightPosition_cast, rightPosition_cast, span_cast]
  simp only [BetaDiagram.rotation_col, Fin.rev_rev, Fin.rev_last, BetaDiagram.largestLabel]
  ring

/-- The coefficient at deficit `k` of the two directed coframes is the partial derivative
of the top quotient at the tied raw `span D - k`. -/
private theorem coframe_product_coeff (D : BetaDiagram (r + 1)) (hD : D.Connected)
    {k : ℕ} (hk : k < span D) :
    (coframe D.rotation * coframe D).coeff k = dRaw (span D - k) (topQuotient D) := by
  rw [topQuotient_dRaw D hD, coframe_eq_sum D.rotation, coframe_eq_sum D,
    ← Equiv.sum_comp Fin.revPerm (fun i => C (rightWeights D.rotation i) *
      X ^ rightPosition D.rotation i), Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, fullMatrixOf, Matrix.of_apply, dRaw_letterOf]
  rw [show (C (rightWeights D.rotation i.rev) * X ^ rightPosition D.rotation i.rev) *
      (C (rightWeights D j) * X ^ rightPosition D j) =
      C (rightWeights D.rotation i.rev * rightWeights D j) *
        X ^ (rightPosition D.rotation i.rev + rightPosition D j) by
    rw [map_mul, pow_add]; ring, coeff_C_mul, coeff_X_pow]
  have hpos := left_right_position D i j
  have htest : (rightPosition D.rotation i.rev + rightPosition D j = k) ↔
      D.row i - D.col j = ((span D - k : ℕ) : ℤ) := by omega
  by_cases h : D.row i - D.col j = ((span D - k : ℕ) : ℤ)
  · simp [h, (htest.mpr h).symm]
  · have hne : k ≠ rightPosition D.rotation i.rev + rightPosition D j :=
      fun hp => h (htest.mp hp.symm)
    simp [h, hne]

/-- FULL gives the entire physical product band at the true span, not just an individual
cofactor equality. -/
theorem physical_coframe_product_band_of_schur_eq {D E : BetaDiagram (r + 1)}
    (hD : D.Connected) (h : D.schur = E.schur) {k : ℕ} (hk : k < span D) :
    (physicalCoframe D.rotation * physicalCoframe D).coeff k =
      (physicalCoframe E.rotation * physicalCoframe E).coeff k := by
  have hE := D.connected_of_schur_eq E hD h
  obtain ⟨-, -, hspan, htop, -, -⟩ := coequal_data hD h
  apply physicalEmbed.injective
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    physicalCoframe_map, physicalCoframe_map, physicalCoframe_map, physicalCoframe_map,
    coframe_product_coeff D hD hk, coframe_product_coeff E hE (hspan ▸ hk), hspan, htop]


private theorem low_native_flags {s : ℕ} {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)}
    (hD : D.Connected) (hE : E.Connected) {k : ℕ} (hk : 0 < k)
    (hkN : k < span D) (hkE : k < span E)
    (h : ∀ i ≤ k, (coframe D).coeff i = (coframe E).coeff i) :
    (k ∈ colSet D ↔ k ∈ colSet E) ∧ (k ∈ rowSet D ↔ k ∈ rowSet E) := by
  have hnum : (numerator D).coeff k = (numerator E).coeff k := by
    simp only [numerator, numeratorOf_coeff, ite_eq_left hkN, ite_eq_left hkE]
    change PowerSeries.coeff k (letterSeries * (coframe D : PowerSeries CohField)) =
      PowerSeries.coeff k (letterSeries * (coframe E : PowerSeries CohField))
    rw [mul_comm letterSeries (coframe D : PowerSeries CohField),
      mul_comm letterSeries (coframe E : PowerSeries CohField)]
    exact coeff_mul_congr _ _ _ _ fun i hi => by simpa only [Polynomial.coeff_coe] using h i hi
  exact ⟨by rw [← coframe_coeff_ne_zero_iff hD hk, ← coframe_coeff_ne_zero_iff hE hk, h k le_rfl],
    by rw [← numerator_coeff_eq_zero_iff hD hk hkN,
      ← numerator_coeff_eq_zero_iff hE hk hkE, hnum]⟩

private theorem mem_colSet_rotation (D : BetaDiagram (r + 1)) (k : ℕ) :
    k ∈ colSet D.rotation ↔ 0 < k ∧ k < span D ∧ span D - k ∈ rowSet D := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    have he := colPos_rotation_add D j
    refine ⟨colPos_pos _ _, by rw [← span_rotation D]; exact colPos_lt_span _ _, ?_⟩
    rw [show span D - colPos D.rotation j = rowPos D j.rev by omega]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨_, _, h⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have he := colPos_rotation_add D i.rev
    rw [Fin.rev_rev] at he
    exact Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, by omega⟩

private theorem mem_rowSet_rotation (D : BetaDiagram (r + 1)) (k : ℕ) :
    k ∈ rowSet D.rotation ↔ 0 < k ∧ k < span D ∧ span D - k ∈ colSet D := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    have he := rowPos_rotation_add D i
    refine ⟨rowPos_pos _ _, by rw [← span_rotation D]; exact rowPos_lt_span _ _, ?_⟩
    rw [show span D - rowPos D.rotation i = colPos D i.rev by omega]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨_, _, h⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have he := rowPos_rotation_add D j.rev
    rw [Fin.rev_rev] at he
    exact Finset.mem_image.mpr ⟨j.rev, Finset.mem_univ _, by omega⟩

private theorem finset_eq_of_agree_off_one {A B : Finset ℕ} (hcard : A.card = B.card)
    (p : ℕ) (h : ∀ i, i ≠ p → (i ∈ A ↔ i ∈ B)) : A = B := by
  by_cases hpA : p ∈ A
  · by_cases hpB : p ∈ B
    · ext i
      by_cases hi : i = p
      · subst i; simp [hpA, hpB]
      · exact h i hi
    · symm
      apply Finset.eq_of_subset_of_card_le _ hcard.le
      intro i hi
      exact (h i (fun he => hpB (he ▸ hi))).mpr hi
  · apply Finset.eq_of_subset_of_card_le _ hcard.ge
    intro i hi
    exact (h i (fun he => hpA (he ▸ hi))).mp hi

private theorem native_eq_of_coframe_windows {D E : BetaDiagram (r + 1)}
    (hD : D.Connected) (hE : E.Connected) (hDn : D.col (Fin.last r) = 0)
    (hEn : E.col (Fin.last r) = 0) (hspan : span D = span E)
    (hR : ∀ k, 2 * k < span D → (coframe D).coeff k = (coframe E).coeff k)
    (hL : ∀ k, 2 * k < span D → (coframe D.rotation).coeff k = (coframe E.rotation).coeff k) :
    D = E := by
  have right (i : ℕ) (hi : 0 < i) (h : 2 * i < span D) :
      (i ∈ colSet D ↔ i ∈ colSet E) ∧ (i ∈ rowSet D ↔ i ∈ rowSet E) :=
    low_native_flags hD hE hi (by omega) (by omega) fun j hj => hR j (by omega)
  have left (i : ℕ) (hi : 0 < i) (h : 2 * i < span D) :
      (i ∈ colSet D.rotation ↔ i ∈ colSet E.rotation) ∧
      (i ∈ rowSet D.rotation ↔ i ∈ rowSet E.rotation) := by
    apply low_native_flags hD.rotation hE.rotation hi
    · rw [span_rotation]; omega
    · rw [span_rotation]; omega
    · exact fun j hj => hL j (by omega)
  have both (i : ℕ) (hmid : i ≠ span D / 2) :
      (i ∈ colSet D ↔ i ∈ colSet E) ∧ (i ∈ rowSet D ↔ i ∈ rowSet E) := by
    by_cases hi : 0 < i ∧ i < span D
    · by_cases hlo : 2 * i < span D
      · exact right i hi.1 hlo
      · have hhi : span D < 2 * i := by omega
        have h := left (span D - i) (by omega) (by omega)
        have hco := h.2
        have hro := h.1
        rw [mem_rowSet_rotation, mem_rowSet_rotation, ← hspan] at hco
        rw [mem_colSet_rotation, mem_colSet_rotation, ← hspan] at hro
        have hsub : span D - (span D - i) = i := by omega
        simpa only [hsub, show 0 < span D - i by omega, show span D - i < span D by omega,
          true_and] using And.intro hco hro
    · have hbounded (F : BetaDiagram (r + 1)) (hs : span F = span D) :
          i ∉ colSet F ∧ i ∉ rowSet F := by
        constructor
        · rintro hm
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          exact hi ⟨colPos_pos _ _, hs ▸ colPos_lt_span _ _⟩
        · rintro hm
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          exact hi ⟨rowPos_pos _ _, hs ▸ rowPos_lt_span _ _⟩
      have a := hbounded D rfl
      have b := hbounded E hspan.symm
      exact ⟨iff_of_false a.1 b.1, iff_of_false a.2 b.2⟩
  have hcol : colSet D = colSet E :=
    finset_eq_of_agree_off_one (by rw [card_colSet, card_colSet]) _ fun i hi => (both i hi).1
  have hrow : rowSet D = rowSet E :=
    finset_eq_of_agree_off_one (by rw [card_rowSet, card_rowSet]) _ fun i hi => (both i hi).2
  have hr : D.row = E.row := by
    apply strictAnti_eq_of_range_eq D.row_strictAnti E.row_strictAnti
    ext z
    rw [mem_range_row D hDn, mem_range_row E hEn, hspan, hrow]
  have hc : D.col = E.col := by
    apply strictAnti_eq_of_range_eq D.col_strictAnti E.col_strictAnti
    ext z
    rw [mem_range_col D hDn, mem_range_col E hEn, hcol]
  exact beta_eq_of_row_col hr hc

private theorem coeff_mul_of_lower_zero {K : Type*} [CommRing K]
    (p q : Polynomial K) (k : ℕ) (hp : ∀ i < k, p.coeff i = 0) :
    (p * q).coeff k = p.coeff k * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have hmem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k)
  rw [Finset.sum_eq_single_of_mem (k, 0) hmem]
  intro a ha hne
  have hj := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  have hi : a.1 < k := by
    by_contra h
    apply hne
    exact Prod.ext (by omega) (by omega)
  rw [hp _ hi, zero_mul]

/-- The actual FULL strict-half theorem in native lists. Both directed first coefficients
exist at the same degree and are nonzero and opposite. -/
theorem physical_strict_half_of_schur_eq {D E : BetaDiagram (r + 1)} (hD : D.Connected)
    (hDn : D.col (Fin.last r) = 0) (hEn : E.col (Fin.last r) = 0)
    (h : D.schur = E.schur) (hne : D ≠ E) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < span D ∧
      (∀ i < k, (physicalCoframe D).coeff i = (physicalCoframe E).coeff i ∧
        (physicalCoframe D.rotation).coeff i = (physicalCoframe E.rotation).coeff i) ∧
      (physicalCoframe D).coeff k ≠ (physicalCoframe E).coeff k ∧
      (physicalCoframe D).coeff k - (physicalCoframe E).coeff k =
        -((physicalCoframe D.rotation).coeff k - (physicalCoframe E.rotation).coeff k) := by
  classical
  have hE := D.connected_of_schur_eq E hD h
  have hs : span D = span E := congrArg Int.toNat (largestLabel_eq_of_schur_eq hD hE h)
  let a := physicalCoframe D
  let b := physicalCoframe E
  let c := physicalCoframe D.rotation
  let d := physicalCoframe E.rotation
  have e : ∃ k, 2 * k < span D ∧ (a.coeff k ≠ b.coeff k ∨ c.coeff k ≠ d.coeff k) := by
    by_contra! hn
    apply hne
    have lift (U V : BetaDiagram (r + 1)) (k : ℕ)
        (he : (physicalCoframe U).coeff k = (physicalCoframe V).coeff k) :
        (coframe U).coeff k = (coframe V).coeff k := by
      simpa only [← physicalCoframe_map, Polynomial.coeff_map] using congrArg physicalEmbed he
    exact native_eq_of_coframe_windows hD hE hDn hEn hs
      (fun k hk => lift D E k (hn k hk).1)
      (fun k hk => lift D.rotation E.rotation k (hn k hk).2)
  let k := Nat.find e
  have hk : 2 * k < span D := (Nat.find_spec e).1
  have hfirst : a.coeff k ≠ b.coeff k ∨ c.coeff k ≠ d.coeff k := (Nat.find_spec e).2
  have hpos : 0 < k := by
    by_contra! hk₀
    have hz : k = 0 := by omega
    simp [hz, a, b, c, d] at hfirst
  have hlow (i : ℕ) (hi : i < k) : a.coeff i = b.coeff i ∧ c.coeff i = d.coeff i := by
    have hno := Nat.find_min e hi
    have hiN : 2 * i < span D := by omega
    exact ⟨Classical.byContradiction (fun he => hno ⟨hiN, Or.inl he⟩),
      Classical.byContradiction (fun he => hno ⟨hiN, Or.inr he⟩)⟩
  have hprod : (a * c).coeff k = (b * d).coeff k := by
    rw [mul_comm a c, mul_comm b d]
    exact physical_coframe_product_band_of_schur_eq hD h (k := k) (by omega)
  have hz : (((a - b) * c) + ((c - d) * b)).coeff k = 0 := by
    rw [show (a - b) * c + (c - d) * b = a * c - b * d by ring,
      Polynomial.coeff_sub, hprod, sub_self]
  have hab (i : ℕ) (hi : i < k) : (a - b).coeff i = 0 :=
    by rw [Polynomial.coeff_sub, (hlow i hi).1, sub_self]
  have hcd (i : ℕ) (hi : i < k) : (c - d).coeff i = 0 :=
    by rw [Polynomial.coeff_sub, (hlow i hi).2, sub_self]
  rw [Polynomial.coeff_add, coeff_mul_of_lower_zero _ _ _ hab,
    coeff_mul_of_lower_zero _ _ _ hcd, Polynomial.coeff_sub, Polynomial.coeff_sub] at hz
  simp only [b, c, physicalCoframe_coeff_zero, mul_one] at hz
  have hsync : a.coeff k - b.coeff k = -(c.coeff k - d.coeff k) := by
    linear_combination hz
  refine ⟨k, hpos, hk, hlow, ?_, hsync⟩
  intro he
  have he' : c.coeff k = d.coeff k := by
    rw [he, sub_self] at hsync
    linear_combination hsync
  exact hfirst.elim (fun hbad => hbad he) (fun hbad => hbad he')

end Native

section Actual

/-- The native beta board of a connected profile; the same last-column normalization is
used on both directed boards. -/
def profileBetaDiagram {r : ℕ} (P : SkewGluing.Profile r) : BetaDiagram (r + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty := fun i => by
    have h := P.xi_sub_zeta i
    have hp : (0 : ℤ) < P.r i := by exact_mod_cast P.r_pos i
    omega

private theorem profileBetaDiagram_injective (r : ℕ) :
    Function.Injective (profileBetaDiagram (r := r)) := by
  intro P Q h
  have hx := congrArg BetaDiagram.row h
  have hz := congrArg BetaDiagram.col h
  change P.xi = Q.xi at hx
  change P.zeta = Q.zeta at hz
  apply SkewGluing.Profile.ext
  · funext i
    exact_mod_cast ((P.xi_sub_zeta i).symm.trans
      (by rw [hx, hz, Q.xi_sub_zeta] : P.xi i - P.zeta i = (Q.r i : ℤ)))
  · funext i
    exact_mod_cast ((P.xi_succ_sub_zeta_castSucc i).symm.trans
      (by rw [hx, hz, Q.xi_succ_sub_zeta_castSucc] :
          P.xi i.succ - P.zeta i.castSucc = (Q.g i : ℤ)))

/-- The beta board of a native connected profile is connected in the coframe convention. -/
theorem profileBetaDiagram_connected {r : ℕ} (P : SkewGluing.Profile r) :
    (profileBetaDiagram P).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  let j : Fin r := ⟨i.val, by omega⟩
  have hj : j.castSucc = i := Fin.ext rfl
  have hj' : j.succ = (⟨i.val + 1, hi⟩ : Fin (r + 1)) := Fin.ext rfl
  change P.zeta i ≤ P.xi ⟨i.val + 1, hi⟩
  simpa only [hj, hj'] using P.zeta_le_xi_succ j

/-- Rotation of a normalized profile rotates its literal beta diagram. -/
theorem profileBetaDiagram_rotate {r : ℕ} (P : SkewGluing.Profile r) :
    profileBetaDiagram P.rotate = (profileBetaDiagram P).rotation := by
  have hr : (profileBetaDiagram P.rotate).row = (profileBetaDiagram P).rotation.row := by
    funext i
    change P.rotate.xi i = P.xi 0 - P.zeta (Fin.last r) - P.zeta i.rev
    rw [P.xi_rotate, P.zeta_last, sub_zero]
  have hc : (profileBetaDiagram P.rotate).col = (profileBetaDiagram P).rotation.col := by
    funext i
    change P.rotate.zeta i = P.xi 0 - P.zeta (Fin.last r) - P.xi i.rev
    rw [P.zeta_rotate, P.zeta_last, sub_zero]
  exact beta_eq_of_row_col hr hc

private theorem complete_eq_hh (k : ℤ) : complete k = SkewGluing.hh k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [complete_of_neg hk, SkewGluing.hh_of_neg hk]
  · rw [complete_zero, SkewGluing.hh_zero]
  · rw [complete_of_pos hk, SkewGluing.hh, ite_eq_right (not_lt_of_ge hk.le), SkewGluing.hPos]
    rw [dite_eq_left (by omega)]

private theorem profileBetaDiagram_schur {r : ℕ} (P : SkewGluing.Profile r) :
    (profileBetaDiagram P).schur = P.schur := by
  simp only [BetaDiagram.schur, BetaDiagram.matrix, SkewGluing.Profile.schur, profileBetaDiagram,
    complete_eq_hh]

/-- Native beta normalization preserves the actual cell span. -/
theorem profileBetaDiagram_span {r : ℕ} (P : SkewGluing.Profile r) :
    span (profileBetaDiagram P) = SkewGluing.span P.cells := by
  have hs := SkewGluing.Profile.span_cells P
  unfold span BetaDiagram.largestLabel
  change (P.xi 0 - P.zeta (Fin.last r)).toNat = SkewGluing.span P.cells
  rw [P.zeta_last, sub_zero, ← hs, Int.toNat_natCast]

/-- A cell diagram's right coframe, computed from its actual translation-normalized profile. -/
noncomputable def cellPhysicalCoframe (D : SkewGluing.Diagram) :
    Polynomial PhysicalCoframeField :=
  physicalCoframe (profileBetaDiagram (SkewGluing.cellProfile D).2)

theorem cellPhysicalCoframe_translate {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (t : ℤ × ℤ) :
    cellPhysicalCoframe (SkewGluing.translate t D) = cellPhysicalCoframe D := by
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_translate hD t]

@[simp] theorem cellPhysicalCoframe_coeff_zero (D : SkewGluing.Diagram) :
    (cellPhysicalCoframe D).coeff 0 = 1 := physicalCoframe_coeff_zero _

/-- A genuine row probe extends the top row of the literal normalized profile, keeping all
lower rows and overlap lengths. This is not scalar concatenation. -/
def rowProbeProfile {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) : SkewGluing.Profile r where
  r i := P.r i + if i = 0 then t else 0
  g := P.g
  r_pos i := lt_of_lt_of_le (P.r_pos i) (Nat.le_add_right _ _)
  g_lt_castSucc i := lt_of_lt_of_le (P.g_lt_castSucc i) (Nat.le_add_right _ _)
  g_lt_succ i := lt_of_lt_of_le (P.g_lt_succ i) (Nat.le_add_right _ _)

private theorem rowProbe_zeta {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) (i : Fin (r + 1)) :
    (rowProbeProfile P t).zeta i = P.zeta i := by
  simp [SkewGluing.Profile.zeta, rowProbeProfile, Fin.succ_ne_zero]

private theorem rowProbe_xi_succ {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) (i : Fin r) :
    (rowProbeProfile P t).xi i.succ = P.xi i.succ := by
  unfold SkewGluing.Profile.xi
  rw [rowProbe_zeta]
  simp only [rowProbeProfile, Fin.succ_ne_zero, ite_false, add_zero]

private theorem rowProbe_xi_zero {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) :
    (rowProbeProfile P t).xi 0 = P.xi 0 + t := by
  unfold SkewGluing.Profile.xi
  rw [rowProbe_zeta]
  simp only [rowProbeProfile, ite_true, Nat.cast_add, add_assoc]

theorem letterOf_physical (k : ℤ) :
    letterOf physicalCoframeLetters k =
      algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewGluing.hh k) := by
  by_cases h : k < 0 <;> simp [letterOf, physicalCoframeLetters, SkewGluing.hh, h]

private theorem physical_proper_det_ne_zero {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) : (properMatrixOf physicalCoframeLetters D).det ≠ 0 := by
  let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
  have hm : properMatrixOf physicalCoframeLetters D = f.mapMatrix D.cornerBoard := by
    ext i j
    simp [f, properMatrixOf, BetaDiagram.cornerBoard, betaBoard, letterOf_physical, complete_eq_hh]
  rw [hm, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField)).mpr
    (D.cornerPolynomial_ne_zero hD)

theorem physical_schur_eq {r : ℕ} (P : SkewGluing.Profile r) :
    schurOf physicalCoframeLetters (profileBetaDiagram P) =
      algebraMap SkewGluing.Lambda PhysicalCoframeField P.schur := by
  let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
  have hm : fullMatrixOf physicalCoframeLetters (profileBetaDiagram P) =
      f.mapMatrix (profileBetaDiagram P).matrix := by
    ext i j
    simp [f, fullMatrixOf, BetaDiagram.matrix, letterOf_physical, complete_eq_hh]
  rw [schurOf, hm, ← RingHom.map_det]
  exact congrArg f (profileBetaDiagram_schur P)

private theorem cellPhysicalCoframe_cells {r : ℕ} (P : SkewGluing.Profile r) :
    cellPhysicalCoframe P.cells = physicalCoframe (profileBetaDiagram P) := by
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_cells P]

/-- The complete native row-cap functional at every length. The cell diagram on the left is
actual and connected; the proper corner and all native unit entries are unchanged. -/
theorem cellSchur_rowProbeProfile {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) :
    algebraMap SkewGluing.Lambda PhysicalCoframeField
      (SkewGluing.cellSchur (rowProbeProfile P t).cells) =
    cornerOf physicalCoframeLetters (profileBetaDiagram P) *
      PowerSeries.coeff (SkewGluing.span P.cells + t)
        (seriesOf physicalCoframeLetters *
          (cellPhysicalCoframe P.cells : PowerSeries PhysicalCoframeField)) := by
  let B := profileBetaDiagram P
  let C := profileBetaDiagram (rowProbeProfile P t)
  have hm : properMatrixOf physicalCoframeLetters C = properMatrixOf physicalCoframeLetters B := by
    ext i j
    change letterOf physicalCoframeLetters
        ((rowProbeProfile P t).xi i.succ - (rowProbeProfile P t).zeta j.castSucc) =
      letterOf physicalCoframeLetters (P.xi i.succ - P.zeta j.castSucc)
    rw [rowProbe_xi_succ, rowProbe_zeta]
  have ht : topVecOf physicalCoframeLetters C = topVecOf physicalCoframeLetters B := by
    funext i
    change letterOf physicalCoframeLetters
        ((rowProbeProfile P t).xi i.succ - (rowProbeProfile P t).zeta (Fin.last r)) =
      letterOf physicalCoframeLetters (P.xi i.succ - P.zeta (Fin.last r))
    rw [rowProbe_xi_succ, rowProbe_zeta]
  have hcol : colPos C = colPos B := by
    funext j
    change ((rowProbeProfile P t).zeta j.castSucc - (rowProbeProfile P t).zeta (Fin.last r)).toNat =
      (P.zeta j.castSucc - P.zeta (Fin.last r)).toNat
    rw [rowProbe_zeta (i := j.castSucc), rowProbe_zeta (i := Fin.last r)]
  have hcf : physicalCoframe C = physicalCoframe B := by
    unfold physicalCoframe coframeOf coframeVecOf
    rw [hm, ht, hcol]
  have hspan : span C = SkewGluing.span P.cells + t := by
    have hs := SkewGluing.Profile.span_cells P
    unfold span BetaDiagram.largestLabel
    change ((rowProbeProfile P t).xi 0 - (rowProbeProfile P t).zeta (Fin.last r)).toNat = _
    rw [rowProbe_xi_zero, (rowProbeProfile P t).zeta_last, sub_zero, ← hs, ← Nat.cast_add,
      Int.toNat_natCast]
  have hC : C.Connected := profileBetaDiagram_connected (rowProbeProfile P t)
  have hproper := physical_proper_det_ne_zero hC
  have hcorner : cornerOf physicalCoframeLetters C = cornerOf physicalCoframeLetters B := by
    unfold cornerOf
    rw [hm]
  rw [SkewGluing.cellSchur_cells, ← physical_schur_eq (rowProbeProfile P t),
    cellPhysicalCoframe_cells P]
  change schurOf physicalCoframeLetters C = _
  rw [schurOf_eq_cornerOf_mul_topQuotientOf physicalCoframeLetters C hproper, hcorner]
  have htop : topQuotientOf physicalCoframeLetters C =
      PowerSeries.coeff (SkewGluing.span P.cells + t)
        (seriesOf physicalCoframeLetters * (physicalCoframe B : PowerSeries PhysicalCoframeField)) := by
    change PowerSeries.coeff (span C)
      (seriesOf physicalCoframeLetters * (physicalCoframe C : PowerSeries PhysicalCoframeField)) = _
    rw [hspan, hcf]
  rw [htop]

/-- Connected FULL mates that are literally distinct after normalization have the same
first discrepancy in the two directed coframes, strictly before the midpoint. This statement
needs no lower classification; all its determinants use the complete physical alphabet. -/
theorem cell_strict_half_of_cellSchur_eq {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hFULL : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    (hne : SkewGluing.cellProfile F ≠ SkewGluing.cellProfile H) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < SkewGluing.span F ∧
      (∀ i < k, (cellPhysicalCoframe F).coeff i = (cellPhysicalCoframe H).coeff i ∧
        (cellPhysicalCoframe (SkewGluing.rotate F)).coeff i =
          (cellPhysicalCoframe (SkewGluing.rotate H)).coeff i) ∧
      (cellPhysicalCoframe F).coeff k ≠ (cellPhysicalCoframe H).coeff k ∧
      (cellPhysicalCoframe F).coeff k - (cellPhysicalCoframe H).coeff k =
        -((cellPhysicalCoframe (SkewGluing.rotate F)).coeff k -
          (cellPhysicalCoframe (SkewGluing.rotate H)).coeff k) := by
  have hr := SkewGluing.cellProfile_fst_eq_of_cellSchur_eq hF hH hFULL
  rw [SkewGluing.cellSchur_of_isConnectedSkew hF, SkewGluing.cellSchur_of_isConnectedSkew hH]
    at hFULL
  have hspan : span (profileBetaDiagram (SkewGluing.cellProfile F).2) = SkewGluing.span F := by
    obtain ⟨v, hv⟩ := hF.exists_translate_cells
    rw [profileBetaDiagram_span]
    conv_rhs => rw [hv, SkewGluing.span_translate]
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_rotate hF, SkewGluing.cellProfile_rotate hH, ← hspan]
  generalize SkewGluing.cellProfile F = P at hr hFULL hne ⊢
  generalize SkewGluing.cellProfile H = Q at hr hFULL hne ⊢
  obtain ⟨p, P⟩ := P
  obtain ⟨q, Q⟩ := Q
  change p = q at hr
  subst q
  have hb : profileBetaDiagram P ≠ profileBetaDiagram Q :=
    fun he => hne (congrArg (Sigma.mk p) (profileBetaDiagram_injective p he))
  have hs : (profileBetaDiagram P).schur = (profileBetaDiagram Q).schur := by
    simpa only [profileBetaDiagram_schur] using hFULL
  simpa only [profileBetaDiagram_rotate] using
    physical_strict_half_of_schur_eq (profileBetaDiagram_connected P) P.zeta_last Q.zeta_last hs hb

/-- Whole equality supplies the complete product of the two directed coframes
below the actual parent span. Neither member needs a chart. -/
theorem cell_coframe_product_band_of_cellSchur_eq {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hFULL : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {k : ℕ} (hk : k < SkewGluing.span F) :
    (cellPhysicalCoframe (SkewGluing.rotate F) * cellPhysicalCoframe F).coeff k =
      (cellPhysicalCoframe (SkewGluing.rotate H) * cellPhysicalCoframe H).coeff k := by
  have hr := SkewGluing.cellProfile_fst_eq_of_cellSchur_eq hF hH hFULL
  rw [SkewGluing.cellSchur_of_isConnectedSkew hF, SkewGluing.cellSchur_of_isConnectedSkew hH]
    at hFULL
  have hspan : span (profileBetaDiagram (SkewGluing.cellProfile F).2) = SkewGluing.span F := by
    obtain ⟨v, hv⟩ := hF.exists_translate_cells
    rw [profileBetaDiagram_span]
    conv_rhs => rw [hv, SkewGluing.span_translate]
  rw [← hspan] at hk
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_rotate hF, SkewGluing.cellProfile_rotate hH]
  generalize SkewGluing.cellProfile F = P at hr hFULL hk ⊢
  generalize SkewGluing.cellProfile H = Q at hr hFULL ⊢
  obtain ⟨p, P⟩ := P
  obtain ⟨q, Q⟩ := Q
  change p = q at hr
  subst q
  have hs : (profileBetaDiagram P).schur = (profileBetaDiagram Q).schur := by
    simpa only [profileBetaDiagram_schur] using hFULL
  simpa only [profileBetaDiagram_rotate] using
    physical_coframe_product_band_of_schur_eq (profileBetaDiagram_connected P) hs hk

/-- The complete physical coframe together with the true span determines the
literal normalized profile of a connected diagram. -/
theorem cellProfile_eq_of_cellPhysicalCoframe_eq {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hs : SkewGluing.span F = SkewGluing.span H)
    (hc : cellPhysicalCoframe F = cellPhysicalCoframe H) :
    SkewGluing.cellProfile F = SkewGluing.cellProfile H := by
  have physical_span {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
      span (profileBetaDiagram (SkewGluing.cellProfile D).2) = SkewGluing.span D := by
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    rw [profileBetaDiagram_span]
    conv_rhs => rw [hv, SkewGluing.span_translate]
  have hspan := (physical_span hF).trans (hs.trans (physical_span hH).symm)
  have hco := congrArg (Polynomial.map physicalEmbed) hc
  simp only [cellPhysicalCoframe, physicalCoframe_map] at hco
  generalize SkewGluing.cellProfile F = P at hspan hco ⊢
  generalize SkewGluing.cellProfile H = Q at hspan hco ⊢
  obtain ⟨p, P⟩ := P
  obtain ⟨q, Q⟩ := Q
  obtain ⟨hpq, he⟩ := eq_of_coframe_eq P.zeta_last Q.zeta_last
    (profileBetaDiagram_connected P) (profileBetaDiagram_connected Q) hspan hco
  subst q
  exact congrArg (Sigma.mk p) (profileBetaDiagram_injective p (eq_of_heq he))

/-- The number of coefficients at degrees strictly below half the span. -/
def halfBandLength (N : ℕ) : ℕ := (N + 1) / 2

/-- The coefficient column of an actual diagram in a specified span window. -/
noncomputable def cellHalfBand (N : ℕ) (D : SkewGluing.Diagram) :
    Fin (halfBandLength N) → PhysicalCoframeField :=
  fun j => (cellPhysicalCoframe D).coeff j

/-- Any two literally distinct actual FULL mates give independent half-band columns. -/
theorem cellHalfBand_linearIndependent_pair {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hs : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    (hne : SkewGluing.cellProfile F ≠ SkewGluing.cellProfile H) :
    LinearIndependent PhysicalCoframeField
      (![cellHalfBand (SkewGluing.span F) F, cellHalfBand (SkewGluing.span F) H]) := by
  obtain ⟨k, hk₀, hk, _, hdiff, _⟩ := cell_strict_half_of_cellSchur_eq hF hH hs hne
  let a : Fin (halfBandLength (SkewGluing.span F)) := ⟨0, by unfold halfBandLength; omega⟩
  let b : Fin (halfBandLength (SkewGluing.span F)) := ⟨k, by unfold halfBandLength; omega⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hsum : c 0 + c 1 = 0 := by
    have ha := congrFun hc a
    simpa [cellHalfBand, a] using ha
  have hweighted : c 0 * (cellPhysicalCoframe F).coeff k +
      c 1 * (cellPhysicalCoframe H).coeff k = 0 := by
    have hb := congrFun hc b
    simpa [cellHalfBand, b] using hb
  have hz : c 0 * ((cellPhysicalCoframe F).coeff k - (cellPhysicalCoframe H).coeff k) = 0 := by
    linear_combination hweighted - (cellPhysicalCoframe H).coeff k * hsum
  have h₀ := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hdiff)
  have h₁ : c 1 = 0 := by simpa [h₀] using hsum
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Full half-band rank for any finite distinct literal subfamily of one rotation orbit,
including the selfrotating and single-row cases. -/
theorem cellHalfBand_linearIndependent_of_rotation_class
    {F : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    {ι : Type*} [Fintype ι] (D : ι → SkewGluing.Diagram)
    (hOrbit : ∀ i, SkewGluing.RotationMates F (D i))
    (hliteral : Function.Injective (SkewGluing.cellProfile ∘ D)) :
    LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (SkewGluing.span F) (D i)) := by
  classical
  let R := SkewGluing.rotate F
  have horbit (i : ι) : SkewGluing.cellProfile (D i) = SkewGluing.cellProfile F ∨
      SkewGluing.cellProfile (D i) = SkewGluing.cellProfile R := by
    rcases hOrbit i with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl (ht ▸ SkewGluing.cellProfile_translate hF t)
    · exact Or.inr (ht ▸ SkewGluing.cellProfile_translate (SkewGluing.isConnectedSkew_rotate hF) t)
  by_cases hself : SkewGluing.cellProfile F = SkewGluing.cellProfile R
  · have hall (i : ι) : SkewGluing.cellProfile (D i) = SkewGluing.cellProfile F :=
      (horbit i).elim id (·.trans hself.symm)
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hi (j : ι) : j = i := hliteral ((hall j).trans (hall i).symm)
    have hspan : 0 < SkewGluing.span F := by
      obtain ⟨v, hv⟩ := hF.exists_translate_cells
      rw [hv, SkewGluing.span_translate, ← profileBetaDiagram_span]
      exact span_pos _
    let z : Fin (halfBandLength (SkewGluing.span F)) := ⟨0, by unfold halfBandLength; omega⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => (hj (hi j)).elim)] at hc
    simpa [cellHalfBand, z] using congrFun hc z
  · have hpair := cellHalfBand_linearIndependent_pair hF (SkewGluing.isConnectedSkew_rotate hF)
      (SkewGluing.cellSchur_rotate F).symm hself
    let t : ι → Fin 2 := fun i =>
      if SkewGluing.cellProfile (D i) = SkewGluing.cellProfile F then 0 else 1
    have ht (i : ι) :
        SkewGluing.cellProfile (D i) = (![SkewGluing.cellProfile F, SkewGluing.cellProfile R]) (t i) := by
      unfold t
      split_ifs with he
      · simpa using he
      · simpa using (horbit i).resolve_left he
    have htin : Function.Injective t := fun i j he =>
      hliteral ((ht i).trans (he ▸ (ht j).symm))
    have hv : (fun i => cellHalfBand (SkewGluing.span F) (D i)) =
        (![cellHalfBand (SkewGluing.span F) F, cellHalfBand (SkewGluing.span F) R]) ∘ t := by
      funext i
      by_cases he : SkewGluing.cellProfile (D i) = SkewGluing.cellProfile F
      · have he' : cellHalfBand (SkewGluing.span F) (D i) = cellHalfBand (SkewGluing.span F) F := by
          unfold cellHalfBand cellPhysicalCoframe
          rw [he]
        simpa [Function.comp_apply, show t i = 0 from ite_eq_left he] using he'
      · have he' : cellHalfBand (SkewGluing.span F) (D i) = cellHalfBand (SkewGluing.span F) R := by
          unfold cellHalfBand cellPhysicalCoframe
          rw [(horbit i).resolve_left he]
        simpa [Function.comp_apply, show t i = 1 from ite_eq_right he] using he'
    rw [hv]
    exact hpair.comp t htin

/-- `J` supplies the rotation orbit for an actual chartless lower FULL class at the unchanged
original-area ceiling. -/
theorem cellHalfBand_linearIndependent_of_chartless_class {n : ℕ} (hJ : JointPackage n)
    {F : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F) (hn : F.card < n + 1)
    (hroot : ¬ SkewGluing.HasProperChart F)
    {ι : Type*} [Fintype ι] (D : ι → SkewGluing.Diagram)
    (hD : ∀ i, SkewGluing.IsConnectedSkew (D i))
    (hFULL : ∀ i, SkewGluing.cellSchur F = SkewGluing.cellSchur (D i))
    (hliteral : Function.Injective (SkewGluing.cellProfile ∘ D)) :
    LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (SkewGluing.span F) (D i)) :=
  cellHalfBand_linearIndependent_of_rotation_class hF D
    (fun i => hJ.1 F (D i) hF (hD i) (hFULL i) (Nat.lt_succ_iff.mp hn) hroot) hliteral

/-- The lower FULL class of a rooted member returns actual charts with the entire transported
mark and the same outer whole. This does not supply the two normalized cap streams. -/
theorem exists_halfBand_common_fiber_charts {n : ℕ} (hJ : JointPackage n)
    {F : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F) (hn : F.card < n + 1)
    (hroot : SkewGluing.HasProperChart F) :
    ∃ χ : SkewGluing.Chart, χ.IsSourceMinimal F ∧
      ∀ H : SkewGluing.Diagram, SkewGluing.IsConnectedSkew H →
        SkewGluing.cellSchur F = SkewGluing.cellSchur H →
        ∃ ψ : SkewGluing.Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
          (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧
          SkewGluing.cellSchur ψ.D = SkewGluing.cellSchur χ.D := by
  obtain ⟨χ, hχ⟩ := SkewGluing.exists_isSourceMinimal_of_rooted hroot
  refine ⟨χ, hχ, fun H hH hs => ?_⟩
  exact SkewGluing.exists_chart_of_mem_fiberClass hχ.1.2.2.2 hχ.1.2.2.1
    (mem_fiber_of_strict_lower_mate hJ hF hH hs hn hχ)

end Actual

section Multiplicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem multiset_sum_eq_count_sum (f : ι → PhysicalCoframeField) (s : Multiset ι) :
    (s.map f).sum = ∑ i, (s.count i : PhysicalCoframeField) * f i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [Multiset.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ i : ι, ((if i = a then 1 else 0 : ℕ) : PhysicalCoframeField) * f i) =
        f a := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi => by simp [hi])]
      simp
    rw [hsingle, add_comm]

/-- Multiplicity recovery from supplied independent columns and a paid physical sum band.
The index enumerates distinct literal diagrams, and a multiset may repeat an index. -/
theorem halfBand_multiset_eq_of_linearIndependent {N : ℕ} (D : ι → SkewGluing.Diagram)
    (hRank : LinearIndependent PhysicalCoframeField (fun i => cellHalfBand N (D i)))
    {a b : Multiset ι}
    (hpaid : ∀ j : Fin (halfBandLength N),
      (a.map (fun i => cellHalfBand N (D i) j)).sum =
      (b.map (fun i => cellHalfBand N (D i) j)).sum) : a = b := by
  simp only [multiset_sum_eq_count_sum] at hpaid
  let c : ι → PhysicalCoframeField := fun i => (a.count i : PhysicalCoframeField) - b.count i
  have hz : ∑ i, c i • cellHalfBand N (D i) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c, sub_mul,
      Finset.sum_sub_distrib, hpaid j, sub_self]
  apply Multiset.ext.mpr
  intro i
  have hi := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hRank c hz i)
  exact_mod_cast hi

omit [DecidableEq ι] in
/-- The finite literal class size bound once all its physical columns have full rank. -/
theorem halfBand_class_card_le_of_linearIndependent {N : ℕ} (D : ι → SkewGluing.Diagram)
    (hRank : LinearIndependent PhysicalCoframeField (fun i => cellHalfBand N (D i))) :
    Fintype.card ι ≤ halfBandLength N := by
  simpa only [Module.finrank_fin_fun] using hRank.fintype_card_le_finrank

/-- In a chartless lower FULL class a paid sum band recovers literal multiplicity. -/
theorem halfBand_multiset_eq_of_chartless_class {n : ℕ} (hJ : JointPackage n)
    {F : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F) (hn : F.card < n + 1)
    (hroot : ¬ SkewGluing.HasProperChart F) (D : ι → SkewGluing.Diagram)
    (hD : ∀ i, SkewGluing.IsConnectedSkew (D i))
    (hFULL : ∀ i, SkewGluing.cellSchur F = SkewGluing.cellSchur (D i))
    (hliteral : Function.Injective (SkewGluing.cellProfile ∘ D)) {a b : Multiset ι}
    (hpaid : ∀ j : Fin (halfBandLength (SkewGluing.span F)),
      (a.map (fun i => cellHalfBand (SkewGluing.span F) (D i) j)).sum =
      (b.map (fun i => cellHalfBand (SkewGluing.span F) (D i) j)).sum) :
    a = b :=
  halfBand_multiset_eq_of_linearIndependent D
    (cellHalfBand_linearIndependent_of_chartless_class hJ hF hn hroot D hD hFULL hliteral) hpaid

end Multiplicity

private theorem linearIndependent_product_rows {K I J A B : Type*} [Field K]
    [Fintype I] [Fintype J] {v : I → A → K} {w : J → B → K}
    (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    LinearIndependent K (fun d : I × J => fun r : A × B => v d.1 r.1 * w d.2 r.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc d
  have h₁ (b : B) : ∀ i, ∑ j, c (i, j) * w j b = 0 := by
    apply Fintype.linearIndependent_iff.mp hv
    funext a
    have hh := congrFun hc (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type] at hh
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hh
  exact Fintype.linearIndependent_iff.mp hw (fun j => c (d.1, j))
    (funext fun b => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h₁ b d.1) d.2

/-- Independent columns in each slot remain independent in the ordered product of the
coefficient windows. This does not produce the physical observations for separate slots. -/
theorem linearIndependent_ordered_coefficient_products {K : Type*} [Field K] {m : ℕ}
    {I A : Fin m → Type*} [∀ i, Fintype (I i)] (v : ∀ i, I i → A i → K)
    (hv : ∀ i, LinearIndependent K (v i)) :
    LinearIndependent K (fun d : (∀ i, I i) => fun r : (∀ i, A i) => ∏ i, v i (d i) (r i)) := by
  classical
  induction m with
  | zero =>
    apply Fintype.linearIndependent_iff.mpr
    intro c hc d
    let r : ∀ i, A i := fun i => i.elim0
    have he (e : ∀ i, I i) : e = d := funext fun i => i.elim0
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _) (fun e _ h => (h (he e)).elim)] at hc
    simpa [r] using congrFun hc r
  | succ m ih =>
    let e : (∀ i, I i) ≃ I 0 × (∀ i : Fin m, I i.succ) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun x => Fin.cons x.1 x.2
        left_inv := fun x => funext fun i =>
          Fin.cases (motive := fun j => Fin.cons (x 0) (fun k => x k.succ) j = x j)
            (Fin.cons_zero _ _) (Fin.cons_succ _ _) i
        right_inv := by
          intro x
          apply Prod.ext
          · change Fin.cons x.1 x.2 0 = x.1
            exact Fin.cons_zero _ _
          · funext j
            change Fin.cons x.1 x.2 j.succ = x.2 j
            exact Fin.cons_succ _ _ _ }
    have htail := ih (fun i => v i.succ) (fun i => hv i.succ)
    have hpair := linearIndependent_product_rows (hv 0) htail
    apply Fintype.linearIndependent_iff.mpr
    intro c hc d
    have hz : ∀ r : A 0 × (∀ i : Fin m, A i.succ),
        ∑ x : I 0 × (∀ i : Fin m, I i.succ), c (e.symm x) *
          (v 0 x.1 r.1 * ∏ i : Fin m, v i.succ (x.2 i) (r.2 i)) = 0 := by
      intro r
      have hh := congrFun hc (Fin.cons r.1 r.2)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
      rw [← e.symm.sum_comp
        (fun x => c x * ∏ i, v i (x i) (Fin.cons r.1 r.2 i))] at hh
      have he (x : I 0 × (∀ i : Fin m, I i.succ)) : e.symm x = Fin.cons x.1 x.2 := rfl
      simpa only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hh
    have hzero := Fintype.linearIndependent_iff.mp hpair (c ∘ e.symm)
      (funext fun r => by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Function.comp_apply] using hz r) (e d)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hzero

/-- The ordered coefficient products of independently supplied lower chartless FULL slots
have full column rank. All slots retain the same original-area ceiling. -/
theorem cellHalfBand_ordered_products_of_chartless_classes {n m : ℕ} (hJ : JointPackage n)
    {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (F : Fin m → SkewGluing.Diagram)
    (D : ∀ i, ι i → SkewGluing.Diagram)
    (hF : ∀ i, SkewGluing.IsConnectedSkew (F i)) (hn : ∀ i, (F i).card < n + 1)
    (hroot : ∀ i, ¬ SkewGluing.HasProperChart (F i))
    (hD : ∀ i j, SkewGluing.IsConnectedSkew (D i j))
    (hFULL : ∀ i j, SkewGluing.cellSchur (F i) = SkewGluing.cellSchur (D i j))
    (hliteral : ∀ i, Function.Injective (SkewGluing.cellProfile ∘ D i)) :
    LinearIndependent PhysicalCoframeField
      (fun d : (∀ i, ι i) => fun r : (∀ i, Fin (halfBandLength (SkewGluing.span (F i)))) =>
        ∏ i, cellHalfBand (SkewGluing.span (F i)) (D i (d i)) (r i)) :=
  linearIndependent_ordered_coefficient_products (I := ι)
    (A := fun i => Fin (halfBandLength (SkewGluing.span (F i))))
    (fun i j => cellHalfBand (SkewGluing.span (F i)) (D i j))
    (fun i => cellHalfBand_linearIndependent_of_chartless_class hJ (hF i) (hn i)
      (hroot i) (D i) (hD i) (hFULL i) (hliteral i))

/-- The exact half-band arithmetic for each retained coarse index and the shifted opposing
stream. The two deficits both lie in the paid fine band, and consecutive tops interlace. -/
theorem halfBand_probe_deficits {m τ α ε k : ℕ} (hα : α < τ) (hε : 0 < ε)
    (hεinner : 2 * ε < τ + α) (hk : k < halfBandLength m) :
    k * τ < k * τ + ε ∧ k * τ + ε < (k + 1) * τ ∧
      k * τ + ε < halfBandLength (m * τ + α) := by
  have hετ : ε < τ := by omega
  have hmul := Nat.mul_le_mul_right τ (show 2 * k + 1 ≤ m by
    unfold halfBandLength at hk
    omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · unfold halfBandLength
    have h : 2 * (k * τ + ε) < m * τ + α := by rw [Nat.mul_add]; omega
    omega

/-- The coincident streams for a selfrotating marked inner use the unshifted fine deficits. -/
theorem halfBand_probe_deficit_self {m τ α k : ℕ} (hτ : 0 < τ)
    (hk : k < halfBandLength m) : k * τ < halfBandLength (m * τ + α) := by
  have hmul := Nat.mul_le_mul_right τ (show 2 * k + 1 ≤ m by
    unfold halfBandLength at hk
    omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
  unfold halfBandLength
  omega

/-- Every finite collection of physical rational weights has a common finite raw ceiling
for its numerators and nonzero denominators. The ceiling can also bound the span and any
finite list of calibration quantities included among the weights. -/
theorem exists_halfBand_raw_ceiling {ι : Type*} [Fintype ι]
    (a : ι → PhysicalCoframeField) (N : ℕ) :
    ∃ B : ℕ, N ≤ B ∧ ∀ i, ∃ p q : SkewGluing.Lambda,
      q ∈ nonZeroDivisors SkewGluing.Lambda ∧
      algebraMap SkewGluing.Lambda PhysicalCoframeField p /
        algebraMap SkewGluing.Lambda PhysicalCoframeField q = a i ∧
      ∀ j ∈ p.vars ∪ q.vars, (j : ℕ) ≤ B := by
  classical
  choose p q hq he using fun i => IsFractionRing.div_surjective SkewGluing.Lambda (a i)
  let S := Finset.univ.biUnion fun i => (p i).vars ∪ (q i).vars
  let b := S.sup (fun j : ℕ+ => (j : ℕ))
  refine ⟨max N b, le_max_left _ _, fun i => ⟨p i, q i, hq i, he i, ?_⟩⟩
  intro j hj
  have hm : j ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
  exact (Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hm).trans (le_max_right _ _)

section FreshRaw

private noncomputable def shiftRawRing (j : ℕ+) (c : ℚ) :
    SkewGluing.Lambda →ₐ[ℚ] SkewGluing.Lambda :=
  MvPolynomial.aeval fun k =>
    if k = j then MvPolynomial.X k + MvPolynomial.C c else MvPolynomial.X k

private theorem shiftRawRing_X (j k : ℕ+) (c : ℚ) :
    shiftRawRing j c (MvPolynomial.X k) =
      if k = j then MvPolynomial.X k + MvPolynomial.C c else MvPolynomial.X k := by
  simp [shiftRawRing]

private theorem shiftRawRing_injective (j : ℕ+) :
    Function.Injective (shiftRawRing j 1) := by
  have hinv : (shiftRawRing j (-1)).comp (shiftRawRing j 1) = AlgHom.id ℚ SkewGluing.Lambda := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases h : k = j
    · subst k
      change shiftRawRing j (-1) (shiftRawRing j 1 (MvPolynomial.X j)) = MvPolynomial.X j
      rw [shiftRawRing_X j j 1, ite_eq_left rfl, map_add, shiftRawRing_X j j (-1),
        ite_eq_left rfl, MvPolynomial.algHom_C]
      simp [add_assoc]
    · simp [AlgHom.comp_apply, shiftRawRing_X, h]
  have hleft : Function.LeftInverse (shiftRawRing j (-1)) (shiftRawRing j 1) := by
    intro f
    change ((shiftRawRing j (-1)).comp (shiftRawRing j 1)) f = f
    rw [hinv]; rfl
  exact hleft.injective

private theorem shiftRawRing_of_notMem_vars (j : ℕ+) (f : SkewGluing.Lambda)
    (h : j ∉ f.vars) : shiftRawRing j 1 f = f := by
  change (shiftRawRing j 1).toRingHom f = RingHom.id SkewGluing.Lambda f
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · ext c
    simp [RingHom.comp_apply]
  · intro k hk _
    have hne : k ≠ j := fun e => h (e ▸ hk)
    simp [shiftRawRing_X, hne]

/-- Increase exactly one positive physical complete generator by one. The extension to the
entire fraction field is injective, so no nonzero denominator is specialized to zero. -/
noncomputable def physicalRawShift (j : ℕ+) : PhysicalCoframeField →+* PhysicalCoframeField :=
  IsFractionRing.lift (g := (algebraMap SkewGluing.Lambda PhysicalCoframeField).comp
    (shiftRawRing j 1).toRingHom)
    ((IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField).comp
      (shiftRawRing_injective j))

private theorem physicalRawShift_algebraMap (j : ℕ+) (p : SkewGluing.Lambda) :
    physicalRawShift j (algebraMap SkewGluing.Lambda PhysicalCoframeField p) =
      algebraMap SkewGluing.Lambda PhysicalCoframeField (shiftRawRing j 1 p) := by
  unfold physicalRawShift
  rw [IsFractionRing.lift_algebraMap]; rfl

theorem physicalRawShift_letters (j : ℕ+) (k : ℕ) :
    physicalRawShift j (physicalCoframeLetters k) =
      physicalCoframeLetters k + if k = (j : ℕ) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [show (0 : ℕ) ≠ (j : ℕ) from j.pos.ne]
  · let l : ℕ+ := ⟨k, hk⟩
    have hl : physicalCoframeLetters k =
        algebraMap SkewGluing.Lambda PhysicalCoframeField (MvPolynomial.X l) := by
      exact congrArg (algebraMap SkewGluing.Lambda PhysicalCoframeField) (SkewGluing.hPos_pnat l)
    rw [hl, physicalRawShift_algebraMap, shiftRawRing_X]
    have he : l = j ↔ k = (j : ℕ) :=
      ⟨fun h => congrArg (fun x : ℕ+ => (x : ℕ)) h,
        fun h => PNat.coe_injective (show (l : ℕ) = (j : ℕ) from h)⟩
    by_cases h : l = j
    · rw [ite_eq_left h, ite_eq_left (he.mp h), map_add, MvPolynomial.C_1, map_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mpr h')), add_zero]

private theorem physicalRawShift_ratio (j : ℕ+) (p q : SkewGluing.Lambda)
    (hp : j ∉ p.vars) (hq : j ∉ q.vars) :
    physicalRawShift j
      (algebraMap SkewGluing.Lambda PhysicalCoframeField p /
        algebraMap SkewGluing.Lambda PhysicalCoframeField q) =
      algebraMap SkewGluing.Lambda PhysicalCoframeField p /
        algebraMap SkewGluing.Lambda PhysicalCoframeField q := by
  rw [map_div₀, physicalRawShift_algebraMap, physicalRawShift_algebraMap,
    shiftRawRing_of_notMem_vars j p hp, shiftRawRing_of_notMem_vars j q hq]

/-- The fresh raw ceiling can be chosen jointly for any finite family of physical weights.
Every shift above it fixes every weight as an exact rational function. -/
theorem exists_halfBand_fixed_raw_ceiling {ι : Type*} [Fintype ι]
    (a : ι → PhysicalCoframeField) (N : ℕ) :
    ∃ B : ℕ, N ≤ B ∧ ∀ i (j : ℕ+), B < (j : ℕ) → physicalRawShift j (a i) = a i := by
  obtain ⟨B, hB, ha⟩ := exists_halfBand_raw_ceiling a N
  refine ⟨B, hB, fun i j hj => ?_⟩
  obtain ⟨p, q, _, hEq, hvars⟩ := ha i
  rw [← hEq]
  exact physicalRawShift_ratio j p q
    (fun h => (not_le_of_gt hj) (hvars j (Finset.mem_union_left _ h)))
    (fun h => (not_le_of_gt hj) (hvars j (Finset.mem_union_right _ h)))

/-- The increment under a fresh raw shift extracts the affine coefficient of that raw. -/
noncomputable def physicalRawIncrement (j : ℕ+) (a : PhysicalCoframeField) :
    PhysicalCoframeField :=
  physicalRawShift j a - a

/-- Triangular fresh-coordinate extraction above the paid horizon. The unobserved tail
need not vanish: its lower tops cannot affect any retained raw. -/
theorem weights_eq_zero_of_fresh_streams_above {ι : Type*} [Fintype ι] (cut : ℕ)
    (top : ι → ℕ+) (htop : Function.Injective top)
    (w b : ι → PhysicalCoframeField)
    (hw : ∀ i j, physicalRawShift (top i) (w j) = w j)
    (hlow : ∀ i j, top j < top i → physicalRawIncrement (top i) (b j) = 0)
    (hdiag : ∀ i, physicalRawIncrement (top i) (b i) ≠ 0)
    (hpaid : ∀ i, cut ≤ (top i : ℕ) → physicalRawIncrement (top i) (∑ j, w j * b j) = 0) :
    ∀ i, cut ≤ (top i : ℕ) → w i = 0 := by
  classical
  intro i hiCut
  by_contra hi
  let s := Finset.univ.filter fun j => w j ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image top hs
  have hkn : w k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hone (j : ι) : physicalRawShift (top k) (w j * b j) - w j * b j =
      w j * physicalRawIncrement (top k) (b j) := by
    rw [map_mul, hw, physicalRawIncrement, mul_sub]
  have hiMem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hiMax : (top i : ℕ) ≤ (top k : ℕ) := hmax i hiMem
  have hsum := hpaid k (hiCut.trans hiMax)
  rw [physicalRawIncrement, map_sum, ← Finset.sum_sub_distrib] at hsum
  simp only [hone] at hsum
  have hzero (j : ι) (_ : j ∈ Finset.univ) (hj : j ≠ k) :
      w j * physicalRawIncrement (top k) (b j) = 0 := by
    by_cases hwj : w j = 0
    · rw [hwj, zero_mul]
    · have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjk : top j < top k := lt_of_le_of_ne (hmax j hj') (fun he => hj (htop he))
      rw [hlow k j hjk, mul_zero]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) hzero] at hsum
  exact (mul_ne_zero hkn (hdiag k)) hsum

/-- Triangular extraction when every top raw is in the paid window. -/
theorem weights_eq_zero_of_fresh_streams {ι : Type*} [Fintype ι]
    (top : ι → ℕ+) (htop : Function.Injective top)
    (w b : ι → PhysicalCoframeField)
    (hw : ∀ i j, physicalRawShift (top i) (w j) = w j)
    (hlow : ∀ i j, top j < top i → physicalRawIncrement (top i) (b j) = 0)
    (hdiag : ∀ i, physicalRawIncrement (top i) (b i) ≠ 0)
    (hpaid : ∀ i, physicalRawIncrement (top i) (∑ j, w j * b j) = 0) :
    ∀ i, w i = 0 :=
  fun i => weights_eq_zero_of_fresh_streams_above 0 top htop w b hw hlow hdiag
    (fun j _ => hpaid j) i (Nat.zero_le _)

/-- An actual row cap is affine in a physical letter fresh over its coframe coefficients.
The increment at that letter reads exactly the corresponding coframe coefficient. -/
theorem physicalRawIncrement_capCoeff (j : ℕ+) (m : ℕ) (hj : (j : ℕ) ≤ m)
    (G : Polynomial PhysicalCoframeField)
    (hG : ∀ k ≤ m, physicalRawShift j (G.coeff k) = G.coeff k) :
    physicalRawIncrement j (PowerSeries.coeff m
      (seriesOf physicalCoframeLetters * (G : PowerSeries PhysicalCoframeField))) =
      G.coeff (m - (j : ℕ)) := by
  classical
  rw [physicalRawIncrement, PowerSeries.coeff_mul, map_sum, ← Finset.sum_sub_distrib]
  simp only [seriesOf, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hm : ((j : ℕ), m - (j : ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal m :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  have hterm (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal m) :
      physicalRawShift j (physicalCoframeLetters p.1 * G.coeff p.2) -
        physicalCoframeLetters p.1 * G.coeff p.2 =
      (if p.1 = (j : ℕ) then 1 else 0) * G.coeff p.2 := by
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [map_mul, physicalRawShift_letters, hG _ (by omega)]
    ring
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp
  · intro p hp hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h : p.1 ≠ (j : ℕ) := fun h => hne (Prod.ext h (by omega))
    simp [h]

/-- The native beta board of the normalized cell profile has the original cell span. -/
theorem native_profile_span {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    span (profileBetaDiagram (SkewGluing.cellProfile D).2) = SkewGluing.span D := by
  obtain ⟨t, ht⟩ := hD.exists_translate_cells
  rw [profileBetaDiagram_span]
  conv_rhs => rw [ht, SkewGluing.span_translate]

private theorem cellPhysicalCoframe_coeff_of_span_le {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) {k : ℕ} (hk : SkewGluing.span D ≤ k) :
    (cellPhysicalCoframe D).coeff k = 0 := by
  let B := profileBetaDiagram (SkewGluing.cellProfile D).2
  apply physicalEmbed.injective
  change physicalEmbed ((physicalCoframe B).coeff k) = _
  rw [map_zero, ← Polynomial.coeff_map, physicalCoframe_map]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg := natDegree_coframe_le B
  rw [show span B = SkewGluing.span D from native_profile_span hD] at hdeg
  have hp := span_pos B
  rw [show span B = SkewGluing.span D from native_profile_span hD] at hp
  omega

/-- The actual enlarged right row probes read all paid fine coefficients using one common
freshness ceiling. There is no induction or Schur-class assumption on any enlarged cap. -/
theorem exists_fresh_cell_rowProbe_increments {ι : Type*} [Fintype ι]
    (D : ι → SkewGluing.Diagram) (a : ι → PhysicalCoframeField) (N : ℕ)
    (hD : ∀ i, SkewGluing.IsConnectedSkew (D i)) (hN : ∀ i, SkewGluing.span (D i) = N) :
    ∃ B : ℕ, N ≤ B ∧ ∀ t > B, ∀ k < N, ∀ j : ℕ+, (j : ℕ) = N + t - k →
      physicalRawIncrement j (∑ i, a i * algebraMap SkewGluing.Lambda PhysicalCoframeField
        (SkewGluing.cellSchur (rowProbeProfile (SkewGluing.cellProfile (D i)).2 t).cells)) =
      ∑ i, (a i * cornerOf physicalCoframeLetters
        (profileBetaDiagram (SkewGluing.cellProfile (D i)).2)) * (cellPhysicalCoframe (D i)).coeff k := by
  classical
  let c : ι → PhysicalCoframeField := fun i => a i * cornerOf physicalCoframeLetters
    (profileBetaDiagram (SkewGluing.cellProfile (D i)).2)
  let coeffs : ι ⊕ (ι × Fin N) → PhysicalCoframeField :=
    Sum.elim c (fun ik => (cellPhysicalCoframe (D ik.1)).coeff ik.2)
  obtain ⟨B, hB, hfix⟩ := exists_halfBand_fixed_raw_ceiling coeffs N
  refine ⟨B, hB, fun t ht k hk j hj => ?_⟩
  have hB' : B < (j : ℕ) := by omega
  have cap (i : ι) :
      a i * algebraMap SkewGluing.Lambda PhysicalCoframeField
        (SkewGluing.cellSchur (rowProbeProfile (SkewGluing.cellProfile (D i)).2 t).cells) =
      c i * PowerSeries.coeff (N + t) (seriesOf physicalCoframeLetters *
        (cellPhysicalCoframe (D i) : PowerSeries PhysicalCoframeField)) := by
    let P := (SkewGluing.cellProfile (D i)).2
    have hsp : SkewGluing.span P.cells = N := by
      rw [← profileBetaDiagram_span, native_profile_span (hD i), hN]
    have hcf : cellPhysicalCoframe P.cells = cellPhysicalCoframe (D i) := by
      exact cellPhysicalCoframe_cells P
    rw [cellSchur_rowProbeProfile, hsp, hcf, ← mul_assoc]
  simp_rw [cap]
  rw [physicalRawIncrement, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : physicalRawShift j (c i) = c i := hfix (.inl i) j hB'
  have hg (l : ℕ) (_ : l ≤ N + t) :
      physicalRawShift j ((cellPhysicalCoframe (D i)).coeff l) =
        (cellPhysicalCoframe (D i)).coeff l := by
    by_cases hl : l < N
    · exact hfix (.inr (i, ⟨l, hl⟩)) j hB'
    · rw [cellPhysicalCoframe_coeff_of_span_le (hD i) (by rw [hN]; omega), map_zero]
  rw [map_mul, hc, ← mul_sub]
  change c i * physicalRawIncrement j _ = c i * _
  rw [physicalRawIncrement_capCoeff j (N + t) (by omega) _ hg,
    show N + t - (j : ℕ) = k by omega]

/-- Genuine fresh row extraction recovers an entire polynomial from its every-length cap
values, with no classification hypothesis on the long probes. -/
theorem eq_of_all_rowCap_coeff_eq (P Q : Polynomial PhysicalCoframeField) (N : ℕ)
    (h : ∀ t > 0,
      PowerSeries.coeff (N + t) (seriesOf physicalCoframeLetters *
        (P : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff (N + t) (seriesOf physicalCoframeLetters *
        (Q : PowerSeries PhysicalCoframeField))) : P = Q := by
  let d := max P.natDegree Q.natDegree
  let a : Bool × Fin (d + 1) → PhysicalCoframeField :=
    fun x => (if x.1 then P else Q).coeff x.2
  obtain ⟨B, _, hfix⟩ := exists_halfBand_fixed_raw_ceiling a N
  have hP (l : ℕ+) (hl : B < (l : ℕ)) (j : ℕ) :
      physicalRawShift l (P.coeff j) = P.coeff j := by
    by_cases hj : j < d + 1
    · exact hfix (true, ⟨j, hj⟩) l hl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_max_left P.natDegree Q.natDegree) (by omega)), map_zero]
  have hQ (l : ℕ+) (hl : B < (l : ℕ)) (j : ℕ) :
      physicalRawShift l (Q.coeff j) = Q.coeff j := by
    by_cases hj : j < d + 1
    · exact hfix (false, ⟨j, hj⟩) l hl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_max_right P.natDegree Q.natDegree) (by omega)), map_zero]
  ext k
  let t := B + k + 1
  let l : ℕ+ := ⟨N + t - k, by dsimp [t]; omega⟩
  have hl : B < (l : ℕ) := by dsimp [l, t]; omega
  have hs : (l : ℕ) ≤ N + t := by dsimp [l]; omega
  have hz : N + t - (l : ℕ) = k := by dsimp [l, t]; omega
  have he := congrArg (physicalRawIncrement l) (h t (by dsimp [t]; omega))
  rw [physicalRawIncrement_capCoeff l _ hs P (fun j _ => hP l hl j),
    physicalRawIncrement_capCoeff l _ hs Q (fun j _ => hQ l hl j), hz] at he
  exact he

end FreshRaw

section MarkedDescent

/-- The unchanged marked composition map on the complete physical fraction field.
The embedding is faithful for every legal attachment, not only for one of the Hall probes. -/
noncomputable def halfBandCoarseMap {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    PhysicalCoframeField →+* PhysicalCoframeField :=
  IsFractionRing.lift (g := (algebraMap SkewGluing.Lambda PhysicalCoframeField).comp
    (SkewMarkedFactor.compositionMap η).toRingHom)
    ((IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField).comp
      (SkewRibbonPeriod.compositionMap_injective hη))

theorem halfBandCoarseMap_algebraMap {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (p : SkewGluing.Lambda) :
    halfBandCoarseMap hη (algebraMap SkewGluing.Lambda PhysicalCoframeField p) =
      algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewMarkedFactor.compositionMap η p) := by
  rw [halfBandCoarseMap, IsFractionRing.lift_algebraMap]
  rfl

/-- The marked area law gives genuinely smaller factors on every proper chart, including all
supplements and both empty-edge readings. This is occupied area, not a span estimate. -/
theorem halfBand_proper_factor_areas {χ : SkewGluing.Chart} (hχ : χ.IsProperLegal) :
    χ.D.card < χ.parent.card ∧ χ.ω.E.card < χ.parent.card := by
  obtain ⟨hD, hD₂, hE₂, hη⟩ := hχ
  have hA := SkewMarkedFactor.readout_compose_area hη.readoutLegal hD
  have hE := SkewMarkedFactor.readout_inner_area hη.readoutLegal
  have hτ : 0 < χ.ω.period.toNat := by have := hη.period_pos; omega
  have hr : 1 ≤ SkewGluing.numRows χ.D :=
    Finset.card_pos.mpr (hD.2.1.image Prod.fst)
  have hc : 1 ≤ SkewGluing.numCols χ.D := by
    rw [SkewGluing.numCols_eq_card_image_snd]
    exact Finset.card_pos.mpr (hD.2.1.image Prod.snd)
  have hs : 1 ≤ SkewGluing.span χ.D :=
    Finset.card_pos.mpr (hD.2.1.image SkewGluing.content)
  have hrow := Nat.mul_le_mul_left χ.ω.W.card hr
  have hcol := Nat.mul_le_mul_left (SkewGluing.Plan.hatMarkFin χ.ω).card hc
  have hmid := Nat.mul_le_mul_left (SkewGluing.Plan.hatMiddleFin χ.ω).card hs
  simp only [mul_one] at hrow hcol hmid
  have hprod := Nat.mul_le_mul_left χ.ω.period.toNat hD₂
  rw [mul_two] at hprod
  change χ.D.card < (χ.ω.compose χ.D).card ∧ χ.ω.E.card < (χ.ω.compose χ.D).card
  refine ⟨?_, by omega⟩
  by_cases hτ₂ : 2 ≤ χ.ω.period.toNat
  · have hh := Nat.mul_le_mul_right χ.D.card hτ₂
    rw [two_mul] at hh
    omega
  · have he : χ.ω.period.toNat = 1 := by omega
    rw [he, one_mul] at hA
    rw [he] at hE
    omega


/-- A finite independent family of coefficient columns remains independent after any
field embedding, even for relation coefficients from the entire larger field. -/
theorem linearIndependent_field_map {K L ι A : Type*} [Field K] [Field L]
    [Fintype ι] [Fintype A] (f : K →+* L) {v : ι → A → K}
    (h : LinearIndependent K v) :
    LinearIndependent L (fun i a => f (v i a)) := by
  classical
  let M : Matrix A ι K := Matrix.of fun a i => v i a
  have hcols : LinearIndependent K M.col := h
  have hi := Matrix.mulVec_injective_iff.mpr hcols
  obtain ⟨T, hT⟩ := M.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let R := LinearMap.toMatrix' T
  have hRM : R * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' T)).comp M.toLin' = LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hT
  have h1 : ((1 : Matrix ι ι K).map f) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap : R.map f * M.map f = 1 := by
    have hm := congrArg (fun U : Matrix ι ι K => U.map f) hRM
    rwa [Matrix.map_mul, h1] at hm
  change LinearIndependent L (M.map f).col
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  have hh := congrArg (R.map f).mulVec he
  simpa only [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec] using hh

private noncomputable def rowAffineCohMap (s : SkewGluing.RowShift) : CohField →+* CohField :=
  IsFractionRing.lift (g := (algebraMap CohRing CohField).comp (SkewGluing.rowSubst s).toRingHom)
    ((IsFractionRing.injective CohRing CohField).comp (SkewGluing.rowSubst_injective s))

private theorem rowAffineCohMap_letters (s : SkewGluing.RowShift) (k : ℕ) :
    rowAffineCohMap s (cohLetters k) = cohLetters (s.q * k + s.w) := by
  unfold rowAffineCohMap cohLetters
  rw [IsFractionRing.lift_algebraMap]
  change (algebraMap CohRing CohField) (SkewGluing.rowSubst s (MvPolynomial.X k)) = _
  rw [SkewGluing.rowSubst, MvPolynomial.rename_X]

private theorem rowAffineCohMap_letterOf (s : SkewGluing.RowShift) (x : ℤ) :
    rowAffineCohMap s (letterOf cohLetters x) =
      letterOf cohLetters ((s.q : ℤ) * x + s.w) := by
  have hw : (s.w : ℤ) < s.q := by exact_mod_cast s.w_lt_q
  have hq : (0 : ℤ) < s.q := s.q_pos
  by_cases hx : x < 0
  · have hmul := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hq.le
    rw [mul_neg, mul_one] at hmul
    rw [letterOf_of_neg _ hx, letterOf_of_neg _ (by omega), map_zero]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hx)
    rw [show (s.q : ℤ) * (k : ℤ) + s.w = ((s.q * k + s.w : ℕ) : ℤ) by push_cast; ring,
      letterOf_natCast, letterOf_natCast, rowAffineCohMap_letters]

private theorem coframeVec_liftProfile {r : ℕ} (s : SkewGluing.RowShift) (P : SkewGluing.Profile r) :
    coframeVec (profileBetaDiagram (P.lift s)) =
      fun j => rowAffineCohMap s (coframeVec (profileBetaDiagram P) j) := by
  let f := rowAffineCohMap s
  let u : ℕ → CohField := fun k => f (cohLetters k)
  have hm : properMatrixOf cohLetters (profileBetaDiagram (P.lift s)) =
      properMatrixOf u (profileBetaDiagram P) := by
    ext i j
    change letterOf cohLetters ((P.lift s).xi i.succ - (P.lift s).zeta j.castSucc) =
      letterOf u (P.xi i.succ - P.zeta j.castSucc)
    rw [P.xi_lift, P.zeta_lift, show (s.q : ℤ) * P.xi i.succ + s.w -
        (s.q : ℤ) * P.zeta j.castSucc =
          (s.q : ℤ) * (P.xi i.succ - P.zeta j.castSucc) + s.w by ring,
      ← rowAffineCohMap_letterOf]
    exact (SkewCoframeRigidity.Unshifted.letterOf_map f _ _).symm
  have ht : topVecOf cohLetters (profileBetaDiagram (P.lift s)) =
      topVecOf u (profileBetaDiagram P) := by
    funext i
    change letterOf cohLetters ((P.lift s).xi i.succ - (P.lift s).zeta (Fin.last r)) =
      letterOf u (P.xi i.succ - P.zeta (Fin.last r))
    rw [P.xi_lift, P.zeta_lift, show (s.q : ℤ) * P.xi i.succ + s.w -
        (s.q : ℤ) * P.zeta (Fin.last r) =
          (s.q : ℤ) * (P.xi i.succ - P.zeta (Fin.last r)) + s.w by ring,
      ← rowAffineCohMap_letterOf]
    exact (SkewCoframeRigidity.Unshifted.letterOf_map f _ _).symm
  have he : coframeVecOf cohLetters (profileBetaDiagram (P.lift s)) =
      coframeVecOf u (profileBetaDiagram P) := by
    unfold coframeVecOf
    rw [hm, ht]
  exact he.trans (SkewCoframeRigidity.Unshifted.coframeVecOf_map f cohLetters _)

private theorem colPos_liftProfile {r : ℕ} (s : SkewGluing.RowShift) (P : SkewGluing.Profile r)
    (j : Fin r) :
    colPos (profileBetaDiagram (P.lift s)) j = s.q * colPos (profileBetaDiagram P) j := by
  have h₁ := colPos_cast (profileBetaDiagram (P.lift s)) j
  have h₂ := colPos_cast (profileBetaDiagram P) j
  change (colPos (profileBetaDiagram (P.lift s)) j : ℤ) =
    (P.lift s).zeta j.castSucc - (P.lift s).zeta (Fin.last r) at h₁
  change (colPos (profileBetaDiagram P) j : ℤ) = P.zeta j.castSucc - P.zeta (Fin.last r) at h₂
  have h : (colPos (profileBetaDiagram (P.lift s)) j : ℤ) =
      (s.q : ℤ) * colPos (profileBetaDiagram P) j := by
    rw [h₁, h₂, P.zeta_lift, P.zeta_lift]
    ring
  exact_mod_cast h

private theorem coframe_coeff_liftProfile {r : ℕ} (s : SkewGluing.RowShift)
    (P : SkewGluing.Profile r) (k : ℕ) :
    (coframe (profileBetaDiagram (P.lift s))).coeff (s.q * k) =
      rowAffineCohMap s ((coframe (profileBetaDiagram P)).coeff k) := by
  change (uniPoly (coframeVec (profileBetaDiagram (P.lift s)))
    (colPos (profileBetaDiagram (P.lift s)))).coeff (s.q * k) =
      rowAffineCohMap s ((uniPoly (coframeVec (profileBetaDiagram P))
        (colPos (profileBetaDiagram P))).coeff k)
  rw [uniPoly_coeff, uniPoly_coeff, map_add, map_sum]
  have hq : 0 < s.q := by have := s.two_le_q; omega
  congr 1
  · by_cases hk : k = 0 <;> simp [hk, hq.ne']
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [colPos_liftProfile, coframeVec_liftProfile]
    by_cases hj : colPos (profileBetaDiagram P) j = k
    · simp [hj]
    · have hn : s.q * colPos (profileBetaDiagram P) j ≠ s.q * k :=
        fun he => hj (Nat.eq_of_mul_eq_mul_left hq he)
      simp [hj, hn]

/-- The row-mark branch transports each coarse coframe coefficient to the precise
fine position `q k`. The substitution is made on all native entries, including raws zero
before the affine shift; it never replaces a positive-width unit by one. -/
private theorem cellCoframe_liftCells_coeff (s : SkewGluing.RowShift) (D : SkewGluing.Diagram)
    (k : ℕ) :
    physicalEmbed ((cellPhysicalCoframe (SkewGluing.liftCells s D)).coeff (s.q * k)) =
      rowAffineCohMap s (physicalEmbed ((cellPhysicalCoframe D).coeff k)) := by
  unfold cellPhysicalCoframe
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, physicalCoframe_map, physicalCoframe_map,
    SkewGluing.cellProfile_liftCells s D]
  exact coframe_coeff_liftProfile s (SkewGluing.cellProfile D).2 k

private theorem span_rowMark_parent {χ : SkewGluing.Chart} (s : SkewGluing.RowShift)
    (hD : SkewGluing.IsConnectedSkew χ.D) (hm : χ.ω = SkewGluing.rowMark s) :
    SkewGluing.span χ.parent = s.q * SkewGluing.span χ.D + s.w := by
  have h := SkewGluing.MarkedInner.span_compose hD (SkewGluing.rowMark_isLegal s)
  rw [SkewGluing.rowMark_period, SkewGluing.rowMark_width, ← hm] at h
  change (SkewGluing.span χ.parent : ℤ) = (SkewGluing.span χ.D : ℤ) * (s.q : ℤ) + s.w at h
  have h' : SkewGluing.span χ.parent = SkewGluing.span χ.D * s.q + s.w := by exact_mod_cast h
  rw [h', mul_comm (SkewGluing.span χ.D)]

set_option maxHeartbeats 750000 in
/-- The actual strict-area rank induction step for a row-mark class. The hypothesis is the
rank conclusion only at strictly smaller actual FULL classes; the fine class is never sent
to the induction hypothesis. Both orientations use the same native affine coordinates. -/
theorem cellHalfBand_rank_of_row_chart {n : ℕ} (s : SkewGluing.RowShift)
    {χ : SkewGluing.Chart} (hχ : χ.IsProperLegal) (hm : χ.ω = SkewGluing.rowMark s)
    (hn : χ.parent.card < n + 1)
    {ι : Type*} [Fintype ι] (D : ι → SkewGluing.Diagram)
    (hD : ∀ i, SkewGluing.IsConnectedSkew (D i))
    (hFULL : ∀ i, SkewGluing.cellSchur χ.parent = SkewGluing.cellSchur (D i))
    (hliteral : Function.Injective (SkewGluing.cellProfile ∘ D))
    (hind : ∀ O : ι → SkewGluing.Diagram,
      (∀ i, SkewGluing.IsConnectedSkew (O i)) →
      (∀ i, SkewGluing.cellSchur χ.D = SkewGluing.cellSchur (O i)) →
      (∀ i, (O i).card < χ.parent.card ∧ (O i).card < n + 1) →
      Function.Injective (SkewGluing.cellProfile ∘ O) →
      LinearIndependent PhysicalCoframeField
        (fun i => cellHalfBand (SkewGluing.span χ.D) (O i))) :
    LinearIndependent PhysicalCoframeField
      (fun i => cellHalfBand (SkewGluing.span χ.parent) (D i)) := by
  classical
  have hsmall := (halfBand_proper_factor_areas hχ).1
  have houter : SkewGluing.IsConnectedSkew χ.D := hχ.1
  have hBase : SkewGluing.cellSchur χ.parent = SkewGluing.cellSchur (SkewGluing.liftCells s χ.D) := by
    obtain ⟨t, ht⟩ := SkewGluing.rowMark_compose_eq_liftCells s houter
    change SkewGluing.cellSchur (χ.ω.compose χ.D) = _
    rw [hm, ht, SkewGluing.cellSchur_translate]
  have hex (i : ι) : ∃ O : SkewGluing.Diagram, SkewGluing.IsConnectedSkew O ∧
      SkewGluing.cellSchur O = SkewGluing.cellSchur χ.D ∧
      ∃ t, D i = SkewGluing.translate t (SkewGluing.liftCells s O) :=
    SkewGluing.exists_liftCells_of_cellSchur_eq s houter (hD i) ((hFULL i).symm.trans hBase)
  choose O hO hS t hT using hex
  have hprofiles (i : ι) : SkewGluing.cellProfile (D i) =
      SkewGluing.cellProfile (SkewGluing.liftCells s (O i)) := by
    rw [hT i, SkewGluing.cellProfile_translate (SkewGluing.isConnectedSkew_liftCells s (O i)) (t i)]
  have hOinj : Function.Injective (SkewGluing.cellProfile ∘ O) := by
    intro i j he
    change SkewGluing.cellProfile (O i) = SkewGluing.cellProfile (O j) at he
    apply hliteral
    change SkewGluing.cellProfile (D i) = SkewGluing.cellProfile (D j)
    rw [hprofiles i, hprofiles j, SkewGluing.cellProfile_liftCells s (O i),
      SkewGluing.cellProfile_liftCells s (O j), he]
  have hArea (i : ι) : (O i).card < χ.parent.card ∧ (O i).card < n + 1 := by
    rw [card_eq_of_cellSchur_eq (hO i) houter (hS i)]
    exact ⟨hsmall, hsmall.trans hn⟩
  let f := (rowAffineCohMap s).comp physicalEmbed
  have hcoarse := linearIndependent_field_map f (hind O hO (fun i => (hS i).symm) hArea hOinj)
  have hs : SkewGluing.span χ.parent = s.q * SkewGluing.span χ.D + s.w :=
    span_rowMark_parent s houter hm
  have hq : 0 < s.q := by have := s.two_le_q; omega
  let b : Fin (halfBandLength (SkewGluing.span χ.D)) →
      Fin (halfBandLength (SkewGluing.span χ.parent)) :=
    fun k => ⟨s.q * k.val, by
      rw [hs, mul_comm s.q (SkewGluing.span χ.D), mul_comm s.q k.val]
      exact halfBand_probe_deficit_self hq k.isLt⟩
  have hcoeff (i : ι) (k : Fin (halfBandLength (SkewGluing.span χ.D))) :
      physicalEmbed (cellHalfBand (SkewGluing.span χ.parent) (D i) (b k)) =
        f (cellHalfBand (SkewGluing.span χ.D) (O i) k) := by
    change physicalEmbed ((cellPhysicalCoframe (D i)).coeff (s.q * k.val)) =
      rowAffineCohMap s (physicalEmbed ((cellPhysicalCoframe (O i)).coeff k.val))
    rw [hT i, cellPhysicalCoframe_translate (SkewGluing.isConnectedSkew_liftCells s (O i)) (t i)]
    exact cellCoframe_liftCells_coeff s (O i) k.val
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  apply physicalEmbed.injective
  rw [map_zero]
  apply Fintype.linearIndependent_iff.mp hcoarse (fun j => physicalEmbed (c j)) _ i
  funext k
  have h := congrFun hc (b k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hh := congrArg physicalEmbed h
  simpa only [map_sum, map_mul, map_zero, hcoeff] using hh

/-- Strong area induction for any universe whose lower FULL classes are covered by rotation
orbits and actual proper row charts. The coverage premise is geometric, not a rank premise. -/
theorem cellHalfBand_rank_of_row_orbit_coverage {n : ℕ}
    (hcover : ∀ F : SkewGluing.Diagram, SkewGluing.IsConnectedSkew F → F.card < n + 1 →
      (∀ H : SkewGluing.Diagram, SkewGluing.IsConnectedSkew H →
        SkewGluing.cellSchur F = SkewGluing.cellSchur H → SkewGluing.RotationMates F H) ∨
      ∃ s : SkewGluing.RowShift, ∃ χ : SkewGluing.Chart,
        χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.ω = SkewGluing.rowMark s)
    {ι : Type*} [Fintype ι] :
    ∀ F : SkewGluing.Diagram, SkewGluing.IsConnectedSkew F → F.card < n + 1 →
      ∀ D : ι → SkewGluing.Diagram, (∀ i, SkewGluing.IsConnectedSkew (D i)) →
        (∀ i, SkewGluing.cellSchur F = SkewGluing.cellSchur (D i)) →
        Function.Injective (SkewGluing.cellProfile ∘ D) →
        LinearIndependent PhysicalCoframeField
          (fun i => cellHalfBand (SkewGluing.span F) (D i)) := by
  have step : ∀ w : ℕ, ∀ F : SkewGluing.Diagram, F.card = w →
      SkewGluing.IsConnectedSkew F → F.card < n + 1 →
      ∀ D : ι → SkewGluing.Diagram, (∀ i, SkewGluing.IsConnectedSkew (D i)) →
        (∀ i, SkewGluing.cellSchur F = SkewGluing.cellSchur (D i)) →
        Function.Injective (SkewGluing.cellProfile ∘ D) →
        LinearIndependent PhysicalCoframeField
          (fun i => cellHalfBand (SkewGluing.span F) (D i)) := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro F hcard hF hbelow D hD hFull hdistinct
      rcases hcover F hF hbelow with hOrbit | ⟨s, χ, hχ, ⟨v, hv⟩, hm⟩
      · exact cellHalfBand_linearIndependent_of_rotation_class hF D
          (fun i => hOrbit (D i) (hD i) (hFull i)) hdistinct
      · have ha : χ.parent.card = w := by
          rw [hv, SkewGluing.card_translate] at hcard
          exact hcard
        have hb : χ.parent.card < n + 1 := by omega
        have hS : ∀ i, SkewGluing.cellSchur χ.parent = SkewGluing.cellSchur (D i) := by
          intro i
          have e := hFull i
          rw [hv, SkewGluing.cellSchur_translate] at e
          exact e
        rw [hv, SkewGluing.span_translate]
        refine cellHalfBand_rank_of_row_chart s hχ hm hb D hD hS hdistinct ?_
        intro O hO hOwhole hsmall hinj
        have hi : χ.D.card < w := by rw [← ha]; exact (halfBand_proper_factor_areas hχ).1
        exact ih χ.D.card hi χ.D rfl hχ.1 (hi.trans (hcard ▸ hbelow)) O hO hOwhole hinj
  exact fun F => step F.card F rfl

end MarkedDescent

section NativeCuts

private abbrev LowColumns {r : ℕ} (D : BetaDiagram (r + 1)) (q : ℕ) :=
  {i : Fin r // colPos D i < q}

private theorem nativeCut_entry_zero {r q : ℕ} (D : BetaDiagram (r + 1))
    (hcut : ∀ i, rowPos D i < q ↔ colPos D i < q)
    {i j : Fin r} (hi : colPos D i < q) (hj : ¬ colPos D j < q) :
    properMatrixOf cohLetters D i j = 0 := by
  change letterOf cohLetters (D.row i.succ - D.col j.castSucc) = 0
  rw [← rowPos_sub_colPos D i j]
  exact letterOf_of_neg _ (by have := (hcut i).2 hi; omega)

private theorem nativeCut_det_ne_zero {r q : ℕ} (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (hcut : ∀ i, rowPos D i < q ↔ colPos D i < q) :
    ((properMatrixOf cohLetters D).submatrix
      (Subtype.val : LowColumns D q → Fin r) Subtype.val).det ≠ 0 := by
  classical
  let T := properMatrixOf cohLetters D
  let e := Equiv.sumCompl (fun i : Fin r => colPos D i < q)
  let p := (Subtype.val : LowColumns D q → Fin r)
  let p' := (Subtype.val : {i : Fin r // ¬ colPos D i < q} → Fin r)
  have hsplit : T.submatrix e e =
      Matrix.fromBlocks (T.submatrix p p) 0 (T.submatrix p' p) (T.submatrix p' p') := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact nativeCut_entry_zero D hcut i.2 j.2
    · rfl
    · rfl
  have hd := Matrix.det_submatrix_equiv_self e T
  rw [hsplit, Matrix.det_fromBlocks_zero₁₂] at hd
  intro hz
  exact properDet_cohLetters_ne_zero hD (hd.symm.trans (by rw [hz, zero_mul]))

private theorem nativeCut_row {r q : ℕ} (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (hcut : ∀ i, rowPos D i < q ↔ colPos D i < q) (i : LowColumns D q) :
    ∑ j : LowColumns D q,
      letterOf cohLetters ((rowPos D i.1 : ℤ) - colPos D j.1) * coframeVec D j.1 =
      -cohLetters (rowPos D i.1) := by
  classical
  let f : Fin r → CohField := fun j => properMatrixOf cohLetters D i.1 j * coframeVec D j
  have hsolve := congrFun
    (properMatrix_mulVec_coframeVecOf cohLetters D (properDet_cohLetters_ne_zero hD)) i.1
  change (∑ j, f j) = -topVecOf cohLetters D i.1 at hsolve
  have htop : topVecOf cohLetters D i.1 = cohLetters (rowPos D i.1) := by
    change letterOf cohLetters (D.row i.1.succ - D.col (Fin.last r)) = _
    rw [← rowPos_cast D i.1, letterOf_natCast]
  rw [htop] at hsolve
  calc
    _ = ∑ j : LowColumns D q, f j.1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rowPos_sub_colPos D i.1 j.1]
      rfl
    _ = ∑ j : Fin r, f j := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin r => colPos D j < q)
        (fun j => by simp) f]
      apply Finset.sum_filter_of_ne
      intro j _ hj
      by_contra hn
      exact hj (by simp only [f, nativeCut_entry_zero D hcut i.2 hn, zero_mul])
    _ = _ := hsolve

private theorem exists_equiv_of_range_eq {I J A : Type*} {f : I → A} {g : J → A}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  classical
  have hex (i : I) : ∃ j, g j = f i :=
    Set.mem_range.mp (h ▸ Set.mem_range_self i)
  choose e he using hex
  have hinj : Function.Injective e := fun i j h => hf ((he i).symm.trans (h ▸ he j))
  have hsurj (j : J) : ∃ i, e i = j := by
    obtain ⟨i, hi⟩ := Set.mem_range.mp (h.symm ▸ Set.mem_range_self j)
    exact ⟨i, hg ((he i).trans hi)⟩
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

/-- A simultaneous square cut preserves the coframe coefficients below the cut. -/
theorem coframe_eq_at_of_nativeCut {r s q : ℕ} {D : BetaDiagram (r + 1)}
    {E : BetaDiagram (s + 1)} (hD : D.Connected) (hE : E.Connected)
    (hcutD : ∀ i, rowPos D i < q ↔ colPos D i < q)
    (hcutE : ∀ i, rowPos E i < q ↔ colPos E i < q)
    (hcol : ∀ k < q, k ∈ colSet D ↔ k ∈ colSet E)
    (hrow : ∀ k < q, k ∈ rowSet D ↔ k ∈ rowSet E)
    {k : ℕ} (hk : k < q) : (coframe D).coeff k = (coframe E).coeff k := by
  classical
  have ranges {a b : ℕ} {f : Fin a → ℕ} {g : Fin b → ℕ}
      {u : Fin a → Prop} {v : Fin b → Prop}
      (hu : ∀ i, u i ↔ f i < q) (hv : ∀ i, v i ↔ g i < q)
      (h : ∀ k < q, (k ∈ Finset.univ.image f ↔ k ∈ Finset.univ.image g)) :
      Set.range (fun i : {i // u i} => f i.1) = Set.range (fun i : {i // v i} => g i.1) := by
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        ((h _ ((hu i).1 hi)).1 (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      exact ⟨⟨j, (hv j).2 (hj.symm ▸ (hu i).1 hi)⟩, hj⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        ((h _ ((hv j).1 hj)).2 (Finset.mem_image_of_mem g (Finset.mem_univ j)))
      exact ⟨⟨i, (hu i).2 (hi.symm ▸ (hv j).1 hj)⟩, hi⟩
  obtain ⟨ec, hc⟩ := exists_equiv_of_range_eq
    ((colPos_injective D).comp Subtype.val_injective)
    ((colPos_injective E).comp Subtype.val_injective)
    (ranges (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcol)
  obtain ⟨er, hr⟩ := exists_equiv_of_range_eq
    ((rowPos_injective D).comp Subtype.val_injective)
    ((rowPos_injective E).comp Subtype.val_injective)
    (ranges (fun i => (hcutD i).symm) (fun i => (hcutE i).symm) hrow)
  let T : Matrix (LowColumns D q) (LowColumns D q) CohField :=
    (properMatrixOf cohLetters D).submatrix Subtype.val Subtype.val
  let a : LowColumns D q → CohField := fun j => coframeVec D j.1
  let b : LowColumns D q → CohField := fun j => coframeVec E (ec j).1
  have h : T.mulVec a = T.mulVec b := by
    funext i
    have hd := nativeCut_row D hD hcutD i
    have he := nativeCut_row E hE hcutE (er i)
    rw [← ec.sum_comp] at he
    simp only [Function.comp_apply] at hc hr
    simp only [hc, hr] at he
    simp only [T, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, properMatrixOf,
      Matrix.of_apply, ← rowPos_sub_colPos, a, b]
    exact hd.trans he.symm
  have hab : a = b := by
    have h' := congrArg (fun x => T⁻¹.mulVec x) h
    simpa only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr (nativeCut_det_ne_zero D hD hcutD)),
      Matrix.one_mulVec] using h'
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [coframe_coeff_zero, coframe_coeff_zero]
  by_cases hm : k ∈ colSet D
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    let u : LowColumns D q := ⟨j, hk⟩
    calc
      (coframe D).coeff (colPos D j) = a u := coframe_coeff_colPos D j
      _ = b u := congrFun hab u
      _ = (coframe E).coeff (colPos E (ec u).1) := (coframe_coeff_colPos E _).symm
      _ = (coframe E).coeff (colPos D j) := congrArg (coframe E).coeff (hc u)
  · have hm' : k ∉ colSet E := fun he => hm ((hcol k hk).2 he)
    have hd : (coframe D).coeff k = 0 := not_ne_iff.mp
      (fun hn => hm ((coframe_coeff_ne_zero_iff hD hpos).1 hn))
    have he : (coframe E).coeff k = 0 := not_ne_iff.mp
      (fun hn => hm' ((coframe_coeff_ne_zero_iff hE hpos).1 hn))
    rw [hd, he]

/-- A simultaneous square cut preserves the physical coframe below the cut. -/
theorem physical_coframe_eq_at_of_nativeCut {r s q : ℕ} {D : BetaDiagram (r + 1)}
    {E : BetaDiagram (s + 1)} (hD : D.Connected) (hE : E.Connected)
    (hcutD : ∀ i, rowPos D i < q ↔ colPos D i < q)
    (hcutE : ∀ i, rowPos E i < q ↔ colPos E i < q)
    (hcol : ∀ k < q, k ∈ colSet D ↔ k ∈ colSet E)
    (hrow : ∀ k < q, k ∈ rowSet D ↔ k ∈ rowSet E)
    {k : ℕ} (hk : k < q) : (physicalCoframe D).coeff k = (physicalCoframe E).coeff k := by
  apply physicalEmbed.injective
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, physicalCoframe_map, physicalCoframe_map]
  exact coframe_eq_at_of_nativeCut hD hE hcutD hcutE hcol hrow hk

end NativeCuts

section MarkedRowWindows

/-- The actual composition of the fixed mark with a horizontal row of `K` cells. -/
abbrev markedRowCells (η : SkewGluing.MarkedInner) (K : ℕ) : SkewGluing.Diagram :=
  η.compose (SkewGluing.rowCells 0 K)

private theorem markedRowCells_connected {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {K : ℕ} (hK : 0 < K) : SkewGluing.IsConnectedSkew (markedRowCells η K) :=
  hη.isConnectedSkew_compose (SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hK))

/-- The complete span, including the final partial period, of a positive marked row. -/
theorem markedRowCells_span {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {K : ℕ} (hK : 0 < K) :
    SkewGluing.span (markedRowCells η K) = K * η.period.toNat + η.width := by
  have hrow := SkewGluing.isConnectedSkew_rowCells
    (s := 0) (e := (K : ℤ)) (by exact_mod_cast hK)
  have h := SkewGluing.MarkedInner.span_compose hrow hη
  have hp := Int.toNat_of_nonneg hη.period_pos.le
  rw [SkewMarkedFactor.span_rowCells', ← hp] at h
  exact_mod_cast h

set_option maxHeartbeats 900000 in
private theorem markedRowCells_nativeCut {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {K : ℕ} (hK : 0 < K) :
    let P := (SkewGluing.cellProfile (markedRowCells η K)).2
    let B := profileBetaDiagram P
    ∀ i, rowPos B i < η.period.toNat ↔ colPos B i < η.period.toNat := by
  intro P B i
  have hspan := markedRowCells_span hη hK
  have hle : η.period.toNat ≤ SkewGluing.span (markedRowCells η K) := by
    rw [hspan]
    have := Nat.mul_le_mul_right η.period.toNat (show 1 ≤ K by omega)
    rw [one_mul] at this
    omega
  have hx : (SkewGluing.span (markedRowCells η K) : ℤ) = P.xi 0 :=
    SkewRibbonPeriod.span_eq_xi_zero (markedRowCells_connected hη hK)
  have hd := Int.toNat_of_nonneg hη.period_pos.le
  have hc : η.period - 1 < P.xi 0 := by omega
  have hcut := SkewRibbonPeriod.cut_of_height_one P (c := η.period - 1) (by omega) hc
    (SkewRibbonPeriod.row_probe_heights hη hq hK).1 i
  have hX := rowPos_cast B i
  have hY := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hX
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hY
  rw [P.zeta_last, sub_zero] at hX hY
  omega

private theorem native_rowSet_of_betaX {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    {k : ℕ} (hk : k < SkewGluing.span D) :
    k ∈ rowSet (profileBetaDiagram (SkewGluing.cellProfile D).2) ↔
      (k : ℤ) ∈ SkewRibbonPeriod.betaX D := by
  let P := (SkewGluing.cellProfile D).2
  let B := profileBetaDiagram P
  have hnorm : B.col (Fin.last _) = 0 := P.zeta_last
  have he : ((k : ℤ) ∈ SkewRibbonPeriod.betaX D) = ((k : ℤ) ∈ Set.range B.row) := by
    apply propext
    change (k : ℤ) ∈ Finset.univ.image P.xi ↔ (k : ℤ) ∈ Set.range P.xi
    simp [Finset.mem_image, Set.mem_range]
  rw [he, mem_range_row B hnorm, native_profile_span hD]
  have hne : (k : ℤ) ≠ (SkewGluing.span D : ℤ) := by omega
  change k ∈ rowSet B ↔ _
  simp [hne]

private theorem native_colSet_of_betaY {D : SkewGluing.Diagram} {k : ℕ} (hk : 0 < k) :
    k ∈ colSet (profileBetaDiagram (SkewGluing.cellProfile D).2) ↔
      (k : ℤ) ∈ SkewRibbonPeriod.betaY D := by
  let P := (SkewGluing.cellProfile D).2
  let B := profileBetaDiagram P
  have hnorm : B.col (Fin.last _) = 0 := P.zeta_last
  have he : ((k : ℤ) ∈ SkewRibbonPeriod.betaY D) = ((k : ℤ) ∈ Set.range B.col) := by
    apply propext
    change (k : ℤ) ∈ Finset.univ.image P.zeta ↔ (k : ℤ) ∈ Set.range P.zeta
    simp [Finset.mem_image, Set.mem_range]
  rw [he, mem_range_col B hnorm]
  change k ∈ colSet B ↔ _
  simp [hk.ne']

private theorem rowCells_one : SkewGluing.rowCells 0 1 = {(0, 0)} := by
  ext ⟨a, b⟩
  rw [SkewGluing.mem_rowCells, Finset.mem_singleton, Prod.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
/-- The actual right coframes of all positive marked row composites have the inner coframe's
complete first-period jet. A private singleton supplies a square cut; equal native flags
identify the entire restricted system, including its units. -/
theorem markedRowCells_coframe_right_window {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {K k : ℕ} (hK : 0 < K) (hk : k < η.period.toNat) :
    (cellPhysicalCoframe (markedRowCells η K)).coeff k = (cellPhysicalCoframe η.E).coeff k := by
  have hE : SkewGluing.IsConnectedSkew η.E := hη.1.1
  have hol (j : ℕ) (hj : 0 < j) :
      SkewGluing.IsConnectedSkew (SkewGluing.rowCells 0 (j : ℤ)) :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hj)
  have hw := SkewRibbonPeriod.first_window_iff hη (hol K hK)
  have hw₁ := SkewRibbonPeriod.first_window_iff hη (hol 1 Nat.one_pos)
  have hco (i : ℕ) (hi : i < η.period.toNat) : (i : ℤ) < η.period := by
    have := Int.toNat_of_nonneg hη.period_pos.le
    omega
  have hsp (j : ℕ) (hj : 0 < j) :
      η.period.toNat ≤ SkewGluing.span (markedRowCells η j) := by
    rw [markedRowCells_span hη hj]
    have := Nat.mul_le_mul_right η.period.toNat (show 1 ≤ j by omega)
    rw [one_mul] at this
    omega
  let B := profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η K)).2
  let C := profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η 1)).2
  have hcol (i : ℕ) (hi : i < η.period.toNat) : i ∈ colSet B ↔ i ∈ colSet C := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · have hz {r : ℕ} (X : BetaDiagram (r + 1)) : 0 ∉ colSet X := by
        intro hx
        obtain ⟨j, _, h⟩ := Finset.mem_image.mp hx
        exact (colPos_pos X j).ne' h
      exact iff_of_false (hz B) (hz C)
    · change i ∈ colSet (profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η K)).2) ↔
        i ∈ colSet (profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η 1)).2)
      rw [native_colSet_of_betaY (D := markedRowCells η K) hp,
        native_colSet_of_betaY (D := markedRowCells η 1) hp]
      exact (hw.2 i (hco i hi)).trans (hw₁.2 i (hco i hi)).symm
  have hrow (i : ℕ) (hi : i < η.period.toNat) : i ∈ rowSet B ↔ i ∈ rowSet C := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · have hz {r : ℕ} (X : BetaDiagram (r + 1)) : 0 ∉ rowSet X := by
        intro hx
        obtain ⟨j, _, h⟩ := Finset.mem_image.mp hx
        exact (rowPos_pos X j).ne' h
      exact iff_of_false (hz B) (hz C)
    · change i ∈ rowSet (profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η K)).2) ↔
        i ∈ rowSet (profileBetaDiagram (SkewGluing.cellProfile (markedRowCells η 1)).2)
      rw [native_rowSet_of_betaX (markedRowCells_connected hη hK) (hi.trans_le (hsp K hK)),
        native_rowSet_of_betaX (markedRowCells_connected hη Nat.one_pos)
          (hi.trans_le (hsp 1 Nat.one_pos))]
      have hp' : (0 : ℤ) < i := by exact_mod_cast hp
      exact (hw.1 i hp' (hco i hi)).trans (hw₁.1 i hp' (hco i hi)).symm
  have hfirst : cellPhysicalCoframe (markedRowCells η 1) = cellPhysicalCoframe η.E := by
    change cellPhysicalCoframe (η.compose (SkewGluing.rowCells 0 1)) = _
    rw [rowCells_one, SkewGluing.MarkedInner.compose_singleton']
    exact cellPhysicalCoframe_translate hE (η.origin {(0, 0)} (0, 0))
  have hc : (coframe B).coeff k = (coframe C).coeff k :=
    coframe_eq_at_of_nativeCut (D := B) (E := C)
      (profileBetaDiagram_connected ((SkewGluing.cellProfile (markedRowCells η K)).2))
      (profileBetaDiagram_connected ((SkewGluing.cellProfile (markedRowCells η 1)).2))
      (markedRowCells_nativeCut hη hτ hK) (markedRowCells_nativeCut hη hτ Nat.one_pos) hcol hrow hk
  have hp : (physicalCoframe B).coeff k = (physicalCoframe C).coeff k := by
    apply physicalEmbed.injective
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, physicalCoframe_map B, physicalCoframe_map C]
    exact hc
  exact hp.trans (congrArg (fun p : Polynomial PhysicalCoframeField => p.coeff k) hfirst)

private theorem rotate_rowCells (K : ℕ) :
    SkewGluing.rotate (SkewGluing.rowCells 0 (K : ℤ)) =
      SkewGluing.translate (0, 1 - (K : ℤ)) (SkewGluing.rowCells 0 (K : ℤ)) := by
  ext ⟨a, b⟩
  rw [SkewGluing.mem_rotate, SkewGluing.mem_translate, SkewGluing.mem_rowCells,
    SkewGluing.mem_rowCells]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, sub_zero]
  omega

set_option maxHeartbeats 750000 in
/-- Whole rotation transports the marked row probe's right window to the original left window.
The rotation acts on the complete mark and on the actual outer row before translation. -/
theorem markedRowCells_coframe_left_window {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {K k : ℕ} (hK : 0 < K) (hk : k < η.period.toNat) :
    (cellPhysicalCoframe (SkewGluing.rotate (markedRowCells η K))).coeff k =
      (cellPhysicalCoframe (SkewGluing.rotate η.E)).coeff k := by
  have hnon : (SkewGluing.rowCells 0 (K : ℤ)).Nonempty :=
    SkewGluing.rowCells_nonempty (by exact_mod_cast hK)
  have hr := SkewGluing.MarkedInner.isLegal_rotate hη
  let v : ℤ × ℤ := (0, 1 - (K : ℤ))
  have hgeom : SkewGluing.rotate (markedRowCells η K) =
      SkewGluing.translate (η.rotate.outerShift v) (markedRowCells η.rotate K) := by
    change SkewGluing.rotate (η.compose (SkewGluing.rowCells 0 (K : ℤ))) = _
    rw [← SkewGluing.MarkedInner.rotate_compose hnon η, rotate_rowCells]
    exact SkewGluing.MarkedInner.compose_translate_outer v hnon η.rotate
  have htrans := cellPhysicalCoframe_translate (markedRowCells_connected hr hK) (η.rotate.outerShift v)
  have hrotτ : 2 ≤ η.rotate.period := by rwa [SkewGluing.MarkedInner.period_rotate]
  have hrotk : k < η.rotate.period.toNat := by rwa [SkewGluing.MarkedInner.period_rotate]
  have h := markedRowCells_coframe_right_window hr hrotτ hK hrotk
  exact (congrArg (fun D => (cellPhysicalCoframe D).coeff k) hgeom).trans
    ((congrArg (fun p : Polynomial PhysicalCoframeField => p.coeff k) htrans).trans h)

set_option maxHeartbeats 750000 in
/-- The first nonzero difference of the two directed row-composite coframes is uniform in the
positive row length for every legal mark with nonselfrotating inner. -/
theorem markedRowCells_first_discrepancy {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period)
    (hne : SkewGluing.cellProfile η.E ≠ SkewGluing.cellProfile (SkewGluing.rotate η.E)) :
    ∃ ε : ℕ, 0 < ε ∧ 2 * ε < η.period.toNat + η.width ∧
      ∀ K > 0, (∀ k < ε, (cellPhysicalCoframe (markedRowCells η K)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate (markedRowCells η K))).coeff k) ∧
        (cellPhysicalCoframe (markedRowCells η K)).coeff ε ≠
          (cellPhysicalCoframe (SkewGluing.rotate (markedRowCells η K))).coeff ε := by
  have hE : SkewGluing.IsConnectedSkew η.E := hη.1.1
  obtain ⟨ε, he, hspan, hlo, hne', _⟩ := cell_strict_half_of_cellSchur_eq hE
    (SkewGluing.isConnectedSkew_rotate hE) (SkewGluing.cellSchur_rotate _).symm hne
  have hs := hη.1.span_eq
  have hp := Int.toNat_of_nonneg hη.period_pos.le
  have hw := hη.2.2.1.2
  have heτ : ε < η.period.toNat := by omega
  refine ⟨ε, he, by omega, fun K hK => ⟨?_, ?_⟩⟩
  · intro k hk
    rw [markedRowCells_coframe_right_window hη hτ hK (hk.trans heτ),
      markedRowCells_coframe_left_window hη hτ hK (hk.trans heτ)]
    exact (hlo k hk).1
  · rw [markedRowCells_coframe_right_window hη hτ hK heτ,
      markedRowCells_coframe_left_window hη hτ hK heτ]
    exact hne'

private theorem markedRow_origin (η : SkewGluing.MarkedInner) {K : ℕ} {j : ℤ}
    (h₀ : 0 ≤ j) (hK : j < K) :
    η.origin (SkewGluing.rowCells 0 (K : ℤ)) (0, j) = j • η.v := by
  have hlo := SkewGluing.diagLo_rowCells h₀ hK
  have hhi : SkewGluing.diagHi (SkewGluing.rowCells 0 (K : ℤ)) j = 0 := by
    apply SkewGluing.diagHi_eq_of (l := 0)
    · rw [zero_add]
      exact SkewGluing.mem_rowCells.mpr ⟨rfl, h₀, hK⟩
    · intro i hi
      have he := (SkewGluing.mem_rowCells.mp hi).1
      omega
  cases hη : η.case <;> simp [SkewGluing.MarkedInner.origin, hη, SkewGluing.content, hlo, hhi]

private theorem mem_markedRowCells {η : SkewGluing.MarkedInner} {K : ℕ} (hK : 0 < K)
    (x : ℤ × ℤ) :
    x ∈ markedRowCells η K ↔ ∃ j : ℤ, 0 ≤ j ∧ j < K ∧ x - j • η.v ∈ η.E := by
  have hnon : (SkewGluing.rowCells 0 (K : ℤ)).Nonempty :=
    SkewGluing.rowCells_nonempty (by exact_mod_cast hK)
  change x ∈ η.compose (SkewGluing.rowCells 0 (K : ℤ)) ↔ _
  rw [SkewGluing.MarkedInner.mem_compose hnon]
  constructor
  · rintro (⟨⟨a, b⟩, hb, hx⟩ | ⟨⟨a, b⟩, hb, hr, _⟩)
    · obtain ⟨ha, h₀, hlt⟩ := SkewGluing.mem_rowCells.mp hb
      subst a
      rw [markedRow_origin η h₀ hlt, SkewGluing.mem_translate] at hx
      exact ⟨b, h₀, hlt, hx⟩
    · have h₁ := (SkewGluing.mem_rowCells.mp hb).1
      have h₂ := (SkewGluing.mem_rowCells.mp hr.1).1
      omega
  · rintro ⟨j, h₀, hlt, hx⟩
    refine Or.inl ⟨(0, j), SkewGluing.mem_rowCells.mpr ⟨rfl, h₀, hlt⟩, ?_⟩
    rwa [markedRow_origin η h₀ hlt, SkewGluing.mem_translate]

/-- If the actual inner is selfrotating, every positive marked row composite is
selfrotating. There are no supplemental copies on the row outer, including for mixed marks. -/
theorem markedRowCells_rotate_translate {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {K : ℕ} (hK : 0 < K)
    (hself : SkewGluing.cellProfile η.E = SkewGluing.cellProfile (SkewGluing.rotate η.E)) :
    ∃ w, SkewGluing.rotate (markedRowCells η K) =
      SkewGluing.translate w (markedRowCells η K) := by
  have hE : SkewGluing.IsConnectedSkew η.E := hη.1.1
  obtain ⟨w, hw⟩ := SkewGluing.exists_translate_of_cellProfile_eq hE
    (SkewGluing.isConnectedSkew_rotate hE) hself
  refine ⟨w - ((K : ℤ) - 1) • η.v, ?_⟩
  ext x
  rw [SkewGluing.mem_rotate, SkewGluing.mem_translate, mem_markedRowCells hK,
    mem_markedRowCells hK]
  have cancel (i : ℤ) :
      x - (w - ((K : ℤ) - 1) • η.v) - ((K : ℤ) - 1 - i) • η.v =
        x + i • η.v - w := by
    simp only [sub_smul, one_smul]
    abel
  have rev (i : ℤ) :
      x + i • η.v - w ∈ η.E ↔ -x - i • η.v ∈ η.E := by
    rw [← SkewGluing.mem_translate, ← hw, SkewGluing.mem_rotate, neg_add, sub_eq_add_neg]
  constructor
  · rintro ⟨i, h₀, hi, hx⟩
    refine ⟨(K : ℤ) - 1 - i, by omega, by omega, ?_⟩
    exact (cancel i).symm ▸ (rev i).2 hx
  · rintro ⟨j, h₀, hj, hx⟩
    let i := (K : ℤ) - 1 - j
    have hj' : (K : ℤ) - 1 - i = j := by dsimp [i]; omega
    refine ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, (rev i).1 ?_⟩
    rw [← cancel i, hj']
    exact hx

/-- In the selfrotating case the two directed coframes agree in every degree,
not just in their first-period windows. -/
theorem markedRowCells_coframes_eq_of_selfrotating {η : SkewGluing.MarkedInner}
    (hη : η.IsLegal) {K : ℕ} (hK : 0 < K)
    (hself : SkewGluing.cellProfile η.E = SkewGluing.cellProfile (SkewGluing.rotate η.E)) :
    cellPhysicalCoframe (SkewGluing.rotate (markedRowCells η K)) =
      cellPhysicalCoframe (markedRowCells η K) := by
  obtain ⟨v, hv⟩ := markedRowCells_rotate_translate hη hK hself
  rw [hv, cellPhysicalCoframe_translate (markedRowCells_connected hη hK) v]

/-- The complete normalized cap depth polynomial in either of the two actual directions. -/
noncomputable def markedRowCoframe (η : SkewGluing.MarkedInner) (j : ℕ)
    (reflected : Bool) : Polynomial PhysicalCoframeField :=
  cellPhysicalCoframe (if reflected then SkewGluing.rotate (markedRowCells η j)
    else markedRowCells η j)

/-- The cap of an actual row composite in the fixed mark, divided by its own signed head.
A separate finite normalization factor, if used, multiplies this whole cap. -/
noncomputable def markedRowCap (η : SkewGluing.MarkedInner) (j t : ℕ)
    (reflected : Bool) : PhysicalCoframeField :=
  PowerSeries.coeff (SkewGluing.span (markedRowCells η j) + t)
    (seriesOf physicalCoframeLetters *
      (markedRowCoframe η j reflected : PowerSeries PhysicalCoframeField))

/-- The normalized stream evaluates the genuine cap determinant with its actual signed
head restored. Both directions use the same cap length on the complete row composite. -/
theorem markedRowCap_is_actual {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) (t : ℕ) (reflected : Bool) :
    let D := if reflected then SkewGluing.rotate (markedRowCells η j) else markedRowCells η j
    let P := (SkewGluing.cellProfile D).2
    algebraMap SkewGluing.Lambda PhysicalCoframeField
        (SkewGluing.cellSchur (rowProbeProfile P t).cells) =
      cornerOf physicalCoframeLetters (profileBetaDiagram P) * markedRowCap η j t reflected := by
  intro D P
  have hD : SkewGluing.IsConnectedSkew D := by
    cases reflected
    · exact markedRowCells_connected hη hj
    · exact SkewGluing.isConnectedSkew_rotate (markedRowCells_connected hη hj)
  have hs : SkewGluing.span P.cells = SkewGluing.span D := by
    rw [← profileBetaDiagram_span]
    exact native_profile_span hD
  have hd : SkewGluing.span D = SkewGluing.span (markedRowCells η j) := by
    cases reflected <;> simp [D, SkewGluing.span_rotate]
  rw [cellSchur_rowProbeProfile, hs, hd, cellPhysicalCoframe_cells]; rfl

/-- The signed native head of an actual normalized cell profile in the physical field. -/
noncomputable def cellPhysicalHead (D : SkewGluing.Diagram) : PhysicalCoframeField :=
  cornerOf physicalCoframeLetters (profileBetaDiagram (SkewGluing.cellProfile D).2)

theorem cellPhysicalHead_ne_zero {D : SkewGluing.Diagram} (_hD : SkewGluing.IsConnectedSkew D) :
    cellPhysicalHead D ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (physical_proper_det_ne_zero (profileBetaDiagram_connected (SkewGluing.cellProfile D).2))

theorem cellPhysicalHead_rotate {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    cellPhysicalHead (SkewGluing.rotate D) = cellPhysicalHead D := by
  unfold cellPhysicalHead
  rw [SkewGluing.cellProfile_rotate hD]
  change cornerOf physicalCoframeLetters (profileBetaDiagram (SkewGluing.cellProfile D).2.rotate) = _
  rw [profileBetaDiagram_rotate, cornerOf_rotation]

private noncomputable def markedRowDenominator (η : SkewGluing.MarkedInner) (j : ℕ) :
    PhysicalCoframeField :=
  let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
  f (SkewMarkedFactor.normalizerRow η) *
    (f (SkewMarkedFactor.normalizerColumn η) * f (SkewMarkedFactor.normalizerDiagonal η)) ^ j

/-- The actual finite row head divided by the whole marked calibration denominator.
The sign and every finite partial-block factor are retained. -/
noncomputable def markedRowHeadFactor (η : SkewGluing.MarkedInner) (j : ℕ) :
    PhysicalCoframeField :=
  cellPhysicalHead (markedRowCells η j) / markedRowDenominator η j

theorem markedRowHeadFactor_ne_zero {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) : markedRowHeadFactor η j ≠ 0 := by
  obtain ⟨hA, hB, hC⟩ := SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal
  have hf := IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField
  exact div_ne_zero (cellPhysicalHead_ne_zero (markedRowCells_connected hη hj))
    (mul_ne_zero ((map_ne_zero_iff _ hf).2 hA)
      (pow_ne_zero _ (mul_ne_zero ((map_ne_zero_iff _ hf).2 hB) ((map_ne_zero_iff _ hf).2 hC))))

/-- The normalized actual cap has the same denominator as the corresponding row generator.
The same head factor is used in both directions by the whole rotation identity. -/
theorem markedRowCap_with_headFactor {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) (t : ℕ) (reflected : Bool) :
    let D := if reflected then SkewGluing.rotate (markedRowCells η j) else markedRowCells η j
    let P := (SkewGluing.cellProfile D).2
    (algebraMap SkewGluing.Lambda PhysicalCoframeField
      (SkewGluing.cellSchur (rowProbeProfile P t).cells)) / markedRowDenominator η j =
      markedRowHeadFactor η j * markedRowCap η j t reflected := by
  intro D P
  have hh : cellPhysicalHead D = cellPhysicalHead (markedRowCells η j) := by
    cases reflected
    · rfl
    · exact cellPhysicalHead_rotate (markedRowCells_connected hη hj)
  have he := markedRowCap_is_actual hη hj t reflected
  change algebraMap SkewGluing.Lambda PhysicalCoframeField
     (SkewGluing.cellSchur (rowProbeProfile P t).cells) =
    cellPhysicalHead D * markedRowCap η j t reflected at he
  rw [he, hh, markedRowHeadFactor]
  rw [mul_div_right_comm]

private theorem physicalRawIncrement_capCoeff_all (p : ℕ+) (M : ℕ)
    (G : Polynomial PhysicalCoframeField)
    (hG : ∀ k ≤ M, physicalRawShift p (G.coeff k) = G.coeff k) :
    physicalRawIncrement p (PowerSeries.coeff M
      (seriesOf physicalCoframeLetters * (G : PowerSeries PhysicalCoframeField))) =
      if (p : ℕ) ≤ M then G.coeff (M - (p : ℕ)) else 0 := by
  by_cases hp : (p : ℕ) ≤ M
  · rw [ite_eq_left hp]
    exact physicalRawIncrement_capCoeff p M hp G hG
  · rw [ite_eq_right hp, physicalRawIncrement, PowerSeries.coeff_mul, map_sum,
      ← Finset.sum_sub_distrib]
    simp only [seriesOf, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    refine Finset.sum_eq_zero fun x hx => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hne : x.1 ≠ (p : ℕ) := by omega
    rw [map_mul, physicalRawShift_letters, hG _ (by omega), ite_eq_right hne, add_zero, sub_self]

/-- For any finite list of actual row composites of a legal mark, the coefficients at fresh
raws of the two complete cap streams are the two directed native coframe coefficients.
Any nonzero finite head normalizers may be included in `μ`; their support is paid jointly. -/
theorem exists_markedRowCap_fresh_coefficients {ι : Type*} [Fintype ι]
    {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (j : ι → ℕ) (hj : ∀ i, 0 < j i) (μ : ι → PhysicalCoframeField) (N : ℕ) :
    ∃ B : ℕ, N ≤ B ∧ ∀ i t (p : ℕ+) (reflected : Bool), B < (p : ℕ) →
      physicalRawIncrement p (μ i * markedRowCap η (j i) t reflected) =
      μ i * if (p : ℕ) ≤ j i * η.period.toNat + η.width + t
        then (markedRowCoframe η (j i) reflected).coeff
          (j i * η.period.toNat + η.width + t - (p : ℕ)) else 0 := by
  classical
  let G : ι × Bool → Polynomial PhysicalCoframeField :=
    fun x => markedRowCoframe η (j x.1) x.2
  let d := Finset.univ.sup (fun x : ι × Bool => (G x).natDegree)
  let a : ι ⊕ ((ι × Bool) × Fin (d + 1)) → PhysicalCoframeField :=
    Sum.elim μ (fun x => (G x.1).coeff x.2)
  obtain ⟨B, hB, hfix⟩ := exists_halfBand_fixed_raw_ceiling a N
  refine ⟨B, hB, fun i t p s hp => ?_⟩
  have hμ : physicalRawShift p (μ i) = μ i := hfix (.inl i) p hp
  have hg (k : ℕ) : physicalRawShift p ((G (i, s)).coeff k) = (G (i, s)).coeff k := by
    by_cases hk : k < d + 1
    · exact hfix (.inr ((i, s), ⟨k, hk⟩)) p hp
    · have hb : (G (i, s)).natDegree ≤ d :=
        Finset.le_sup (f := fun x : ι × Bool => (G x).natDegree) (Finset.mem_univ _)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
        (G (i, s)).natDegree < k), map_zero]
  have hmul (x : PhysicalCoframeField) :
      physicalRawIncrement p (μ i * x) = μ i * physicalRawIncrement p x := by
    unfold physicalRawIncrement
    rw [map_mul, hμ, mul_sub]
  rw [hmul]
  unfold markedRowCap
  rw [markedRowCells_span hη (hj i)]
  exact congrArg (μ i * ·) (physicalRawIncrement_capCoeff_all p _ (G (i, s)) fun k _ => hg k)

/-- The two normalized cap streams coincide for a selfrotating inner, at every cap length. -/
theorem markedRowCap_eq_of_selfrotating {η : SkewGluing.MarkedInner}
    (hη : η.IsLegal) {j : ℕ} (hj : 0 < j) (t : ℕ)
    (hself : SkewGluing.cellProfile η.E = SkewGluing.cellProfile (SkewGluing.rotate η.E)) :
    markedRowCap η j t true = markedRowCap η j t false := by
  unfold markedRowCap markedRowCoframe
  simp [markedRowCells_coframes_eq_of_selfrotating hη hj hself]

/-- Fresh coefficient readings give the unshifted top and the top of the first-difference
stream. Each reading is asserted only at the actual physical raw under consideration. -/
theorem rawTops_of_first_difference {V ε : ℕ} (hEV : ε < V) (p : ℕ+)
    (G H : Polynomial PhysicalCoframeField) (μ R L : PhysicalCoframeField) (hμ : μ ≠ 0)
    (hG₀ : G.coeff 0 = 1) (hsmall : ∀ k < ε, G.coeff k = H.coeff k)
    (hfirst : G.coeff ε ≠ H.coeff ε)
    (hR : physicalRawIncrement p R =
      μ * if (p : ℕ) ≤ V then G.coeff (V - (p : ℕ)) else 0)
    (hL : physicalRawIncrement p L =
      μ * if (p : ℕ) ≤ V then H.coeff (V - (p : ℕ)) else 0) :
    (V < (p : ℕ) → physicalRawIncrement p R = 0) ∧
    ((p : ℕ) = V → physicalRawIncrement p R ≠ 0) ∧
    (V - ε < (p : ℕ) → physicalRawIncrement p (R - L) = 0) ∧
    ((p : ℕ) = V - ε → physicalRawIncrement p (R - L) ≠ 0) := by
  have e : physicalRawIncrement p (R - L) = physicalRawIncrement p R - physicalRawIncrement p L := by
    unfold physicalRawIncrement
    rw [map_sub]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [hR, ite_eq_right (not_le_of_gt h), mul_zero]
  · intro h
    rw [hR, h, ite_eq_left le_rfl, Nat.sub_self, hG₀, mul_one]
    exact hμ
  · intro h
    rw [e, hR, hL]
    by_cases hV : (p : ℕ) ≤ V
    · rw [ite_eq_left hV, ite_eq_left hV, hsmall _ (by omega), sub_self]
    · rw [ite_eq_right hV, ite_eq_right hV, sub_self]
  · intro h
    have hV : (p : ℕ) ≤ V := by omega
    rw [e, hR, hL, ite_eq_left hV, ite_eq_left hV, show V - (p : ℕ) = ε by omega, ← mul_sub]
    exact mul_ne_zero hμ (sub_ne_zero.mpr hfirst)

end MarkedRowWindows

section MarkedEndpointElimination

open scoped Matrix

/-- An actual right row probe changes only the true terminal row of its entire physical
Jacobi–Trudi matrix, at every length and without removing interior units. -/
theorem rowProbeProfile_fullMatrix {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) :
    fullMatrixOf physicalCoframeLetters (profileBetaDiagram (rowProbeProfile P t)) =
      (fullMatrixOf physicalCoframeLetters (profileBetaDiagram P)).updateRow 0
        (fun j => letterOf physicalCoframeLetters (P.xi 0 + t - P.zeta j)) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    rw [Matrix.updateRow_self]
    change letterOf physicalCoframeLetters
      ((rowProbeProfile P t).xi 0 - (rowProbeProfile P t).zeta j) = _
    rw [rowProbe_xi_zero, rowProbe_zeta]
  | succ i =>
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
    change letterOf physicalCoframeLetters
      ((rowProbeProfile P t).xi i.succ - (rowProbeProfile P t).zeta j) =
        letterOf physicalCoframeLetters (P.xi i.succ - P.zeta j)
    rw [rowProbe_xi_succ, rowProbe_zeta]

/-- Complete terminal-row cofactor readout in the actual anchor normalization.
Replacing the terminal row does not alter the proper determinant or its coframe. -/
theorem terminalRowDet_eq_coframe_sum {K : Type*} [Field K] {r : ℕ}
    (h : ℕ → K) (D : BetaDiagram (r + 1)) (hT : (properMatrixOf h D).det ≠ 0)
    (v : Fin (r + 1) → K) :
    ((fullMatrixOf h D).updateRow 0 v).det =
      cornerOf h D * (∑ j, v j * (coframeOf h D).coeff (rightPosition D j)) := by
  let A := (fullMatrixOf h D).updateRow 0 v
  let g := coframeVecOf h D
  have hsolve (i : Fin r) : ∑ j, A i.succ j.castSucc * g j + A i.succ (Fin.last r) = 0 := by
    have hv := congrFun (properMatrix_mulVec_coframeVecOf h D hT) i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at hv
    change (∑ j, properMatrixOf h D i j * g j) = -topVecOf h D i at hv
    simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
    change (∑ j, properMatrixOf h D i j * g j) + topVecOf h D i = 0
    rw [hv, neg_add_cancel]
  have hm : A.submatrix Fin.succ Fin.castSucc = properMatrixOf h D := by
    ext i j
    simp only [Matrix.submatrix_apply, A, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
    rfl
  have hcoeff (j : Fin r) : (coframeOf h D).coeff (rightPosition D j.castSucc) = g j := by
    change (uniPoly g (colPos D)).coeff (colPos D j) = g j
    exact uniPoly_coeff_apply _ _ (colPos_injective D) (colPos_pos D) j
  have hzero : (coframeOf h D).coeff (rightPosition D (Fin.last r)) = 1 := by
    have hz : rightPosition D (Fin.last r) = 0 := by simp [rightPosition]
    rw [hz]
    exact uniPoly_coeff_zero_of_pos _ _ (colPos_pos D)
  change A.det = _
  rw [SkewCoframeRigidity.FixedCap.det_eq_of_eliminated_column A g hsolve, hm, cornerOf,
    Fin.sum_univ_castSucc]
  simp only [A, Matrix.updateRow_self, hcoeff, hzero, mul_one, add_comm]

/-- The actual left row probe, formed by two whole rotations, changes only the
initial physical column. The affine translation of all other flags cancels in their raws. -/
theorem leftRowProbeProfile_fullMatrix {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) :
    fullMatrixOf physicalCoframeLetters (profileBetaDiagram (rowProbeProfile P.rotate t).rotate) =
      (fullMatrixOf physicalCoframeLetters (profileBetaDiagram P)).updateCol (Fin.last r)
        (fun i => letterOf physicalCoframeLetters (P.xi i + t - P.zeta (Fin.last r))) := by
  rw [profileBetaDiagram_rotate, fullMatrixOf_rotation, rowProbeProfile_fullMatrix]
  ext i j
  have hA := P.xi_rotate
  have hB := P.zeta_rotate
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
  by_cases hj : j = Fin.last r
  · subst j
    rw [Fin.rev_last, Matrix.updateRow_self, Matrix.updateCol_self, hA, hB, Fin.rev_zero, Fin.rev_rev]
    congr 1
    ring
  · have hrev : j.rev ≠ 0 := by rwa [Fin.rev_ne_iff, Fin.rev_zero]
    rw [Matrix.updateRow_ne hrev, Matrix.updateCol_ne hj, profileBetaDiagram_rotate,
      fullMatrixOf_rotation]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.rev_rev]

/-- Entries from an earlier period level to a later one vanish. The endpoint residues
may be in the final partial block; this is the same physical zero as in the whole board. -/
theorem markedPeriodEntry_zero {τ a b : ℤ} {u v : ℕ}
    (hτ : 0 < τ) (ha : 0 ≤ a ∧ a < τ) (hb : 0 ≤ b ∧ b < τ) (h : u < v) :
    letterOf physicalCoframeLetters ((u : ℤ) * τ + a - ((v : ℤ) * τ + b)) = 0 := by
  have hgap := mul_le_mul_of_nonneg_right (show (u : ℤ) + 1 ≤ (v : ℤ) by omega) hτ.le
  rw [add_mul, one_mul] at hgap
  exact letterOf_of_neg _ (by omega)

private noncomputable def physicalBetaMatrix {I J : Type*} (x : I → ℤ) (y : J → ℤ) :
    Matrix I J PhysicalCoframeField :=
  Matrix.of fun i j => letterOf physicalCoframeLetters (x i - y j)

private theorem physicalBetaMatrix_ne_zero_of_matching {r : ℕ} (R C : Fin r → ℤ)
    (hR : StrictAnti R) (hC : StrictAnti C) (hdiag : ∀ i, C i ≤ R i) :
    (physicalBetaMatrix R C).det ≠ 0 := by
  rcases r with _ | r
  · simp [physicalBetaMatrix]
  let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
  have he : physicalBetaMatrix R C = f.mapMatrix (betaBoard R C) := by
    ext i j
    change letterOf physicalCoframeLetters (R i - C j) = f (complete (R i - C j))
    rw [letterOf_physical, complete_eq_hh]
  rw [he, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField)).2
    (betaBoard_det_ne_zero R C hR hC hdiag)

private theorem physicalWeakMatching_of_heights {r : ℕ} (R C : Fin r → ℤ)
    (hR : StrictAnti R) (hC : StrictAnti C)
    (hheight : ∀ x : ℤ, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image R) (Finset.univ.image C) x)
    (i : Fin r) : C i ≤ R i := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    by_contra! hbad
    have hr := (SkewRibbonPeriod.lt_iff_lt_card hR (R i) i).not.mp (lt_irrefl _)
    have hc := (SkewRibbonPeriod.lt_iff_lt_card hC (R i) i).mp hbad
    have h := hheight (R i)
    rw [SkewRibbonPeriod.height_image hR hC] at h
    omega

/-- A square strictly ordered physical basis with nonnegative native height has a nonzero
determinant. Weak matching allows zero raws and hence actual physical units. -/
theorem physicalBetaMatrix_ne_zero_of_heights {r : ℕ} (R C : Fin r → ℤ)
    (hR : StrictAnti R) (hC : StrictAnti C)
    (hheight : ∀ x : ℤ, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image R) (Finset.univ.image C) x) :
    (physicalBetaMatrix R C).det ≠ 0 :=
  physicalBetaMatrix_ne_zero_of_matching R C hR hC (physicalWeakMatching_of_heights R C hR hC hheight)

private noncomputable def markedFullPeriods {I : Type*} (τ : ℤ) (m : ℕ)
    (R C : I → ℤ) : Matrix (Fin m × I) (Fin m × I) PhysicalCoframeField :=
  physicalBetaMatrix (fun x => (x.1.val : ℤ) * τ + R x.2) (fun x => (x.1.val : ℤ) * τ + C x.2)

private theorem markedFullPeriods_det {I : Type*} [Fintype I] [DecidableEq I]
    {τ : ℤ} (hτ : 0 < τ) (m : ℕ) (R C : I → ℤ)
    (hR : ∀ i, 0 ≤ R i ∧ R i < τ) (hC : ∀ i, 0 ≤ C i ∧ C i < τ) :
    (markedFullPeriods τ m R C).det = (physicalBetaMatrix R C).det ^ m := by
  let T := markedFullPeriods τ m R C
  let grade : Fin m × I → (Fin m)ᵒᵈ := fun x => OrderDual.toDual x.1
  have htri : T.BlockTriangular grade := by
    intro i j hij
    exact markedPeriodEntry_zero hτ (hR i.2) (hC j.2) (show i.1.val < j.1.val from hij)
  rw [show (markedFullPeriods τ m R C).det = T.det from rfl, htri.det_fintype]
  have hblock (k : (Fin m)ᵒᵈ) : (T.toSquareBlock grade k).det = (physicalBetaMatrix R C).det := by
    let e : I ≃ {x : Fin m × I // grade x = k} :=
      { toFun := fun i => ⟨(OrderDual.ofDual k, i), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl) }
    rw [← Matrix.det_submatrix_equiv_self e (T.toSquareBlock grade k)]
    congr 1
    ext i j
    change letterOf physicalCoframeLetters
      (((OrderDual.ofDual k).val : ℤ) * τ + R i -
        (((OrderDual.ofDual k).val : ℤ) * τ + C j)) =
      letterOf physicalCoframeLetters (R i - C j)
    congr 1
    ring
  simp only [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_orderDual, Fintype.card_fin]

/-- The full finite generic period basis has determinant `Δ^m δ`. The last
partial block uses its own actual row and column residues, not a repeated full period. -/
theorem markedFiniteBasis_det {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {τ : ℤ} (hτ : 0 < τ) (m : ℕ)
    (R C : I → ℤ) (Rt Ct : J → ℤ)
    (hR : ∀ i, 0 ≤ R i ∧ R i < τ) (hC : ∀ i, 0 ≤ C i ∧ C i < τ)
    (hCt : ∀ i, 0 ≤ Ct i ∧ Ct i < τ) :
    (physicalBetaMatrix
      (Sum.elim (fun x : Fin m × I => (x.1.val : ℤ) * τ + R x.2)
        (fun x : J => (m : ℤ) * τ + Rt x))
      (Sum.elim (fun x : Fin m × I => (x.1.val : ℤ) * τ + C x.2)
        (fun x : J => (m : ℤ) * τ + Ct x))).det =
      (physicalBetaMatrix R C).det ^ m * (physicalBetaMatrix Rt Ct).det := by
  let lower := physicalBetaMatrix (fun x : J => (m : ℤ) * τ + Rt x)
    (fun x : Fin m × I => (x.1.val : ℤ) * τ + C x.2)
  have he :
      physicalBetaMatrix
        (Sum.elim (fun x : Fin m × I => (x.1.val : ℤ) * τ + R x.2)
          (fun x : J => (m : ℤ) * τ + Rt x))
        (Sum.elim (fun x : Fin m × I => (x.1.val : ℤ) * τ + C x.2)
          (fun x : J => (m : ℤ) * τ + Ct x)) =
      Matrix.fromBlocks (markedFullPeriods τ m R C) 0 lower (physicalBetaMatrix Rt Ct) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact markedPeriodEntry_zero hτ (hR i.2) (hCt j) i.1.isLt
    · rfl
    · change letterOf physicalCoframeLetters ((m : ℤ) * τ + Rt i - ((m : ℤ) * τ + Ct j)) =
        letterOf physicalCoframeLetters (Rt i - Ct j)
      congr 1
      ring
  rw [he, Matrix.det_fromBlocks_zero₁₂, markedFullPeriods_det hτ m R C hR hC]

/-- A final-block selector has no solution coordinates in earlier blocks of an invertible
physical period basis. The final block need not be a full period. -/
theorem markedTerminalBlock_solve {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (C : Matrix J I K) (D : Matrix J J K) (v : J → K)
    (h : (Matrix.fromBlocks A 0 C D).det ≠ 0) :
    (Matrix.fromBlocks A 0 C D)⁻¹ *ᵥ Sum.elim (0 : I → K) v =
      Sum.elim (0 : I → K) (D⁻¹ *ᵥ v) := by
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at h
    exact (mul_ne_zero_iff.mp h).2
  have hsolve : (Matrix.fromBlocks A 0 C D) *ᵥ
      Sum.elim (0 : I → K) (D⁻¹ *ᵥ v) = Sum.elim (0 : I → K) v := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero,
      zero_add, Matrix.mulVec_mulVec, Matrix.zero_mul, Matrix.zero_mulVec,
      Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD), Matrix.one_mulVec]
  rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

/-- A response observed to the left of a square native cut does not use any of the
later basis coordinates. No restriction on the later part of the input is needed. -/
theorem markedPrefixResponse {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (C : Matrix J I K) (D : Matrix J J K)
    (v : I ⊕ J → K) (w : I → K) (z : K)
    (h : (Matrix.fromBlocks A 0 C D).det ≠ 0) :
    z - (Sum.elim w (0 : J → K)) ⬝ᵥ ((Matrix.fromBlocks A 0 C D)⁻¹ *ᵥ v) =
      z - w ⬝ᵥ (A⁻¹ *ᵥ (v ∘ Sum.inl)) := by
  let B := Matrix.fromBlocks A 0 C D
  let x := B⁻¹ *ᵥ v
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at h
    exact (mul_ne_zero_iff.mp h).1
  have hsolve : B *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  have hfirst : A *ᵥ (x ∘ Sum.inl) = v ∘ Sum.inl := by
    unfold B at hsolve
    rw [Matrix.fromBlocks_mulVec] at hsolve
    simpa only [Function.comp_def, Sum.elim_inl, Matrix.zero_mulVec, add_zero] using
      congrArg (fun g => g ∘ Sum.inl) hsolve
  have hrestrict : x ∘ Sum.inl = A⁻¹ *ᵥ (v ∘ Sum.inl) := by
    rw [← hfirst, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  change z - (Sum.elim w (0 : J → K)) ⬝ᵥ x = _
  calc
    _ = z - w ⬝ᵥ (x ∘ Sum.inl) := by simp [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
    _ = _ := by rw [hrestrict]

/-- An inverse response is invariant under independent reindexing of its equation
and unknown coordinates, provided its selector or raw port is moved in the
corresponding coordinate space. -/
theorem markedResponse_reindex {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (eR eC : J ≃ I) (v w : I → K)
    (hA : A.det ≠ 0) (hB : (A.submatrix eR eC).det ≠ 0) :
    (w ∘ eC) ⬝ᵥ ((A.submatrix eR eC)⁻¹ *ᵥ (v ∘ eR)) = w ⬝ᵥ (A⁻¹ *ᵥ v) := by
  let x := A⁻¹ *ᵥ v
  let B := A.submatrix eR eC
  have hx : A *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  have hBx : B *ᵥ (x ∘ eC) = v ∘ eR := by
    funext i
    change (∑ j, A (eR i) (eC j) * x (eC j)) = v (eR i)
    rw [eC.sum_comp (fun k => A (eR i) k * x k)]
    exact congrFun hx (eR i)
  have h : B⁻¹ *ᵥ (v ∘ eR) = x ∘ eC := by
    rw [← hBx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec]
  change (w ∘ eC) ⬝ᵥ (B⁻¹ *ᵥ (v ∘ eR)) = w ⬝ᵥ x
  rw [h]
  exact eC.sum_comp (fun i => w i * x i)

/-- The complete normalized changed response only uses the suffix reached by its input
port. Both the determinant multiplier and the inverse contraction forget the unchanged
prefix, even when the last block is partial. -/
theorem markedSuffixResponse {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (C C' : Matrix J I K) (D D' : Matrix J J K)
    (v : J → K) (w : I ⊕ J → K) (z : K)
    (h : (Matrix.fromBlocks A 0 C D).det ≠ 0)
    (h' : (Matrix.fromBlocks A 0 C' D').det ≠ 0) :
    ((Matrix.fromBlocks A 0 C' D').det / (Matrix.fromBlocks A 0 C D).det) *
      (z - w ⬝ᵥ ((Matrix.fromBlocks A 0 C' D')⁻¹ *ᵥ Sum.elim (0 : I → K) v)) =
    (D'.det / D.det) * (z - (w ∘ Sum.inr) ⬝ᵥ (D'⁻¹ *ᵥ v)) := by
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at h
    exact (mul_ne_zero_iff.mp h).1
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂] at h
    exact (mul_ne_zero_iff.mp h).2
  have hratio :
      (Matrix.fromBlocks A 0 C' D').det / (Matrix.fromBlocks A 0 C D).det =
        D'.det / D.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    field_simp [hA, hD]
  rw [hratio, markedTerminalBlock_solve A C' D' v h']
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_apply]

/-- A literal affine translation of both suffix lists leaves every physical matrix
entry unchanged. This applies before inversion and retains coincident zero raws. -/
theorem physicalBetaMatrix_submatrix_affine {I J A B : Type*}
    (x : A → ℤ) (y : B → ℤ) (u : I → ℤ) (v : J → ℤ)
    (e : I → A) (f : J → B) (d : ℤ)
    (hx : ∀ i, x (e i) = u i + d) (hy : ∀ j, y (f j) = v j + d) :
    (physicalBetaMatrix x y).submatrix e f = physicalBetaMatrix u v := by
  ext i j
  change letterOf physicalCoframeLetters (x (e i) - y (f j)) =
    letterOf physicalCoframeLetters (u i - v j)
  rw [hx, hy]
  congr 1
  ring


private theorem column_rankOne_action {K I : Type*} [Field K] [Fintype I]
    (u e v : I → K) :
    Matrix.vecMulVec u e *ᵥ v = (e ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A column update does not alter an effective right operation whose original solve
already annihilates the changed physical column. No selected minors are dropped. -/
theorem markedColumnUpdate_unaffected {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (u e v : I → K) (hA : A.det ≠ 0)
    (hB : (A + Matrix.vecMulVec u e).det ≠ 0)
    (hzero : e ⬝ᵥ (A⁻¹ *ᵥ v) = 0) :
    (A + Matrix.vecMulVec u e)⁻¹ *ᵥ v = A⁻¹ *ᵥ v := by
  have hsolve : (A + Matrix.vecMulVec u e) *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.add_mulVec, column_rankOne_action, hzero, zero_smul, add_zero,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have hh := congrArg (fun x => (A + Matrix.vecMulVec u e)⁻¹ *ᵥ x) hsolve
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mulVec] at hh
  exact hh.symm

/-- The exact determinant multiplier for updating one actual generic basis column.
The multiplier is nonzero whenever the capped native basis remains feasible. -/
theorem markedColumnUpdate_det {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (i : I) (u : I → K) (hA : A.det ≠ 0) :
    (A + Matrix.vecMulVec u (Pi.single i 1)).det =
      (1 + (A⁻¹ *ᵥ u) i) * A.det := by
  let c : I → K := Pi.single i 1 + A⁻¹ *ᵥ u
  have hc : A *ᵥ c = A.col i + u := by
    unfold c
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have he : A + Matrix.vecMulVec u (Pi.single i 1) =
      A.updateCol i (fun j => ∑ k, c k • A j k) := by
    ext j k
    by_cases h : k = i
    · subst k
      rw [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one,
        Matrix.updateCol_self]
      have hh := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.col_apply] at hh
      rw [← hh]
      exact Finset.sum_congr rfl (fun _ _ => (mul_comm _ _).trans (smul_eq_mul _ _).symm)
    · rw [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_eq_of_ne h, mul_zero, add_zero,
        Matrix.updateCol_ne h]
  rw [he, Matrix.det_updateCol_sum]
  simp [c, smul_eq_mul]

/-- The normalized endpoint update of a complete inserted or replaced row. This is the
finite rank-one response used in the boundary calculus, with its determinant multiplier
retained rather than canceled. -/
theorem markedColumnUpdate_response {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (u e v w : I → K) (β : K) (hA : A.det ≠ 0)
    (hB : (A + Matrix.vecMulVec u e).det ≠ 0) :
    let x := A⁻¹ *ᵥ v
    let y := A⁻¹ *ᵥ u
    let c := 1 + e ⬝ᵥ y
    c * ((w + β • e) ⬝ᵥ ((A + Matrix.vecMulVec u e)⁻¹ *ᵥ v)) =
      c * (w ⬝ᵥ x) + (β - w ⬝ᵥ y) * (e ⬝ᵥ x) := by
  intro x y c
  let B := A + Matrix.vecMulVec u e
  let p := e ⬝ᵥ x
  have solve (z : I → K) : A *ᵥ (A⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have hx : B.mulVec x = v + p • u := by
    unfold B
    rw [Matrix.add_mulVec, column_rankOne_action]
    exact congrArg (· + p • u) (solve v)
  have hy : B.mulVec y = c • u := by
    unfold B
    rw [Matrix.add_mulVec, column_rankOne_action]
    change A *ᵥ (A⁻¹ *ᵥ u) + (e ⬝ᵥ y) • u = (1 + e ⬝ᵥ y) • u
    rw [solve, add_smul, one_smul]
  have hb : B.mulVec (c • x - p • y) = c • v := by
    change B.mulVecLin (c • x - p • y) = _
    rw [map_sub, map_smul, map_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hx, hy,
      smul_add, smul_smul, smul_smul, mul_comm c p, add_sub_cancel_right]
  have he : c • (B⁻¹ *ᵥ v) = c • x - p • y := by
    have h := congrArg (fun u => B⁻¹ *ᵥ u) hb
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h
    exact h.symm
  calc
    _ = (w + β • e) ⬝ᵥ (c • (B⁻¹ *ᵥ v)) := by rw [dotProduct_smul, smul_eq_mul]
    _ = _ := by
      rw [he, dotProduct_sub, dotProduct_smul, dotProduct_smul]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, c, p]
      ring

private theorem markedSchurResponse_apply {K I J : Type*} [Field K]
    [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (U : Matrix I J K) (W : Matrix J I K) (Z : Matrix J J K)
    (i j : J) :
    (Z - W * A⁻¹ * U) i j = Z i j - W.row i ⬝ᵥ (A⁻¹ *ᵥ U.col j) := by
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- The bordered determinant retains the old outside determinant, with the exact
new determinant multiplier absorbed in the single changed effective column.
The same bordered form admits raw and selector ports. -/
theorem markedBorderedColumnUpdate_det {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (U U' : Matrix I J K) (W : Matrix J I K) (Z Z' : Matrix J J K)
    (i₀ : I) (j₀ : J) (u : I → K) (β : J → K)
    (hA : A.det ≠ 0)
    (hB : (A + Matrix.vecMulVec u (Pi.single i₀ 1)).det ≠ 0)
    (hU : ∀ j, j ≠ j₀ → U'.col j = U.col j)
    (hZ : ∀ i j, j ≠ j₀ → Z' i j = Z i j)
    (hAnn : ∀ j, j ≠ j₀ → (Pi.single i₀ 1) ⬝ᵥ (A⁻¹ *ᵥ U.col j) = 0) :
    let B := A + Matrix.vecMulVec u (Pi.single i₀ 1)
    let W' := W + Matrix.vecMulVec β (Pi.single i₀ 1)
    let Q := Z - W * A⁻¹ * U
    let Q' := Z' - W' * B⁻¹ * U'
    let c := 1 + (A⁻¹ *ᵥ u) i₀
    (Matrix.fromBlocks B U' W' Z').det =
      A.det * (Q.updateCol j₀ (c • Q'.col j₀)).det := by
  intro B W' Q Q' c
  let e : I → K := Pi.single i₀ 1
  let _ : Invertible B := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hB)
  have hsame (i j : J) (hj : j ≠ j₀) : Q i j = Q' i j := by
    have hsolve := markedColumnUpdate_unaffected A u e (U.col j) hA hB (hAnn j hj)
    change B⁻¹ *ᵥ U.col j = A⁻¹ *ᵥ U.col j at hsolve
    have hrow : W'.row i = W.row i + β i • e := by rfl
    change (Z - W * A⁻¹ * U) i j = (Z' - W' * B⁻¹ * U') i j
    rw [markedSchurResponse_apply A U W Z i j, markedSchurResponse_apply B U' W' Z' i j,
      hU j hj, hsolve, hZ i j hj,
      hrow, add_dotProduct, smul_dotProduct, hAnn j hj, smul_zero, add_zero]
  have hreplace : Q.updateCol j₀ (c • Q'.col j₀) = Q'.updateCol j₀ (c • Q'.col j₀) := by
    ext i j
    by_cases hj : j = j₀
    · subst j
      rw [Matrix.updateCol_self, Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne hj, Matrix.updateCol_ne hj, hsame i j hj]
  have hcol : Q'.updateCol j₀ (Q'.col j₀) = Q' := by
    ext i j
    by_cases hj : j = j₀
    · subst j
      rw [Matrix.updateCol_self, Matrix.col_apply]
    · rw [Matrix.updateCol_ne hj]
  have hdet : B.det = c * A.det := markedColumnUpdate_det A i₀ u hA
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  change B.det * Q'.det = A.det * (Q.updateCol j₀ (c • Q'.col j₀)).det
  rw [hdet, hreplace, Matrix.det_updateCol_smul, hcol]
  ring

/-- The exact effective matrix of a square bordered basis. The basis is eliminated
without changing the coordinate spaces of either type of port. -/
theorem markedBordered_det {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (U : Matrix I J K) (W : Matrix J I K) (Z : Matrix J J K)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A U W Z).det = A.det * (Z - W * A⁻¹ * U).det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- A genuine terminal change of the generic basis and its top border only changes
one effective row. A row that annihilates the inverse terminal selector is unchanged.
The multiplier is the actual ratio of the two basis determinants. -/
theorem markedBorderedRowUpdate_det {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (U : Matrix I J K) (W W' : Matrix J I K) (Z Z' : Matrix J J K)
    (e p : I → K) (β : J → K) (i₀ : J)
    (hA : A.det ≠ 0) (hB : (A + Matrix.vecMulVec e p).det ≠ 0)
    (hW : ∀ i, i ≠ i₀ → W'.row i = W.row i)
    (hZ : ∀ i j, i ≠ i₀ → Z' i j = Z i j)
    (hAnn : ∀ i, i ≠ i₀ → W.row i ⬝ᵥ (A⁻¹ *ᵥ e) = 0) :
    let B := A + Matrix.vecMulVec e p
    let U' := U + Matrix.vecMulVec e β
    let Q := Z - W * A⁻¹ * U
    let Q' := Z' - W' * B⁻¹ * U'
    (Matrix.fromBlocks B U' W' Z').det =
      A.det * (Q.updateRow i₀ ((B.det / A.det) • Q'.row i₀)).det := by
  intro B U' Q Q'
  have hsame (i j : J) (hi : i ≠ i₀) : Q i j = Q' i j := by
    let x := B⁻¹ *ᵥ U'.col j
    have hBx : B *ᵥ x = U'.col j := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
        Matrix.one_mulVec]
    have hU' : U'.col j = U.col j + β j • e := by
      ext k
      change U k j + e k * β j = U k j + β j * e k
      rw [mul_comm (e k)]
    have hAx : A *ᵥ x + (p ⬝ᵥ x) • e = U.col j + β j • e := by
      rw [← hU', ← hBx]
      change _ = (A + Matrix.vecMulVec e p) *ᵥ x
      rw [Matrix.add_mulVec, column_rankOne_action]
    have hx : A⁻¹ *ᵥ U.col j = x + ((p ⬝ᵥ x) - β j) • (A⁻¹ *ᵥ e) := by
      have ha : U.col j = A *ᵥ x + ((p ⬝ᵥ x) - β j) • e := by
        rw [sub_smul, ← add_sub_assoc, hAx, add_sub_cancel_right]
      rw [ha, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
    change (Z - W * A⁻¹ * U) i j = (Z' - W' * B⁻¹ * U') i j
    rw [markedSchurResponse_apply A U W Z i j, markedSchurResponse_apply B U' W' Z' i j,
      hZ i j hi, hW i hi, hx, dotProduct_add, dotProduct_smul, hAnn i hi, smul_zero, add_zero]
  have hreplace : Q.updateRow i₀ ((B.det / A.det) • Q'.row i₀) =
      Q'.updateRow i₀ ((B.det / A.det) • Q'.row i₀) := by
    ext i j
    by_cases hi : i = i₀
    · subst i
      rw [Matrix.updateRow_self, Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi, hsame i j hi]
  have hrow : Q'.updateRow i₀ (Q'.row i₀) = Q' := by
    ext i j
    by_cases hi : i = i₀
    · subst i
      rw [Matrix.updateRow_self, Matrix.row_apply]
    · rw [Matrix.updateRow_ne hi]
  rw [markedBordered_det B U' W' Z' hB, hreplace, Matrix.det_updateRow_smul, hrow]
  change B.det * Q'.det = A.det * ((B.det / A.det) * Q'.det)
  field_simp [hA]

/-- If the terminal slot is itself a raw port, the basis does not change. Only the
corresponding effective row has to be replaced. -/
theorem markedBorderedRawRowUpdate_det {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (U : Matrix I J K) (W W' : Matrix J I K) (Z Z' : Matrix J J K)
    (i₀ : J) (hA : A.det ≠ 0)
    (hW : ∀ i, i ≠ i₀ → W'.row i = W.row i)
    (hZ : ∀ i j, i ≠ i₀ → Z' i j = Z i j) :
    let Q := Z - W * A⁻¹ * U
    let Q' := Z' - W' * A⁻¹ * U
    (Matrix.fromBlocks A U W' Z').det = A.det * (Q.updateRow i₀ (Q'.row i₀)).det := by
  intro Q Q'
  rw [markedBordered_det A U W' Z' hA]
  change A.det * Q'.det = _
  congr 2
  ext i j
  by_cases hi : i = i₀
  · subst i
    rw [Matrix.updateRow_self, Matrix.row_apply]
  · rw [Matrix.updateRow_ne hi]
    change (Z' - W' * A⁻¹ * U) i j = (Z - W * A⁻¹ * U) i j
    rw [markedSchurResponse_apply, markedSchurResponse_apply, hW i hi, hZ i j hi]

end MarkedEndpointElimination

section MarkedWholeNormalization

open MvPolynomial

private theorem weighted_aeval_scale (z : PhysicalCoframeField)
    (b : ℕ+ → PhysicalCoframeField) {P : SkewGluing.Lambda} {d : ℕ}
    (h : IsWeightedHomogeneous SkewGluing.degWeight P d) :
    aeval (fun j : ℕ+ => z ^ (j : ℕ) * b j) P = z ^ d * aeval b P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hweight := h (mem_support_iff.mp he)
  have hpow : e.prod (fun j m => (z ^ (j : ℕ)) ^ m) = z ^ d := by
    unfold Finsupp.prod
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa only [Finsupp.weight_apply, Finsupp.sum, SkewGluing.degWeight, smul_eq_mul, mul_comm]
      using hweight
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [mul_pow, Finsupp.prod_mul, hpow]
  ring

/-- The product `A B C` of the three physical normalizer functions of the literal Mark. -/
noncomputable def markedCapNormalizer (η : SkewGluing.MarkedInner) : PhysicalCoframeField :=
  algebraMap SkewGluing.Lambda PhysicalCoframeField
    (SkewMarkedFactor.normalizerRow η * SkewMarkedFactor.normalizerColumn η *
      SkewMarkedFactor.normalizerDiagonal η)

private theorem markedCapNormalizer_ne_zero {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    markedCapNormalizer η ≠ 0 := by
  obtain ⟨hA, hB, hC⟩ := SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal
  exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField)).2
    (mul_ne_zero (mul_ne_zero hA hB) hC)

/-- The coarse alphabet for the boundary normalization, expressed by the existing complete
composition map at scale `(A B C)⁻¹`. The ring has no independent unit variable. -/
noncomputable def markedCapAlphabet (η : SkewGluing.MarkedInner) :
    SkewGluing.Lambda →ₐ[ℚ] PhysicalCoframeField :=
  aeval fun j : ℕ+ => (markedCapNormalizer η)⁻¹ ^ (j : ℕ) *
    algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewMarkedFactor.compositionMap η (X j))

theorem markedCapAlphabet_of_weight {η : SkewGluing.MarkedInner} {P : SkewGluing.Lambda}
    {d : ℕ} (h : IsWeightedHomogeneous SkewGluing.degWeight P d) :
    markedCapAlphabet η P = (markedCapNormalizer η)⁻¹ ^ d *
      algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewMarkedFactor.compositionMap η P) := by
  let φ := (IsScalarTower.toAlgHom ℚ SkewGluing.Lambda PhysicalCoframeField).comp
    (SkewMarkedFactor.compositionMap η)
  have he : φ = MvPolynomial.aeval (fun j : ℕ+ => φ (X j)) := MvPolynomial.aeval_unique φ
  change MvPolynomial.aeval (fun j : ℕ+ => (markedCapNormalizer η)⁻¹ ^ (j : ℕ) * φ (X j)) P =
    (markedCapNormalizer η)⁻¹ ^ d * φ P
  rw [weighted_aeval_scale _ _ h, ← he]

/-- At a positive index the normalized generator is the entire actual marked row
whole divided by `A (B C)^j`, with the two marked factors left as whole functions. -/
theorem markedCapAlphabet_generator {η : SkewGluing.MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
    let A := f (SkewMarkedFactor.normalizerRow η)
    let B := f (SkewMarkedFactor.normalizerColumn η)
    let C := f (SkewMarkedFactor.normalizerDiagonal η)
    markedCapAlphabet η (X j) =
      f (SkewGluing.cellSchur (SkewMarkedFactor.rowComposite η j)) /
        (A * (B * C) ^ (j : ℕ)) := by
  intro f A B C
  obtain ⟨hA, hB, hC⟩ := SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal
  have hf := IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField
  have hA₀ : A ≠ 0 := (map_ne_zero_iff f hf).2 hA
  have hB₀ : B ≠ 0 := (map_ne_zero_iff f hf).2 hB
  have hC₀ : C ≠ 0 := (map_ne_zero_iff f hf).2 hC
  have hAp : A ^ (j : ℕ) = A ^ ((j : ℕ) - 1) * A := by
    rw [← pow_succ]
    congr 1
    have := j.pos
    omega
  unfold markedCapAlphabet
  rw [MvPolynomial.aeval_X, SkewMarkedFactor.compositionMap_X, SkewMarkedFactor.modifiedGen,
    map_mul, map_pow]
  have hn : markedCapNormalizer η = A * (B * C) := by
    simp only [markedCapNormalizer, map_mul, f, A, B, C, mul_assoc]
  rw [hn, inv_pow, mul_pow, hAp]
  field_simp; rfl

private noncomputable def liftPhysicalAlg (φ : SkewGluing.Lambda →ₐ[ℚ] SkewGluing.Lambda)
    (hφ : Function.Injective φ) : PhysicalCoframeField →+* PhysicalCoframeField :=
  IsFractionRing.lift
    (g := (algebraMap SkewGluing.Lambda PhysicalCoframeField).comp φ.toRingHom)
    ((IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField).comp hφ)

private theorem liftPhysicalAlg_algebraMap
    (φ : SkewGluing.Lambda →ₐ[ℚ] SkewGluing.Lambda) (hφ : Function.Injective φ)
    (P : SkewGluing.Lambda) :
    liftPhysicalAlg φ hφ (algebraMap SkewGluing.Lambda PhysicalCoframeField P) =
      algebraMap SkewGluing.Lambda PhysicalCoframeField (φ P) := by
  unfold liftPhysicalAlg
  rw [IsFractionRing.lift_algebraMap]; rfl

private theorem physicalMap_ext {φ ψ : SkewGluing.Lambda →+* PhysicalCoframeField}
    (h : ∀ k : ℕ+, φ (X k) = ψ (X k)) : φ = ψ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (eq_ratCast (φ.comp MvPolynomial.C) r).trans
      (eq_ratCast (ψ.comp MvPolynomial.C) r).symm
  · exact h

set_option maxHeartbeats 1000000 in
/-- The normalized coarse alphabet is faithful on the entire physical ring. The low
normalizer is fixed by both pivot substitutions; the second one undoes the normalization
of each physical pivot without adjoining a unit or imposing a weighted-degree restriction. -/
theorem markedCapAlphabet_injective {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    Function.Injective (markedCapAlphabet η) := by
  let p := SkewRibbonPeriod.periodPNat η hη
  let w := η.width
  let pv : ℕ+ → ℕ+ := SkewRibbonPeriod.pv p w
  let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
  let z := SkewMarkedFactor.normalizerRow η * SkewMarkedFactor.normalizerColumn η *
    SkewMarkedFactor.normalizerDiagonal η
  have hz : f z ≠ 0 := markedCapNormalizer_ne_zero hη
  have hz₀ : z ≠ 0 := fun e => hz (by rw [e, map_zero])
  have hlow : z ∈ supported ℚ {k : ℕ+ | (k : ℕ) < (p : ℕ)} := by
    obtain ⟨hA, hB, hC⟩ := SkewRibbonPeriod.normalizers_mem_supported hη
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hA hB) hC
  have hzdegree (k : ℕ+) (hk : (p : ℕ) ≤ (k : ℕ)) : z.degreeOf k = 0 :=
    SkewRibbonPeriod.degreeOf_eq_zero_of_notMem_supported hlow
      (fun h : (k : ℕ) < p => (not_lt_of_ge hk) h)
  have hp (j : ℕ+) : (p : ℕ) ≤ (pv j : ℕ) :=
    (Nat.le_add_right (p : ℕ) w).trans (SkewRibbonPeriod.le_pv p w j)
  let y : ℕ+ → SkewGluing.Lambda := fun j => SkewMarkedFactor.compositionMap η (X j)
  let a : ℕ+ → SkewGluing.Lambda := fun j => z ^ (j : ℕ) * X (pv j)
  let G := SkewRibbonPeriod.pivotSub p w y
  let A := SkewRibbonPeriod.pivotSub p w a
  obtain ⟨hdiag, hoff⟩ := SkewRibbonPeriod.freshPivotCoefficient hη
  have hG : Function.Injective G := SkewRibbonPeriod.pivotSub_injective hdiag hoff
  have hA : Function.Injective A := by
    apply SkewRibbonPeriod.pivotSub_injective
    · intro j
      change (z ^ (j : ℕ) * X (pv j)).degreeOf (pv j) = _
      rw [degreeOf_mul_eq (pow_ne_zero _ hz₀) (MvPolynomial.X_ne_zero _),
        degreeOf_pow_eq _ _ _ hz₀, hzdegree _ (hp j), degreeOf_X_self, mul_zero, zero_add]
    · intro j k hk
      change (z ^ (j : ℕ) * X (pv j)).degreeOf k = _
      rw [degreeOf_mul_eq (pow_ne_zero _ hz₀) (MvPolynomial.X_ne_zero _),
        degreeOf_pow_eq _ _ _ hz₀, hzdegree _ ((hp j).trans hk.le)]
      have hne : k ≠ pv j := ne_of_gt hk
      simp [degreeOf_X, hne]
  have hfix (y' : ℕ+ → SkewGluing.Lambda) : SkewRibbonPeriod.pivotSub p w y' z = z :=
    SkewRibbonPeriod.aeval_eq_self_of_mem_supported
      (fun k hk => SkewRibbonPeriod.pivotFamily_of_lt p w y' hk) hlow
  have hGX (j : ℕ+) : G (X (pv j)) = y j := by
    change (SkewRibbonPeriod.pivotSub p w y) (X (SkewRibbonPeriod.pv p w j)) = _
    rw [SkewRibbonPeriod.pivotSub, MvPolynomial.aeval_X, SkewRibbonPeriod.pivotFamily_pv]
  have hAX (j : ℕ+) : A (X (pv j)) = a j := by
    change (SkewRibbonPeriod.pivotSub p w a) (X (SkewRibbonPeriod.pv p w j)) = _
    rw [SkewRibbonPeriod.pivotSub, MvPolynomial.aeval_X, SkewRibbonPeriod.pivotFamily_pv]
  let T : SkewGluing.Lambda →ₐ[ℚ] PhysicalCoframeField :=
    MvPolynomial.aeval fun j : ℕ+ => (f z)⁻¹ ^ (j : ℕ) * f (X (pv j))
  have hT (j : ℕ+) : T (X j) = (f z)⁻¹ ^ (j : ℕ) * f (X (pv j)) :=
    MvPolynomial.aeval_X _ _
  let φ := liftPhysicalAlg G hG
  let ψ := liftPhysicalAlg A hA
  have hl (j : ℕ+) : ψ (T (X j)) = f (X (pv j)) := by
    rw [hT, map_mul, map_pow, map_inv₀]
    change (liftPhysicalAlg A hA (f z))⁻¹ ^ (j : ℕ) *
      liftPhysicalAlg A hA (f (X (pv j))) = _
    rw [liftPhysicalAlg_algebraMap, liftPhysicalAlg_algebraMap, hfix a, hAX]
    change (f z)⁻¹ ^ (j : ℕ) * f (z ^ (j : ℕ) * X (pv j)) = _
    have he : f (z ^ (j : ℕ) * X (pv j)) = (f z) ^ (j : ℕ) * f (X (pv j)) := by
      rw [f.map_mul, f.map_pow]
    rw [he, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]
  let V := f.comp (SkewRibbonPeriod.pivotEmb p w).toRingHom
  have hTV : ψ.comp T.toRingHom = V := by
    apply physicalMap_ext
    intro j
    change ψ (T (X j)) = f ((SkewRibbonPeriod.pivotEmb p w) (X j))
    rw [hl, SkewRibbonPeriod.pivotEmb, MvPolynomial.rename_X]
  have hTin : Function.Injective T := by
    intro P Q h
    have he : (ψ.comp T.toRingHom) P = (ψ.comp T.toRingHom) Q := congrArg ψ h
    rw [hTV] at he
    exact SkewRibbonPeriod.pivotEmb_injective
      ((IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField) he)
  have hφ : φ.comp T.toRingHom = (markedCapAlphabet η).toRingHom := by
    apply physicalMap_ext
    intro j
    change φ (T (X j)) = markedCapAlphabet η (X j)
    rw [hT, map_mul, map_pow, map_inv₀]
    change (liftPhysicalAlg G hG (f z))⁻¹ ^ (j : ℕ) *
      liftPhysicalAlg G hG (f (X (pv j))) = _
    rw [liftPhysicalAlg_algebraMap, liftPhysicalAlg_algebraMap, hfix y, hGX]
    unfold markedCapAlphabet
    rw [MvPolynomial.aeval_X]; rfl
  change Function.Injective (markedCapAlphabet η).toRingHom
  rw [← hφ]
  exact (RingHom.injective φ).comp hTin

/-- The exact normalized alphabet extends to the entire physical fraction field. -/
noncomputable def markedCapFieldMap {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    PhysicalCoframeField →+* PhysicalCoframeField :=
  IsFractionRing.lift (g := (markedCapAlphabet η).toRingHom) (markedCapAlphabet_injective hη)

theorem markedCapFieldMap_algebraMap {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (P : SkewGluing.Lambda) :
    markedCapFieldMap hη (algebraMap SkewGluing.Lambda PhysicalCoframeField P) =
      markedCapAlphabet η P := by
  unfold markedCapFieldMap
  rw [IsFractionRing.lift_algebraMap]; rfl

private theorem markedCapParentScalar_closed {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (O : SkewGluing.Diagram) :
    let f := algebraMap SkewGluing.Lambda PhysicalCoframeField
    let A := f (SkewMarkedFactor.normalizerRow η)
    let B := f (SkewMarkedFactor.normalizerColumn η)
    let C := f (SkewMarkedFactor.normalizerDiagonal η)
    markedCapNormalizer η ^ O.card / f (SkewMarkedFactor.fullNormalizer η O) =
      (-1 : PhysicalCoframeField) ^ SkewMarkedFactor.signExponent η O *
        A ^ SkewGluing.numRows O * B ^ SkewGluing.numCols O * C ^ SkewGluing.span O := by
  intro f A B C
  have hf₀ : f (SkewMarkedFactor.fullNormalizer η O) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField)).2
      (SkewMarkedFactor.fullNormalizer_ne_zero hη O)
  have hr : SkewGluing.numRows O ≤ O.card := Finset.card_image_le
  have hc : SkewGluing.numCols O ≤ O.card := by
    rw [SkewGluing.numCols_eq_card_image_snd]
    exact Finset.card_image_le
  have hm : SkewGluing.span O ≤ O.card := Finset.card_image_le
  have split (a : PhysicalCoframeField) {k : ℕ} (hk : k ≤ O.card) :
      a ^ O.card = a ^ k * a ^ (O.card - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  let σ := (-1 : PhysicalCoframeField) ^ SkewMarkedFactor.signExponent η O
  have hsign : σ * σ = 1 := by
    unfold σ
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  apply (div_eq_iff hf₀).2
  have hfull : f (SkewMarkedFactor.fullNormalizer η O) =
      σ * (A ^ (O.card - SkewGluing.numRows O) * B ^ (O.card - SkewGluing.numCols O) *
        C ^ (O.card - SkewGluing.span O)) := by
    simp only [SkewMarkedFactor.fullNormalizer, SkewMarkedFactor.normalizationFactor,
      map_mul, map_pow, map_neg, map_one, σ, A, B, C]
  have hn : markedCapNormalizer η = A * B * C := by
    simp only [markedCapNormalizer, map_mul, f, A, B, C]
  rw [hfull, hn, mul_pow, mul_pow, split A hr, split B hc, split C hm]
  change _ = σ * _ * _ * _ * (σ * (_ * _ * _))
  linear_combination -(A ^ SkewGluing.numRows O * A ^ (O.card - SkewGluing.numRows O) *
    (B ^ SkewGluing.numCols O * B ^ (O.card - SkewGluing.numCols O)) *
    (C ^ SkewGluing.span O * C ^ (O.card - SkewGluing.span O))) * hsign

/-- The signed and normalized entire whole on an actual legal Mark. This is the whole
identity needed for the capped responses; it does not assert either capped identity. -/
theorem markedCapAlphabet_whole {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O) :
    algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewGluing.cellSchur (η.compose O)) =
      (markedCapNormalizer η ^ O.card /
        algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewMarkedFactor.fullNormalizer η O)) *
        markedCapAlphabet η (SkewGluing.cellSchur O) := by
  have h₀ : markedCapNormalizer η ^ O.card ≠ 0 :=
    pow_ne_zero _ (markedCapNormalizer_ne_zero hη)
  have h₁ : algebraMap SkewGluing.Lambda PhysicalCoframeField
      (SkewMarkedFactor.fullNormalizer η O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda PhysicalCoframeField)).2
      (SkewMarkedFactor.fullNormalizer_ne_zero hη O)
  rw [markedCapAlphabet_of_weight (SkewGluing.isWeightedHomogeneous_cellSchur hO.1),
    SkewMarkedFactor.compositionMap_cellSchur hη hO, map_mul, inv_pow]
  field_simp [h₀, h₁]

/-- Rotation of the complete Mark preserves the normalized coarse alphabet. -/
theorem markedCapAlphabet_rotate {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    markedCapAlphabet η.rotate = markedCapAlphabet η := by
  have hn : markedCapNormalizer η.rotate = markedCapNormalizer η := by
    unfold markedCapNormalizer SkewMarkedFactor.normalizerRow SkewMarkedFactor.normalizerColumn
      SkewMarkedFactor.normalizerDiagonal
    rw [SkewGluing.Plan.MarkedInner.cellSchur_W_rotate,
      SkewGluing.Plan.MarkedInner.cellSchur_hatMarkFin_rotate hη.1 hη.2.2.1,
      SkewGluing.Plan.MarkedInner.cellSchur_hatMiddleFin_rotate]
  unfold markedCapAlphabet
  rw [hn, SkewMarkedFactor.compositionMap_rotate]

theorem markedCapFieldMap_rotate {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    markedCapFieldMap (SkewGluing.MarkedInner.isLegal_rotate hη) = markedCapFieldMap hη := by
  apply IsFractionRing.ringHom_ext (A := SkewGluing.Lambda)
  intro P
  rw [markedCapFieldMap_algebraMap, markedCapFieldMap_algebraMap, markedCapAlphabet_rotate hη]

private theorem rotate_markedRowCells_translate (η : SkewGluing.MarkedInner)
    {j : ℕ} (hj : 0 < j) :
    SkewGluing.rotate (markedRowCells η j) =
      SkewGluing.translate (η.rotate.outerShift (0, 1 - (j : ℤ))) (markedRowCells η.rotate j) := by
  have hn : (SkewGluing.rowCells 0 (j : ℤ)).Nonempty :=
    SkewGluing.rowCells_nonempty (by exact_mod_cast hj)
  change SkewGluing.rotate (η.compose (SkewGluing.rowCells 0 (j : ℤ))) = _
  rw [← SkewGluing.MarkedInner.rotate_compose hn η, rotate_rowCells]
  exact SkewGluing.MarkedInner.compose_translate_outer _ hn η.rotate

theorem markedRowHeadFactor_rotate {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) :
    markedRowHeadFactor η.rotate j = markedRowHeadFactor η j := by
  have hD := markedRowCells_connected (SkewGluing.MarkedInner.isLegal_rotate hη) hj
  have hh := cellPhysicalHead_rotate (markedRowCells_connected hη hj)
  rw [rotate_markedRowCells_translate η hj] at hh
  have he (D : SkewGluing.Diagram) (hD : SkewGluing.IsConnectedSkew D) (v : ℤ × ℤ) :
      cellPhysicalHead (SkewGluing.translate v D) = cellPhysicalHead D := by
    unfold cellPhysicalHead
    rw [SkewGluing.cellProfile_translate hD v]
  rw [he _ hD] at hh
  unfold markedRowHeadFactor markedRowDenominator
  rw [hh]
  unfold SkewMarkedFactor.normalizerRow SkewMarkedFactor.normalizerColumn
    SkewMarkedFactor.normalizerDiagonal
  rw [SkewGluing.Plan.MarkedInner.cellSchur_W_rotate,
    SkewGluing.Plan.MarkedInner.cellSchur_hatMarkFin_rotate hη.1 hη.2.2.1,
    SkewGluing.Plan.MarkedInner.cellSchur_hatMiddleFin_rotate]

/-- The actual left stream is the right stream of the rotated Mark, with no rescaling
of the physical rows or the complete finite heads. -/
theorem markedRowCap_rotate_right {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) (t : ℕ) :
    markedRowCap η.rotate j t false = markedRowCap η j t true := by
  have hD := markedRowCells_connected (SkewGluing.MarkedInner.isLegal_rotate hη) hj
  have h := congrArg cellPhysicalCoframe (rotate_markedRowCells_translate η hj)
  rw [cellPhysicalCoframe_translate hD] at h
  have hs : SkewGluing.span (markedRowCells η.rotate j) = SkewGluing.span (markedRowCells η j) := by
    rw [markedRowCells_span (SkewGluing.MarkedInner.isLegal_rotate hη) hj,
      markedRowCells_span hη hj, SkewGluing.MarkedInner.period_rotate, SkewGluing.MarkedInner.width_rotate]
  unfold markedRowCap
  rw [hs]
  change PowerSeries.coeff _ (seriesOf physicalCoframeLetters *
      (cellPhysicalCoframe (markedRowCells η.rotate j) : PowerSeries PhysicalCoframeField)) =
    PowerSeries.coeff _ (seriesOf physicalCoframeLetters *
      (cellPhysicalCoframe (SkewGluing.rotate (markedRowCells η j)) : PowerSeries PhysicalCoframeField))
  rw [h]

end MarkedWholeNormalization

section MarkedCalibration

/-- The actual row calibration has precisely the same generic flags as the original marked
composition on its whole closed span. The variable slots remain the two actual native ports.
Both statements include the first and final partial blocks and the physical mixed copies. -/
theorem markedRowCalibration_flags {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {O : SkewGluing.Diagram}
    (hO : SkewGluing.IsConnectedSkew O) :
    let R := SkewGluing.rowCells 0 (SkewGluing.span O : ℤ)
    let F := η.compose O
    let M := η.compose R
    (∀ x : ℤ, 0 ≤ x → x ≤ (SkewGluing.span F : ℤ) →
      (x % η.period ∉ SkewGluing.holesB η.case s t → SkewGluing.Xw F x = SkewGluing.Xw M x) ∧
      (x % η.period ∉ SkewGluing.holesA η.case s t → SkewGluing.Yw F x = SkewGluing.Yw M x)) ∧
    ∀ j : ℤ, 0 ≤ j → j ≤ (SkewGluing.span O : ℤ) →
      SkewGluing.portDecode η.case s t η.period F j = (SkewGluing.Xw O j, SkewGluing.Yw O j) ∧
      SkewGluing.portDecode η.case s t η.period M j = (SkewGluing.Xw R j, SkewGluing.Yw R j) := by
  intro R F M
  have hm : 0 < SkewGluing.span O := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hR : SkewGluing.IsConnectedSkew R :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hRspan : SkewGluing.span R = SkewGluing.span O := SkewMarkedFactor.span_rowCells'
  have hf : (SkewGluing.span F : ℤ) = (SkewGluing.span M : ℤ) := by
    change (SkewGluing.span (η.compose O) : ℤ) = (SkewGluing.span (η.compose R) : ℤ)
    rw [SkewGluing.MarkedInner.span_compose hO hη, SkewGluing.MarkedInner.span_compose hR hη, hRspan]
  refine ⟨?_, ?_⟩
  · intro x hx0 hxN
    have h₁ := hη.compose_native hph hτ hO x hx0 hxN
    have h₂ := hη.compose_native hph hτ hR x hx0 (hxN.trans_eq hf)
    rw [hRspan] at h₂
    exact ⟨fun hh => (h₁.1 hh).trans (h₂.1 hh).symm, fun hh => (h₁.2 hh).trans (h₂.2 hh).symm⟩
  · intro j hj0 hjN
    exact ⟨hη.compose_ports hph hO j hj0 hjN, hη.compose_ports hph hR j hj0 (by rwa [hRspan])⟩

private theorem betaX_iff_closedWord {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ (SkewGluing.span D : ℤ)) :
    k ∈ SkewRibbonPeriod.betaX D ↔ SkewGluing.Xw D k = 1 := by
  have hpos := SkewGluing.span_pos hD
  rw [SkewRibbonPeriod.betaX_iff_word hD]
  by_cases h₀ : k = 0
  · subst k
    simp [SkewGluing.Xw_zero, show (0 : ℤ) ≠ (SkewGluing.span D : ℤ) by omega]
  by_cases htop : k = (SkewGluing.span D : ℤ)
  · subst k
    simp [SkewGluing.Xw_span hpos]
  rw [SkewGluing.Xw_of_mem (by omega) (by omega)]
  simp [htop, show 1 ≤ k by omega, show k < (SkewGluing.span D : ℤ) by omega]

private theorem betaY_iff_closedWord {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ (SkewGluing.span D : ℤ)) :
    k ∈ SkewRibbonPeriod.betaY D ↔ SkewGluing.Yw D k = 1 := by
  have hpos := SkewGluing.span_pos hD
  rw [SkewRibbonPeriod.betaY_iff_word hD]
  by_cases h₀ : k = 0
  · subst k
    simp [SkewGluing.Yw_zero]
  by_cases htop : k = (SkewGluing.span D : ℤ)
  · subst k
    simp [SkewGluing.Yw_span hpos, show SkewGluing.span D ≠ 0 by omega]
  rw [SkewGluing.Yw_of_mem (by omega) (by omega)]
  simp [h₀, show 1 ≤ k by omega, show k < (SkewGluing.span D : ℤ) by omega]

/-- Agreement of directed coframe coefficients through an interior index recovers
both actual closed flags there. The two diagrams may have different ranks or spans. -/
theorem cell_words_eq_of_coframe_prefix {D E : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (hE : SkewGluing.IsConnectedSkew E)
    {k : ℕ} (hkD : k < SkewGluing.span D) (hkE : k < SkewGluing.span E)
    (h : ∀ i ≤ k, (cellPhysicalCoframe D).coeff i = (cellPhysicalCoframe E).coeff i) :
    SkewGluing.Xw D k = SkewGluing.Xw E k ∧ SkewGluing.Yw D k = SkewGluing.Yw E k := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, SkewGluing.Xw_zero, SkewGluing.Yw_zero, and_self]
  have hco (i : ℕ) (hi : i ≤ k) :
      (coframe (profileBetaDiagram (SkewGluing.cellProfile D).2)).coeff i =
      (coframe (profileBetaDiagram (SkewGluing.cellProfile E).2)).coeff i := by
    have he := congrArg physicalEmbed (h i hi)
    simpa only [cellPhysicalCoframe, ← Polynomial.coeff_map, physicalCoframe_map] using he
  obtain ⟨hy, hx⟩ := low_native_flags
    (profileBetaDiagram_connected (SkewGluing.cellProfile D).2)
    (profileBetaDiagram_connected (SkewGluing.cellProfile E).2)
    (Nat.pos_of_ne_zero hk) ((native_profile_span hD).symm ▸ hkD)
    ((native_profile_span hE).symm ▸ hkE) hco
  rw [native_rowSet_of_betaX hD hkD, native_rowSet_of_betaX hE hkE,
    betaX_iff_closedWord hD (by positivity) (by exact_mod_cast hkD.le),
    betaX_iff_closedWord hE (by positivity) (by exact_mod_cast hkE.le)] at hx
  rw [native_colSet_of_betaY (Nat.pos_of_ne_zero hk), native_colSet_of_betaY (Nat.pos_of_ne_zero hk),
    betaY_iff_closedWord hD (by positivity) (by exact_mod_cast hkD.le),
    betaY_iff_closedWord hE (by positivity) (by exact_mod_cast hkE.le)] at hy
  constructor
  · rcases SkewGluing.Xw_bit hD (k := k) (by positivity) (by exact_mod_cast hkD.le) with h₀ | h₁
    · rcases SkewGluing.Xw_bit hE (k := k) (by positivity) (by exact_mod_cast hkE.le) with g₀ | g₁
      · exact h₀.trans g₀.symm
      · exact (zero_ne_one (h₀.symm.trans (hx.mpr g₁))).elim
    · exact h₁.trans (hx.mp h₁).symm
  · rcases SkewGluing.Yw_bit hD (k := k) (by positivity) (by exact_mod_cast hkD.le) with h₀ | h₁
    · rcases SkewGluing.Yw_bit hE (k := k) (by positivity) (by exact_mod_cast hkE.le) with g₀ | g₁
      · exact h₀.trans g₀.symm
      · exact (zero_ne_one (h₀.symm.trans (hy.mpr g₁))).elim
    · exact h₁.trans (hy.mp h₁).symm

private theorem card_filter_erase_cast (F : Finset ℤ) {x : ℤ} (hx : x ∈ F) (z : ℤ) :
    (((F.erase x).filter (· ≤ z)).card : ℤ) =
      ((F.filter (· ≤ z)).card : ℤ) - if x ≤ z then 1 else 0 := by
  have h : (F.erase x).filter (· ≤ z) = (F.filter (· ≤ z)).erase x := by
    ext y
    simp [and_left_comm, and_comm]
  rw [h]
  by_cases hle : x ≤ z
  · have hx' : x ∈ F.filter (· ≤ z) := Finset.mem_filter.mpr ⟨hx, hle⟩
    have hpos : 1 ≤ (F.filter (· ≤ z)).card := Finset.card_pos.mpr ⟨x, hx'⟩
    rw [Finset.card_erase_of_mem hx', Nat.cast_sub hpos, ite_eq_left hle, Nat.cast_one]
  · have hx' : x ∉ F.filter (· ≤ z) := by simp [hle]
    rw [Finset.erase_eq_of_notMem hx', ite_eq_right hle, sub_zero]

private theorem card_filter_insert_cast (F : Finset ℤ) {x : ℤ} (hx : x ∉ F) (z : ℤ) :
    (((insert x F).filter (· ≤ z)).card : ℤ) =
      ((F.filter (· ≤ z)).card : ℤ) + if x ≤ z then 1 else 0 := by
  by_cases hle : x ≤ z
  · have he : (insert x F).filter (· ≤ z) = insert x (F.filter (· ≤ z)) := by
      ext y
      by_cases h : y = x <;> simp [h, hle]
    rw [he, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1),
      Nat.cast_add, Nat.cast_one, ite_eq_left hle]
  · have he : (insert x F).filter (· ≤ z) = F.filter (· ≤ z) := by
      ext y
      by_cases h : y = x <;> simp [h, hle]
    rw [he, ite_eq_right hle, add_zero]

/-- The two complete generic lists, obtained from the actual one-row calibration by undoing
its two active endpoint operations. The other flags, including the final partial block, are
kept literally. -/
noncomputable def markedGenericFlags (η : SkewGluing.MarkedInner) (s t : ℤ) (m : ℕ) :
    Finset ℤ × Finset ℤ :=
  let M := markedRowCells η m
  let X := SkewRibbonPeriod.betaX M
  let Y := SkewRibbonPeriod.betaY M
  let x := (m : ℤ) * η.period + s
  match η.case with
  | .a => (X.erase x, Y.erase t)
  | .b => (insert t X, insert x Y)
  | .c => (insert t (X.erase x), Y)
  | .d => (X, insert x (Y.erase t))

set_option maxHeartbeats 1600000 in
/-- The finite generic lists are square, and their native height drops by exactly one on
`[t, m τ + s)` relative to the complete actual row calibration. This proof covers all
four typed flag operations; neither a positive raw nor a scalar unit is deleted otherwise. -/
theorem markedGenericFlags_height {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let (X, Y) := markedGenericFlags η s t m
    let M := markedRowCells η m
    X.card = Y.card ∧
    ∀ z : ℤ, SkewRibbonPeriod.height X Y z =
      SkewRibbonPeriod.height (SkewRibbonPeriod.betaX M) (SkewRibbonPeriod.betaY M) z -
        (if t ≤ z then 1 else 0) + (if (m : ℤ) * η.period + s ≤ z then 1 else 0) := by
  have hM : SkewGluing.IsConnectedSkew (markedRowCells η m) := markedRowCells_connected hη hm
  let R := SkewGluing.rowCells 0 (m : ℤ)
  let X := SkewRibbonPeriod.betaX (markedRowCells η m)
  let Y := SkewRibbonPeriod.betaY (markedRowCells η m)
  let x := (m : ℤ) * η.period + s
  have hR : SkewGluing.IsConnectedSkew R :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hmR : SkewGluing.span R = m := SkewMarkedFactor.span_rowCells'
  have hmM : (SkewGluing.span (markedRowCells η m) : ℤ) = (m : ℤ) * η.period + η.width := by
    have hp := SkewGluing.MarkedInner.span_compose hR hη
    rw [hmR] at hp
    exact hp
  have hbounds : 0 ≤ s ∧ s ≤ (η.width : ℤ) ∧ 0 ≤ t ∧ t < η.period := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, hs, hsw, ht, htw, _, _⟩
    · exact ⟨le_rfl, Int.natCast_nonneg _, le_rfl, hη.period_pos⟩
    · exact ⟨by omega, hsw, ht, htw.trans hη.2.2.1.2⟩
  have hmτ : η.period ≤ (m : ℤ) * η.period := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (m : ℤ) by omega) hη.period_pos.le
  have hx₀ : 0 ≤ x := by dsimp [x]; omega
  have hxN : x ≤ (SkewGluing.span (markedRowCells η m) : ℤ) := by dsimp [x]; omega
  have htN : t ≤ (SkewGluing.span (markedRowCells η m) : ℤ) := by omega
  have hXcards : X.card = Y.card := by
    unfold X Y SkewRibbonPeriod.betaX SkewRibbonPeriod.betaY
    rw [Finset.card_image_of_injective _ ((SkewGluing.cellProfile (markedRowCells η m)).2.xi_strictAnti.injective),
      Finset.card_image_of_injective _ ((SkewGluing.cellProfile (markedRowCells η m)).2.zeta_strictAnti.injective)]
  have hxOuter : SkewGluing.Xw R (m : ℤ) = 1 := by
    rw [← hmR]
    exact SkewGluing.Xw_span (SkewGluing.span_pos hR)
  have hxPort := congrArg Prod.fst
    (hη.compose_ports hph hR (m : ℤ) (Int.natCast_nonneg _) (by rw [hmR]))
  have htPort := congrArg Prod.snd
    (hη.compose_ports hph hR 0 le_rfl (by exact_mod_cast Nat.zero_le (SkewGluing.span R)))
  change (SkewGluing.portDecode η.case s t η.period (markedRowCells η m) (m : ℤ)).1 = _ at hxPort
  change (SkewGluing.portDecode η.case s t η.period (markedRowCells η m) 0).2 = _ at htPort
  have hxx : x ∈ X ↔ SkewGluing.Xw (markedRowCells η m) x = 1 :=
    betaX_iff_closedWord hM hx₀ hxN
  have hxy : x ∈ Y ↔ SkewGluing.Yw (markedRowCells η m) x = 1 :=
    betaY_iff_closedWord hM hx₀ hxN
  have htx : t ∈ X ↔ SkewGluing.Xw (markedRowCells η m) t = 1 :=
    betaX_iff_closedWord hM hbounds.2.2.1 htN
  have hty : t ∈ Y ↔ SkewGluing.Yw (markedRowCells η m) t = 1 :=
    betaY_iff_closedWord hM hbounds.2.2.1 htN
  cases he : η.case <;> simp only [markedGenericFlags, he]
  · simp only [he, SkewGluing.portDecode, hxOuter, SkewGluing.Yw_zero, zero_mul, zero_add]
      at hxPort htPort
    have hx : x ∈ X := hxx.2 hxPort
    have ht : t ∈ Y := hty.2 htPort
    change (X.erase x).card = (Y.erase t).card ∧ _
    refine ⟨by rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem ht, hXcards], fun z => ?_⟩
    change SkewRibbonPeriod.height (X.erase x) (Y.erase t) z =
      SkewRibbonPeriod.height X Y z - (if t ≤ z then 1 else 0) + (if x ≤ z then 1 else 0)
    unfold SkewRibbonPeriod.height
    rw [card_filter_erase_cast _ hx, card_filter_erase_cast _ ht]
    ring
  · simp only [he, SkewGluing.portDecode, hxOuter, SkewGluing.Yw_zero, zero_mul, zero_add]
      at hxPort htPort
    have hx : x ∉ Y := fun h => by have := hxy.1 h; dsimp [x] at this; omega
    have ht : t ∉ X := fun h => by have := htx.1 h; omega
    change (insert t X).card = (insert x Y).card ∧ _
    refine ⟨by rw [Finset.card_insert_of_notMem ht, Finset.card_insert_of_notMem hx, hXcards], fun z => ?_⟩
    change SkewRibbonPeriod.height (insert t X) (insert x Y) z =
      SkewRibbonPeriod.height X Y z - (if t ≤ z then 1 else 0) + (if x ≤ z then 1 else 0)
    unfold SkewRibbonPeriod.height
    rw [card_filter_insert_cast _ ht, card_filter_insert_cast _ hx]
    ring
  · simp only [he, SkewGluing.portDecode, hxOuter, SkewGluing.Yw_zero, zero_mul, zero_add]
      at hxPort htPort
    have hx : x ∈ X := hxx.2 hxPort
    have ht : t ∉ X.erase x := fun h => by
      have := htx.1 (Finset.mem_of_mem_erase h)
      omega
    have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hx⟩
    change (insert t (X.erase x)).card = Y.card ∧ _
    refine ⟨by rw [Finset.card_insert_of_notMem ht, Finset.card_erase_of_mem hx]; omega, fun z => ?_⟩
    change SkewRibbonPeriod.height (insert t (X.erase x)) Y z =
      SkewRibbonPeriod.height X Y z - (if t ≤ z then 1 else 0) + (if x ≤ z then 1 else 0)
    unfold SkewRibbonPeriod.height
    rw [card_filter_insert_cast _ ht, card_filter_erase_cast _ hx]
    ring
  · simp only [he, SkewGluing.portDecode, hxOuter, SkewGluing.Yw_zero, zero_mul, zero_add]
      at hxPort htPort
    have hx : x ∉ Y.erase t := fun h => by
      have := hxy.1 (Finset.mem_of_mem_erase h)
      dsimp [x] at this
      omega
    have ht : t ∈ Y := hty.2 htPort
    have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨t, ht⟩
    change X.card = (insert x (Y.erase t)).card ∧ _
    refine ⟨by rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem ht]; omega, fun z => ?_⟩
    change SkewRibbonPeriod.height X (insert x (Y.erase t)) z =
      SkewRibbonPeriod.height X Y z - (if t ≤ z then 1 else 0) + (if x ≤ z then 1 else 0)
    unfold SkewRibbonPeriod.height
    rw [card_filter_insert_cast _ hx, card_filter_erase_cast _ ht]
    ring

private theorem nativeProfile_height_nonnegative {r : ℕ} (P : SkewGluing.Profile r) (z : ℤ) :
    0 ≤ SkewRibbonPeriod.height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) z := by
  by_cases h₀ : 0 ≤ z
  · by_cases hn : z < P.xi 0
    · exact (SkewRibbonPeriod.height_pos_of_profile P h₀ hn).le
    · have hx (i : Fin (r + 1)) : ¬ z < P.xi i :=
        not_lt_of_ge ((P.xi_strictAnti.antitone (Fin.zero_le i)).trans (not_lt.mp hn))
      have hy (i : Fin (r + 1)) : ¬ z < P.zeta i := by
        have h := P.xi_sub_zeta i
        have hp : (0 : ℤ) < P.r i := by exact_mod_cast P.r_pos i
        have hh := hx i
        omega
      rw [SkewRibbonPeriod.height_image P.xi_strictAnti P.zeta_strictAnti]
      simp [hx, hy]
  · have hx (i : Fin (r + 1)) : z < P.xi i := (lt_of_not_ge h₀).trans (P.xi_pos i)
    have hy (i : Fin (r + 1)) : z < P.zeta i := (lt_of_not_ge h₀).trans_le (P.zeta_nonneg i)
    rw [SkewRibbonPeriod.height_image P.xi_strictAnti P.zeta_strictAnti]
    simp [hx, hy]

/-- The finite generic flags of an actual Mark have weakly feasible height at every
coordinate, including the two truncated ends of the basis. -/
theorem markedGenericFlags_height_nonnegative {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) (z : ℤ) :
    0 ≤ SkewRibbonPeriod.height (markedGenericFlags η s t m).1 (markedGenericFlags η s t m).2 z := by
  let M := markedRowCells η m
  let P := (SkewGluing.cellProfile M).2
  have hM : SkewGluing.IsConnectedSkew M := markedRowCells_connected hη hm
  have hs : s ≤ (η.width : ℤ) ∧ 0 ≤ t := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, _, hs, ht, _, _, _⟩
    · exact ⟨Int.natCast_nonneg _, le_rfl⟩
    · exact ⟨hs, ht⟩
  have hN : P.xi 0 = (m : ℤ) * η.period + η.width := by
    have e : (SkewGluing.span M : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hM
    rw [← e, markedRowCells_span hη hm]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
  have hg := (markedGenericFlags_height hη hph hm).2 z
  change SkewRibbonPeriod.height (markedGenericFlags η s t m).1 (markedGenericFlags η s t m).2 z =
    SkewRibbonPeriod.height (SkewRibbonPeriod.betaX M) (SkewRibbonPeriod.betaY M) z -
      (if t ≤ z then 1 else 0) + (if (m : ℤ) * η.period + s ≤ z then 1 else 0) at hg
  rw [hg]
  have hb : 0 ≤ SkewRibbonPeriod.height (SkewRibbonPeriod.betaX M) (SkewRibbonPeriod.betaY M) z :=
    nativeProfile_height_nonnegative P z
  by_cases ht : t ≤ z <;> by_cases hx : (m : ℤ) * η.period + s ≤ z
  · rw [ite_eq_left ht, ite_eq_left hx]
    omega
  · rw [ite_eq_left ht, ite_eq_right hx]
    have hp : 0 < SkewRibbonPeriod.height (SkewRibbonPeriod.betaX M) (SkewRibbonPeriod.betaY M) z :=
      SkewRibbonPeriod.height_pos_of_profile P (hs.2.trans ht) (by rw [hN]; omega)
    omega
  · rw [ite_eq_right ht, ite_eq_left hx]
    omega
  · simpa [ht, hx] using hb

/-- A finite physical flag set has a strictly descending enumeration. -/
theorem exists_beta_enumeration (S : Finset ℤ) {n : ℕ} (h : S.card = n) :
    ∃ P : Fin n → ℤ, StrictAnti P ∧ Finset.univ.image P = S := by
  let e : Fin n ≃o S := S.orderIsoOfFin h
  let P : Fin n → ℤ := fun i => (e i.rev).1
  have hmono : StrictAnti P := fun _ _ h => e.strictMono (Fin.rev_lt_rev.mpr h)
  refine ⟨P, hmono, ?_⟩
  ext j
  constructor
  · rintro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (e i.rev).2
  · intro hj
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
    change (e i.rev.rev).val = j
    rw [Fin.rev_rev]
    exact congrArg Subtype.val hi

/-- The complete generic basis is genuinely nonsingular for an actual legal Mark. The
matrix is indexed by the two decreasing enumerations of the literal baseline flags. -/
theorem exists_markedGenericFlags_basis {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (X Y : Fin n → ℤ), StrictAnti X ∧ StrictAnti Y ∧
      Finset.univ.image X = (markedGenericFlags η s t m).1 ∧
      Finset.univ.image Y = (markedGenericFlags η s t m).2 ∧
      (physicalBetaMatrix X Y).det ≠ 0 := by
  let S := markedGenericFlags η s t m
  have hc : S.1.card = S.2.card := (markedGenericFlags_height hη hph hm).1
  obtain ⟨X, hX, hx⟩ := exists_beta_enumeration S.1 rfl
  obtain ⟨Y, hY, hy⟩ := exists_beta_enumeration S.2 hc.symm
  refine ⟨_, X, Y, hX, hY, hx, hy, physicalBetaMatrix_ne_zero_of_heights X Y hX hY ?_⟩
  intro z
  rw [hx, hy]
  exact markedGenericFlags_height_nonnegative hη hph hm z

private theorem rowCells_closed_words {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj₀ : 0 ≤ j) (hjN : j ≤ m) :
    SkewGluing.Xw (SkewGluing.rowCells 0 (m : ℤ)) j = (if j = (m : ℤ) then 1 else 0) ∧
    SkewGluing.Yw (SkewGluing.rowCells 0 (m : ℤ)) j = (if j = 0 then 1 else 0) := by
  let R := SkewGluing.rowCells 0 (m : ℤ)
  have hRspan : SkewGluing.span R = m := SkewMarkedFactor.span_rowCells'
  have hR : SkewGluing.IsConnectedSkew R :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  by_cases h₀ : j = 0
  · subst j
    simp [SkewGluing.Xw_zero, SkewGluing.Yw_zero, show (0 : ℤ) ≠ (m : ℤ) by omega]
  by_cases hN : j = (m : ℤ)
  · subst j
    change SkewGluing.Xw R (m : ℤ) = _ ∧ SkewGluing.Yw R (m : ℤ) = _
    rw [← hRspan]
    simp [SkewGluing.Xw_span (SkewGluing.span_pos hR), SkewGluing.Yw_span (SkewGluing.span_pos hR),
      show SkewGluing.span R ≠ 0 by omega]
  have hj : j < (m : ℤ) := lt_of_le_of_ne hjN hN
  have hlo (k : ℤ) (hk₀ : 0 ≤ k) (hkN : k < (m : ℤ)) : SkewGluing.diagLo R k = 0 :=
    SkewGluing.diagLo_rowCells hk₀ hkN
  have hhi (k : ℤ) (hk₀ : 0 ≤ k) (hkN : k < (m : ℤ)) : SkewGluing.diagHi R k = 0 := by
    apply SkewGluing.diagHi_eq_of (l := 0)
    · rw [zero_add]
      exact SkewGluing.mem_rowCells.mpr ⟨rfl, hk₀, hkN⟩
    · intro i hi
      have h := (SkewGluing.mem_rowCells.mp hi).1
      omega
  have hmin : SkewGluing.minContent R = 0 :=
    SkewGluing.minContent_rowCells (by exact_mod_cast hm)
  change SkewGluing.Xw R j = _ ∧ SkewGluing.Yw R j = _
  rw [SkewGluing.Xw_of_mem (by omega) (by rw [hRspan]; omega),
    SkewGluing.Yw_of_mem (by omega) (by rw [hRspan]; omega)]
  simp only [SkewGluing.wordA, SkewGluing.wordB, SkewGluing.bitA, SkewGluing.bitB, hmin, zero_add,
    hlo (j - 1) (by omega) (by omega), hlo j hj₀ hj,
    hhi (j - 1) (by omega) (by omega), hhi j hj₀ hj, sub_self, ite_eq_right hN, ite_eq_right h₀,
    and_self]

private theorem markMixedPhase_lt {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) (hm : η.case.IsMixed) : t < s := by
  rcases hph with ⟨hw, _, _⟩ | ⟨hw, h⟩
  · have hc := (show η.IsLegalEmpty from ⟨hη, hw⟩).case_a
    simp [hc, SkewGluing.AttachCase.IsMixed] at hm
  · exact (show η.IsLegalNonempty from ⟨hη, hw⟩).phases_lt hm h

set_option maxHeartbeats 2000000 in
/-- At every closed level the four typed port slots of the actual generic basis
have exactly their neutral values. The two same-axis mixed ports are kept distinct by the
actual phase inequality, not by allocating two variables to one raw. -/
theorem markedGenericFlags_ports {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj₀ : 0 ≤ j) (hjN : j ≤ m) :
    let X := (markedGenericFlags η s t m).1
    let Y := (markedGenericFlags η s t m).2
    let x := j * η.period + s
    let y := j * η.period + t
    match η.case with
    | .a => x ∉ X ∧ y ∉ Y
    | .b => x ∈ Y ∧ y ∈ X
    | .c => x ∉ X ∧ y ∈ X
    | .d => x ∈ Y ∧ y ∉ Y := by
  let R := SkewGluing.rowCells 0 (m : ℤ)
  let M := markedRowCells η m
  let X := SkewRibbonPeriod.betaX M
  let Y := SkewRibbonPeriod.betaY M
  let x := j * η.period + s
  let y := j * η.period + t
  let z := (m : ℤ) * η.period + s
  have hR : SkewGluing.IsConnectedSkew R := SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hM : SkewGluing.IsConnectedSkew M := markedRowCells_connected hη hm
  have hmR : SkewGluing.span R = m := SkewMarkedFactor.span_rowCells'
  have hmM : (SkewGluing.span M : ℤ) = (m : ℤ) * η.period + η.width := by
    have e := SkewGluing.MarkedInner.span_compose hR hη
    rw [hmR] at e
    exact e
  have hst : 0 ≤ s ∧ s ≤ (η.width : ℤ) ∧ 0 ≤ t ∧ t ≤ (η.width : ℤ) := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, hs, hsw, ht, htw, _, _⟩
    · exact ⟨le_rfl, Int.natCast_nonneg _, le_rfl, Int.natCast_nonneg _⟩
    · exact ⟨by omega, hsw, ht, htw.le⟩
  have hprod : j * η.period ≤ (m : ℤ) * η.period :=
    mul_le_mul_of_nonneg_right hjN hη.period_pos.le
  have hnonneg : 0 ≤ j * η.period := mul_nonneg hj₀ hη.period_pos.le
  have hx₀ : 0 ≤ x := by dsimp [x]; omega
  have hxN : x ≤ (SkewGluing.span M : ℤ) := by dsimp [x]; omega
  have hy₀ : 0 ≤ y := by dsimp [y]; omega
  have hyN : y ≤ (SkewGluing.span M : ℤ) := by dsimp [y]; omega
  have hp := hη.compose_ports hph hR j hj₀ (by rwa [hmR])
  have hw := rowCells_closed_words hm hj₀ hjN
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  rw [hw.1] at hx
  rw [hw.2] at hy
  have hxx : x ∈ X ↔ SkewGluing.Xw M x = 1 := betaX_iff_closedWord hM hx₀ hxN
  have hxy : x ∈ Y ↔ SkewGluing.Yw M x = 1 := betaY_iff_closedWord hM hx₀ hxN
  have hyx : y ∈ X ↔ SkewGluing.Xw M y = 1 := betaX_iff_closedWord hM hy₀ hyN
  have hyy : y ∈ Y ↔ SkewGluing.Yw M y = 1 := betaY_iff_closedWord hM hy₀ hyN
  cases hc : η.case <;> simp only [markedGenericFlags, hc] <;>
    simp only [SkewGluing.portDecode, hc] at hx hy
  · change x ∉ X.erase z ∧ y ∉ Y.erase t
    constructor
    · intro hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
      have h := hxx.1 hm
      by_cases hjm : j = (m : ℤ)
      · exact hne (by simp [x, z, hjm])
      · change SkewGluing.Xw M x = (if j = (m : ℤ) then 1 else 0) at hx
        rw [ite_eq_right hjm] at hx
        omega
    · intro hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
      have h := hyy.1 hm
      by_cases hj : j = 0
      · exact hne (by simp [y, hj])
      · change SkewGluing.Yw M y = (if j = 0 then 1 else 0) at hy
        rw [ite_eq_right hj] at hy
        omega
  · change x ∈ insert z Y ∧ y ∈ insert t X
    constructor
    · by_cases hjm : j = (m : ℤ)
      · exact Finset.mem_insert.mpr (Or.inl (by simp [x, z, hjm]))
      · change 1 - SkewGluing.Yw M x = (if j = (m : ℤ) then 1 else 0) at hx
        rw [ite_eq_right hjm] at hx
        exact Finset.mem_insert_of_mem (hxy.2 (by omega))
    · by_cases hj : j = 0
      · exact Finset.mem_insert.mpr (Or.inl (by simp [y, hj]))
      · change 1 - SkewGluing.Xw M y = (if j = 0 then 1 else 0) at hy
        rw [ite_eq_right hj] at hy
        exact Finset.mem_insert_of_mem (hyx.2 (by omega))
  · have hts : t < s := markMixedPhase_lt hη hph (by simp [hc, SkewGluing.AttachCase.IsMixed])
    change x ∉ insert t (X.erase z) ∧ y ∈ insert t (X.erase z)
    constructor
    · intro hm
      rcases Finset.mem_insert.mp hm with ht | hm
      · dsimp [x] at ht
        omega
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
        have h := hxx.1 hm
        by_cases hjm : j = (m : ℤ)
        · exact hne (by simp [x, z, hjm])
        · change SkewGluing.Xw M x = (if j = (m : ℤ) then 1 else 0) at hx
          rw [ite_eq_right hjm] at hx
          omega
    · by_cases hj : j = 0
      · exact Finset.mem_insert.mpr (Or.inl (by simp [y, hj]))
      · change 1 - SkewGluing.Xw M y = (if j = 0 then 1 else 0) at hy
        rw [ite_eq_right hj] at hy
        have hm : y ∈ X := hyx.2 (by omega)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by dsimp [y, z]; omega, hm⟩)
  · have hts : t < s := markMixedPhase_lt hη hph (by simp [hc, SkewGluing.AttachCase.IsMixed])
    change x ∈ insert z (Y.erase t) ∧ y ∉ insert z (Y.erase t)
    constructor
    · by_cases hjm : j = (m : ℤ)
      · exact Finset.mem_insert.mpr (Or.inl (by simp [x, z, hjm]))
      · change 1 - SkewGluing.Yw M x = (if j = (m : ℤ) then 1 else 0) at hx
        rw [ite_eq_right hjm] at hx
        have hm : x ∈ Y := hxy.2 (by omega)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by dsimp [x]; omega, hm⟩)
    · intro hm
      rcases Finset.mem_insert.mp hm with hm | hm
      · dsimp [y, z] at hm
        omega
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
        have h := hyy.1 hm
        by_cases hj : j = 0
        · exact hne (by simp [y, hj])
        · change SkewGluing.Yw M y = (if j = 0 then 1 else 0) at hy
          rw [ite_eq_right hj] at hy
          omega

private def typedRowFlag (η : SkewGluing.MarkedInner) (s t k : ℤ)
    (O : SkewGluing.Diagram) : Prop :=
  let X := (markedGenericFlags η s t (SkewGluing.span O)).1
  let j := k / η.period
  let a := k % η.period
  match η.case with
  | .a => if a = s then SkewGluing.Xw O j = 1 else k ∈ X
  | .b => if a = t then SkewGluing.Yw O j = 0 else k ∈ X
  | .c => if a = s then SkewGluing.Xw O j = 1 else
    if a = t then SkewGluing.Yw O j = 0 else k ∈ X
  | .d => k ∈ X

private def typedColumnFlag (η : SkewGluing.MarkedInner) (s t k : ℤ)
    (O : SkewGluing.Diagram) : Prop :=
  let Y := (markedGenericFlags η s t (SkewGluing.span O)).2
  let j := k / η.period
  let a := k % η.period
  match η.case with
  | .a => if a = t then SkewGluing.Yw O j = 1 else k ∈ Y
  | .b => if a = s then SkewGluing.Xw O j = 0 else k ∈ Y
  | .c => k ∈ Y
  | .d => if a = s then SkewGluing.Xw O j = 0 else
    if a = t then SkewGluing.Yw O j = 1 else k ∈ Y

set_option maxHeartbeats 2000000 in
/-- The four typed port updates reconstruct every actual row and column flag of the
complete marked board, on its closed true span. Raw and selector slots are not interchanged. -/
theorem markedTypedFlags_actual {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O) {k : ℤ}
    (hk₀ : 0 ≤ k) (hkN : k ≤ (SkewGluing.span (η.compose O) : ℤ)) :
    (k ∈ SkewRibbonPeriod.betaX (η.compose O) ↔ typedRowFlag η s t k O) ∧
      (k ∈ SkewRibbonPeriod.betaY (η.compose O) ↔ typedColumnFlag η s t k O) := by
  let M := markedRowCells η (SkewGluing.span O)
  let j := k / η.period
  let a := k % η.period
  let r := (SkewGluing.span O : ℤ) * η.period + s
  have hF := hη.isConnectedSkew_compose hO
  have hp := hη.period_pos
  have hs : 0 ≤ s ∧ s < η.period ∧ 0 ≤ t ∧ t < η.period := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, hs, hsw, ht, htw, _, _⟩
    · exact ⟨le_rfl, hp, le_rfl, hp⟩
    · exact ⟨by omega, hsw.trans_lt hη.2.2.1.2, ht, htw.trans hη.2.2.1.2⟩
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk₀ hp.le
  have ha : 0 ≤ a := Int.emod_nonneg _ hp.ne'
  have hsplit : k = j * η.period + a := by
    change k = (k / η.period) * η.period + k % η.period
    rw [mul_comm (k / η.period) η.period]
    exact (Int.mul_ediv_add_emod k η.period).symm
  have hsp := SkewGluing.MarkedInner.span_compose hO hη
  have hjN : j ≤ (SkewGluing.span O : ℤ) := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right
      (show (SkewGluing.span O : ℤ) + 1 ≤ j by omega) hp.le
    rw [add_mul, one_mul] at hmul
    have hw : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  have hpos : 0 < SkewGluing.span O := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hM := markedRowCells_connected hη hpos
  have hspanM : (SkewGluing.span M : ℤ) = (SkewGluing.span (η.compose O) : ℤ) := by
    rw [hsp, markedRowCells_span hη hpos]
    push_cast
    rw [Int.toNat_of_nonneg hp.le]
  have hkM : k ≤ (SkewGluing.span M : ℤ) := hkN.trans_eq hspanM.symm
  have hports := hη.compose_ports hph hO j hj₀ hjN
  have hn := (markedRowCalibration_flags hη hτ hph hO).1 k hk₀ hkN
  have hOffX (h : a ∉ SkewGluing.holesB η.case s t) :
      k ∈ SkewRibbonPeriod.betaX (η.compose O) ↔ k ∈ SkewRibbonPeriod.betaX M := by
    rw [betaX_iff_closedWord hF hk₀ hkN, betaX_iff_closedWord hM hk₀ hkM, hn.1 h]
  have hOffY (h : a ∉ SkewGluing.holesA η.case s t) :
      k ∈ SkewRibbonPeriod.betaY (η.compose O) ↔ k ∈ SkewRibbonPeriod.betaY M := by
    rw [betaY_iff_closedWord hF hk₀ hkN, betaY_iff_closedWord hM hk₀ hkM, hn.2 h]
  have hr : r % η.period = s := by
    dsimp [r]
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hs.1 hs.2.1]
  have ht : t % η.period = t := Int.emod_eq_of_lt hs.2.2.1 hs.2.2.2
  have hneS (h : a ≠ s) : k ≠ r := fun he =>
    h ((congrArg (fun x : ℤ => x % η.period) he).trans hr)
  have hneT (h : a ≠ t) : k ≠ t := fun he =>
    h ((congrArg (fun x : ℤ => x % η.period) he).trans ht)
  have hks (h : a = s) : k = j * η.period + s := hsplit.trans (congrArg (_ + ·) h)
  have hkt (h : a = t) : k = j * η.period + t := hsplit.trans (congrArg (_ + ·) h)
  have hx := congrArg Prod.fst hports
  have hy := congrArg Prod.snd hports
  cases he : η.case
  · simp only [SkewGluing.portDecode, he] at hx hy
    constructor
    · by_cases h : a = s
      · have hread : SkewGluing.Xw (η.compose O) k = SkewGluing.Xw O j := by rwa [hks h]
        rw [betaX_iff_closedWord hF hk₀ hkN, hread]
        simp [typedRowFlag, he, show k % η.period = s from h, j]
      · have hOff := hOffX (by simp [SkewGluing.holesB, he, h])
        simpa [typedRowFlag, markedGenericFlags, he, show k % η.period ≠ s from h, Finset.mem_erase,
          hneS h, r, M] using hOff
    · by_cases h : a = t
      · have hread : SkewGluing.Yw (η.compose O) k = SkewGluing.Yw O j := by rwa [hkt h]
        rw [betaY_iff_closedWord hF hk₀ hkN, hread]
        simp [typedColumnFlag, he, show k % η.period = t from h, j]
      · have hOff := hOffY (by simp [SkewGluing.holesA, he, h])
        simpa [typedColumnFlag, markedGenericFlags, he, show k % η.period ≠ t from h, Finset.mem_erase,
          hneT h, M] using hOff
  · simp only [SkewGluing.portDecode, he] at hx hy
    constructor
    · by_cases h : a = t
      · have hread : 1 - SkewGluing.Xw (η.compose O) k = SkewGluing.Yw O j := by rwa [hkt h]
        rw [betaX_iff_closedWord hF hk₀ hkN]
        simp only [typedRowFlag, he, ite_eq_left (show k % η.period = t from h)]
        change SkewGluing.Xw (η.compose O) k = 1 ↔ SkewGluing.Yw O j = 0
        omega
      · have hOff := hOffX (by simp [SkewGluing.holesB, he, h])
        simpa [typedRowFlag, markedGenericFlags, he, show k % η.period ≠ t from h, hneT h, M] using hOff
    · by_cases h : a = s
      · have hread : 1 - SkewGluing.Yw (η.compose O) k = SkewGluing.Xw O j := by rwa [hks h]
        rw [betaY_iff_closedWord hF hk₀ hkN]
        simp only [typedColumnFlag, he, ite_eq_left (show k % η.period = s from h)]
        change SkewGluing.Yw (η.compose O) k = 1 ↔ SkewGluing.Xw O j = 0
        omega
      · have hOff := hOffY (by simp [SkewGluing.holesA, he, h])
        simpa [typedColumnFlag, markedGenericFlags, he, show k % η.period ≠ s from h,
          hneS h, r, M] using hOff
  · simp only [SkewGluing.portDecode, he] at hx hy
    constructor
    · by_cases h : a = s
      · have hread : SkewGluing.Xw (η.compose O) k = SkewGluing.Xw O j := by rwa [hks h]
        rw [betaX_iff_closedWord hF hk₀ hkN, hread]
        simp [typedRowFlag, he, show k % η.period = s from h, j]
      · by_cases h' : a = t
        · have hread : 1 - SkewGluing.Xw (η.compose O) k = SkewGluing.Yw O j := by rwa [hkt h']
          rw [betaX_iff_closedWord hF hk₀ hkN]
          simp only [typedRowFlag, he, ite_eq_right (show k % η.period ≠ s from h),
            ite_eq_left (show k % η.period = t from h')]
          change SkewGluing.Xw (η.compose O) k = 1 ↔ SkewGluing.Yw O j = 0
          omega
        · have hOff := hOffX (by simp [SkewGluing.holesB, he, h, h'])
          simpa [typedRowFlag, markedGenericFlags, he, show k % η.period ≠ s from h,
            show k % η.period ≠ t from h', hneS h, hneT h', r, M] using hOff
    · have hOff := hOffY (by simp [SkewGluing.holesA, he])
      simpa [typedColumnFlag, markedGenericFlags, he, M] using hOff
  · simp only [SkewGluing.portDecode, he] at hx hy
    constructor
    · have hOff := hOffX (by simp [SkewGluing.holesB, he])
      simpa [typedRowFlag, markedGenericFlags, he, M] using hOff
    · by_cases h : a = s
      · have hread : 1 - SkewGluing.Yw (η.compose O) k = SkewGluing.Xw O j := by rwa [hks h]
        rw [betaY_iff_closedWord hF hk₀ hkN]
        simp only [typedColumnFlag, he, ite_eq_left (show k % η.period = s from h)]
        change SkewGluing.Yw (η.compose O) k = 1 ↔ SkewGluing.Xw O j = 0
        omega
      · by_cases h' : a = t
        · have hread : SkewGluing.Yw (η.compose O) k = SkewGluing.Yw O j := by rwa [hkt h']
          rw [betaY_iff_closedWord hF hk₀ hkN, hread]
          simp only [typedColumnFlag, he]
          rw [ite_eq_right (show k % η.period ≠ s from h), ite_eq_left (show k % η.period = t from h')]
        · have hOff := hOffY (by simp [SkewGluing.holesA, he, h, h'])
          simpa [typedColumnFlag, markedGenericFlags, he, show k % η.period ≠ s from h,
            show k % η.period ≠ t from h', hneS h, hneT h', r, M] using hOff

private theorem rowCells_profile_rank_zero {m : ℕ} (hm : 0 < m) :
    (SkewGluing.cellProfile (SkewGluing.rowCells 0 (m : ℤ))).1 = 0 := by
  have hR : SkewGluing.IsConnectedSkew (SkewGluing.rowCells 0 (m : ℤ)) :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hr := (SkewGluing.cellProfile_spec hR).1
  rw [SkewMarkedFactor.numRows_rowCells hm] at hr
  omega

private theorem cellPhysicalCoframe_rowCells {m : ℕ} (hm : 0 < m) :
    cellPhysicalCoframe (SkewGluing.rowCells 0 (m : ℤ)) = 1 := by
  let R := SkewGluing.rowCells 0 (m : ℤ)
  have hr₀ : (SkewGluing.cellProfile R).1 = 0 := rowCells_profile_rank_zero hm
  change cellPhysicalCoframe R = 1
  unfold cellPhysicalCoframe
  generalize SkewGluing.cellProfile R = P at hr₀ ⊢
  obtain ⟨n, P⟩ := P
  change n = 0 at hr₀
  subst n
  exact physicalCoframe_of_one_row _

/-- Every actual row calibrator already satisfies the normalized all-length physical cap
identity, for every legal Mark and in both directions. Its coarse column has only the
constant coefficient. This is a statement about actual calibration rows, not arbitrary
outer shapes. -/
theorem markedRowCalibration_caps {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {m : ℕ} (hm : 0 < m) (flip : Bool) :
    let O := SkewGluing.rowCells 0 (m : ℤ)
    ∃ γ : PhysicalCoframeField, ∀ t : ℕ, 0 < t →
      PowerSeries.coeff (SkewGluing.span (η.compose O) + t)
        (seriesOf physicalCoframeLetters *
          (cellPhysicalCoframe (if flip then SkewGluing.rotate (η.compose O) else η.compose O) :
            PowerSeries PhysicalCoframeField)) =
      γ * (∑ k ∈ Finset.range (SkewGluing.span O),
        markedCapFieldMap hη
            ((cellPhysicalCoframe (if flip then SkewGluing.rotate O else O)).coeff k) *
          (markedRowHeadFactor η (SkewGluing.span O - k) *
            markedRowCap η (SkewGluing.span O - k) t flip)) := by
  intro O
  have hO : SkewGluing.IsConnectedSkew O :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hspan : SkewGluing.span O = m := SkewMarkedFactor.span_rowCells'
  have hcoarse : cellPhysicalCoframe (if flip then SkewGluing.rotate O else O) = 1 := by
    cases flip
    · exact cellPhysicalCoframe_rowCells hm
    · change cellPhysicalCoframe (SkewGluing.rotate (SkewGluing.rowCells 0 (m : ℤ))) = 1
      rw [rotate_rowCells, cellPhysicalCoframe_translate hO]
      exact cellPhysicalCoframe_rowCells hm
  have hμ := markedRowHeadFactor_ne_zero hη hm
  refine ⟨(markedRowHeadFactor η m)⁻¹, fun t _ => ?_⟩
  rw [hcoarse, hspan, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
  · rw [Nat.sub_zero, Polynomial.coeff_one, ite_eq_left rfl, map_one, one_mul, ← mul_assoc,
      inv_mul_cancel₀ hμ, one_mul]
    rfl
  · intro k _ hk
    rw [Polynomial.coeff_one, ite_eq_right hk, map_zero, zero_mul]

private def markedPhaseImage (τ s : ℤ) (X : Finset ℤ) : Finset ℤ :=
  X.image fun j => j * τ + s

private theorem mem_markedPhaseImage {τ s k : ℤ} (hτ : 0 < τ) (hs₀ : 0 ≤ s)
    (hsτ : s < τ) (X : Finset ℤ) :
    k ∈ markedPhaseImage τ s X ↔ k % τ = s ∧ k / τ ∈ X := by
  change k ∈ X.image (fun j => j * τ + s) ↔ _
  constructor
  · rintro hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hd : (j * τ + s) / τ = j := SkewGluing.ediv_eq_of_bounds hτ
      (by omega) (by rw [add_mul, one_mul]; omega)
    have hr : (j * τ + s) % τ = s := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hs₀ hsτ]
    exact ⟨hr, hd.symm ▸ hj⟩
  · rintro ⟨hr, hj⟩
    refine Finset.mem_image.mpr ⟨k / τ, hj, ?_⟩
    rw [mul_comm, ← hr]
    exact Int.mul_ediv_add_emod k τ

/-- Insert the actual positive outer ports and delete the actual complementary ports,
in the same typed axis as in the complete Mark. -/
noncomputable def markedRawFlags (η : SkewGluing.MarkedInner) (s t : ℤ)
    (O : SkewGluing.Diagram) : Finset ℤ × Finset ℤ :=
  let G := markedGenericFlags η s t (SkewGluing.span O)
  let P := markedPhaseImage η.period s (SkewRibbonPeriod.betaX O)
  let Q := markedPhaseImage η.period t (SkewRibbonPeriod.betaY O)
  match η.case with
  | .a => (G.1 ∪ P, G.2 ∪ Q)
  | .b => (G.1 \ Q, G.2 \ P)
  | .c => ((G.1 \ Q) ∪ P, G.2)
  | .d => (G.1, (G.2 \ P) ∪ Q)

private theorem markedPhase_bounds {η : SkewGluing.MarkedInner} (_hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) :
    (0 ≤ s ∧ s ≤ (η.width : ℤ)) ∧ (0 ≤ t ∧ t ≤ (η.width : ℤ)) := by
  rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, hs, hsw, ht, htw, _, _⟩
  · exact ⟨⟨le_rfl, Int.natCast_nonneg _⟩, ⟨le_rfl, Int.natCast_nonneg _⟩⟩
  · exact ⟨⟨by omega, hsw⟩, ⟨ht, htw.le⟩⟩

set_option maxHeartbeats 2000000 in
private theorem markedRawFlags_at {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {O : SkewGluing.Diagram}
    (hO : SkewGluing.IsConnectedSkew O) {k : ℤ} (hk₀ : 0 ≤ k)
    (hkN : k ≤ (SkewGluing.span (η.compose O) : ℤ)) :
    (k ∈ SkewRibbonPeriod.betaX (η.compose O) ↔ k ∈ (markedRawFlags η s t O).1) ∧
    (k ∈ SkewRibbonPeriod.betaY (η.compose O) ↔ k ∈ (markedRawFlags η s t O).2) := by
  let j := k / η.period
  let a := k % η.period
  let G := markedGenericFlags η s t (SkewGluing.span O)
  let P := markedPhaseImage η.period s (SkewRibbonPeriod.betaX O)
  let Q := markedPhaseImage η.period t (SkewRibbonPeriod.betaY O)
  have hp := hη.period_pos
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk₀ hp.le
  have ha : 0 ≤ a := Int.emod_nonneg _ hp.ne'
  have hsplit : k = j * η.period + a := by
    change k = (k / η.period) * η.period + k % η.period
    rw [mul_comm (k / η.period) η.period]
    exact (Int.mul_ediv_add_emod k η.period).symm
  have hsp := SkewGluing.MarkedInner.span_compose hO hη
  have hnarrow : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hjN : j ≤ (SkewGluing.span O : ℤ) := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right
      (show (SkewGluing.span O : ℤ) + 1 ≤ j by omega) hp.le
    rw [add_mul, one_mul] at hm
    omega
  have hs : a = s → k = j * η.period + s := fun h => hsplit.trans (congrArg (_ + ·) h)
  have ht : a = t → k = j * η.period + t := fun h => hsplit.trans (congrArg (_ + ·) h)
  have hb := markedPhase_bounds hη hph
  have hP : k ∈ P ↔ a = s ∧ SkewGluing.Xw O j = 1 :=
    (mem_markedPhaseImage hp hb.1.1 (hb.1.2.trans_lt hnarrow) _).trans
      (and_congr_right fun _ => betaX_iff_closedWord hO hj₀ hjN)
  have hQ : k ∈ Q ↔ a = t ∧ SkewGluing.Yw O j = 1 :=
    (mem_markedPhaseImage hp hb.2.1 (hb.2.2.trans_lt hnarrow) _).trans
      (and_congr_right fun _ => betaY_iff_closedWord hO hj₀ hjN)
  have hn : 0 < SkewGluing.span O := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hports := markedGenericFlags_ports hη hph hn hj₀ hjN
  have hX₀ : (SkewGluing.Xw O j ≠ 1) ↔ SkewGluing.Xw O j = 0 := by
    rcases SkewGluing.Xw_bit hO hj₀ hjN with h | h <;> simp [h]
  have hY₀ : (SkewGluing.Yw O j ≠ 1) ↔ SkewGluing.Yw O j = 0 := by
    rcases SkewGluing.Yw_bit hO hj₀ hjN with h | h <;> simp [h]
  obtain ⟨hx, hy⟩ := markedTypedFlags_actual hη hτ hph hO hk₀ hkN
  rw [hx, hy]
  cases hc : η.case <;> (try simp only [hc] at hports) <;>
    simp only [typedRowFlag, typedColumnFlag, markedRawFlags, hc]
  · change (j * η.period + s ∉ G.1 ∧ j * η.period + t ∉ G.2) at hports
    constructor
    · change (if a = s then SkewGluing.Xw O j = 1 else k ∈ G.1) ↔ k ∈ G.1 ∪ P
      by_cases he : a = s
      · have hne : k ∉ G.1 := (hs he).symm ▸ hports.1
        simp [he, hP, hne]
      · simp [he, hP]
    · change (if a = t then SkewGluing.Yw O j = 1 else k ∈ G.2) ↔ k ∈ G.2 ∪ Q
      by_cases he : a = t
      · have hne : k ∉ G.2 := (ht he).symm ▸ hports.2
        simp [he, hQ, hne]
      · simp [he, hQ]
  · change (j * η.period + s ∈ G.2 ∧ j * η.period + t ∈ G.1) at hports
    constructor
    · change (if a = t then SkewGluing.Yw O j = 0 else k ∈ G.1) ↔ k ∈ G.1 \ Q
      by_cases he : a = t
      · have hmem : k ∈ G.1 := (ht he).symm ▸ hports.2
        simp [he, hQ, hmem, hY₀]
      · simp [he, hQ]
    · change (if a = s then SkewGluing.Xw O j = 0 else k ∈ G.2) ↔ k ∈ G.2 \ P
      by_cases he : a = s
      · have hmem : k ∈ G.2 := (hs he).symm ▸ hports.1
        simp [he, hP, hmem, hX₀]
      · simp [he, hP]
  · change (j * η.period + s ∉ G.1 ∧ j * η.period + t ∈ G.1) at hports
    refine ⟨?_, True.intro⟩
    change (if a = s then SkewGluing.Xw O j = 1 else
      if a = t then SkewGluing.Yw O j = 0 else k ∈ G.1) ↔ k ∈ (G.1 \ Q) ∪ P
    by_cases he : a = s
    · have hne : k ∉ G.1 := (hs he).symm ▸ hports.1
      simp [he, hP, hne]
    · by_cases hf : a = t
      · have hmem : k ∈ G.1 := (ht hf).symm ▸ hports.2
        rw [ite_eq_right he, ite_eq_left hf]
        have hne : t ≠ s := fun h => he (hf.trans h)
        simp [hf, hne, hP, hQ, hmem, hY₀]
      · simp [he, hf, hP, hQ]
  · change (j * η.period + s ∈ G.2 ∧ j * η.period + t ∉ G.2) at hports
    refine ⟨True.intro, ?_⟩
    change (if a = s then SkewGluing.Xw O j = 0 else
      if a = t then SkewGluing.Yw O j = 1 else k ∈ G.2) ↔ k ∈ (G.2 \ P) ∪ Q
    by_cases he : a = s
    · have hmem : k ∈ G.2 := (hs he).symm ▸ hports.1
      have hne : a ≠ t := fun h => (markMixedPhase_lt hη hph (by simp [hc, SkewGluing.AttachCase.IsMixed])).ne
        (h.symm.trans he)
      rw [ite_eq_left he]
      have hsn : s ≠ t := fun h => hne (he.trans h)
      simp [he, hsn, hP, hQ, hmem, hX₀]
    · by_cases hf : a = t
      · have hne : k ∉ G.2 := (ht hf).symm ▸ hports.2
        rw [ite_eq_right he, ite_eq_left hf]
        simp [hf, hQ, hne]
      · simp [he, hf, hP, hQ]

private theorem betaX_subset_closed_span {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) :
    SkewRibbonPeriod.betaX D ⊆ Finset.Icc (0 : ℤ) (SkewGluing.span D : ℤ) := by
  intro k hk
  rcases (SkewRibbonPeriod.betaX_iff_word hD k).mp hk with he | ⟨h₀, hN, _⟩
  · exact Finset.mem_Icc.mpr ⟨by rw [he]; positivity, he.le⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, hN.le⟩

private theorem betaY_subset_closed_span {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) :
    SkewRibbonPeriod.betaY D ⊆ Finset.Icc (0 : ℤ) (SkewGluing.span D : ℤ) := by
  intro k hk
  rcases (SkewRibbonPeriod.betaY_iff_word hD k).mp hk with rfl | ⟨h₀, hN, _⟩
  · exact Finset.mem_Icc.mpr ⟨le_rfl, by positivity⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, hN.le⟩

/-- The full literal finite row and column sets of the marked board are obtained by
the four native insert/delete assemblies. The proof checks the closed caps as well as the
absence of additional flags outside the actual span. -/
theorem markedRawFlags_eq {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hτ : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {O : SkewGluing.Diagram}
    (hO : SkewGluing.IsConnectedSkew O) :
    markedRawFlags η s t O =
      (SkewRibbonPeriod.betaX (η.compose O), SkewRibbonPeriod.betaY (η.compose O)) := by
  let T := Finset.Icc (0 : ℤ) (SkewGluing.span (η.compose O) : ℤ)
  let m := SkewGluing.span O
  let G := markedGenericFlags η s t m
  let M := markedRowCells η m
  have hF := hη.isConnectedSkew_compose hO
  have hm : 0 < m := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hM := markedRowCells_connected hη hm
  have hsp : (SkewGluing.span (η.compose O) : ℤ) = (m : ℤ) * η.period + η.width :=
    SkewGluing.MarkedInner.span_compose hO hη
  have hsM : (SkewGluing.span M : ℤ) = (SkewGluing.span (η.compose O) : ℤ) := by
    rw [markedRowCells_span hη hm, hsp]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
  have hMX : SkewRibbonPeriod.betaX M ⊆ T := by
    unfold T
    rw [← hsM]
    exact betaX_subset_closed_span hM
  have hMY : SkewRibbonPeriod.betaY M ⊆ T := by
    unfold T
    rw [← hsM]
    exact betaY_subset_closed_span hM
  have hb := markedPhase_bounds hη hph
  have hshift {u : ℤ} (hu : 0 ≤ u ∧ u ≤ (η.width : ℤ)) {j : ℤ}
      (hj : j ∈ Finset.Icc (0 : ℤ) (m : ℤ)) : j * η.period + u ∈ T := by
    obtain ⟨hj₀, hjN⟩ := Finset.mem_Icc.mp hj
    have hn := mul_nonneg hj₀ hη.period_pos.le
    have hmax := mul_le_mul_of_nonneg_right hjN hη.period_pos.le
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxs : (m : ℤ) * η.period + s ∈ T :=
    hshift hb.1 (Finset.mem_Icc.mpr ⟨by positivity, le_rfl⟩)
  have hyt : t ∈ T := by
    simpa only [zero_mul, zero_add] using
      hshift hb.2 (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩)
  have hadd {S : Finset ℤ} {a : ℤ} (ha : a ∈ T) (hS : S ⊆ T) : insert a S ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact hS hx
  have hG : G.1 ⊆ T ∧ G.2 ⊆ T := by
    unfold G
    cases hc : η.case <;> simp only [markedGenericFlags, hc]
    · exact ⟨(Finset.erase_subset _ _).trans hMX, (Finset.erase_subset _ _).trans hMY⟩
    · exact ⟨hadd hyt hMX, hadd hxs hMY⟩
    · exact ⟨hadd hyt ((Finset.erase_subset _ _).trans hMX), hMY⟩
    · exact ⟨hMX, hadd hxs ((Finset.erase_subset _ _).trans hMY)⟩
  have hPort {u : ℤ} (hu : 0 ≤ u ∧ u ≤ (η.width : ℤ)) {S : Finset ℤ}
      (hS : S ⊆ Finset.Icc (0 : ℤ) (m : ℤ)) : markedPhaseImage η.period u S ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hshift hu (hS hj)
  have hP := hPort hb.1 (betaX_subset_closed_span hO)
  have hQ := hPort hb.2 (betaY_subset_closed_span hO)
  have hRaw : (markedRawFlags η s t O).1 ⊆ T ∧ (markedRawFlags η s t O).2 ⊆ T := by
    cases hc : η.case <;> simp only [markedRawFlags, hc]
    · exact ⟨Finset.union_subset hG.1 hP, Finset.union_subset hG.2 hQ⟩
    · exact ⟨Finset.sdiff_subset.trans hG.1, Finset.sdiff_subset.trans hG.2⟩
    · exact ⟨Finset.union_subset (Finset.sdiff_subset.trans hG.1) hP, hG.2⟩
    · exact ⟨hG.1, Finset.union_subset (Finset.sdiff_subset.trans hG.2) hQ⟩
  apply Prod.ext
  · ext k
    by_cases hk : k ∈ T
    · have ⟨h₀, hN⟩ := Finset.mem_Icc.mp hk
      exact (markedRawFlags_at hη hτ hph hO h₀ hN).1.symm
    · exact iff_of_false (fun h => hk (hRaw.1 h)) (fun h => hk (betaX_subset_closed_span hF h))
  · ext k
    by_cases hk : k ∈ T
    · have ⟨h₀, hN⟩ := Finset.mem_Icc.mp hk
      exact (markedRawFlags_at hη hτ hph hO h₀ hN).2.symm
    · exact iff_of_false (fun h => hk (hRaw.2 h)) (fun h => hk (betaY_subset_closed_span hF h))

end MarkedCalibration

section SelectorDeterminants

/-- Append one unit column for each deleted raw row and one unit row for each deleted raw
column. The two selector types are independent; an inserted raw slot remains in `A`. -/
def selectorBorder {K R C I J : Type*} [Zero K] [One K] [DecidableEq R] [DecidableEq C]
    (A : Matrix R C K) (rowPort : J → R) (colPort : I → C) :
    Matrix (R ⊕ I) (C ⊕ J) K :=
  Matrix.fromBlocks A (Matrix.of fun r j => if r = rowPort j then 1 else 0)
    (Matrix.of fun i c => if c = colPort i then 1 else 0) 0

/-- Exchange the last two types of slots while leaving the first block in place. -/
def selectorColumnOrder (S J I : Type*) : ((S ⊕ J) ⊕ I) ≃ ((S ⊕ I) ⊕ J) where
  toFun
    | .inl (.inl s) => .inl (.inl s)
    | .inl (.inr j) => .inr j
    | .inr i => .inl (.inr i)
  invFun
    | .inl (.inl s) => .inl (.inl s)
    | .inl (.inr i) => .inr i
    | .inr j => .inl (.inr j)
  left_inv := by rintro ((s | j) | i) <;> rfl
  right_inv := by rintro ((s | i) | j) <;> rfl

/-- In surviving/selector order, bordering and taking the surviving physical minor have
exactly the same determinant. Empty selector types are allowed, so the argument handles
zero, one, or two selector sides without a different sign convention. -/
theorem selectorBorder_det {K R C S I J : Type*} [CommRing K]
    [DecidableEq R] [DecidableEq C] [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq S] [DecidableEq I] [DecidableEq J]
    (A : Matrix R C K) (eR : (S ⊕ J) ≃ R) (eC : (S ⊕ I) ≃ C) :
    ((selectorBorder A (eR ∘ Sum.inr) (eC ∘ Sum.inr)).submatrix
      (eR.sumCongr (Equiv.refl I))
      ((selectorColumnOrder S J I).trans (eC.sumCongr (Equiv.refl J)))).det =
    (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det := by
  let Z := A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)
  let W := A.submatrix (eR ∘ Sum.inr) (eC ∘ Sum.inl)
  let U := A.submatrix eR (eC ∘ Sum.inr)
  have he : (selectorBorder A (eR ∘ Sum.inr) (eC ∘ Sum.inr)).submatrix
      (eR.sumCongr (Equiv.refl I))
      ((selectorColumnOrder S J I).trans (eC.sumCongr (Equiv.refl J))) =
      Matrix.fromBlocks (Matrix.fromBlocks Z 0 W 1) U 0 1 := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [selectorBorder, selectorColumnOrder, Z, W, U, Matrix.fromBlocks, Matrix.one_apply,
        Equiv.sumCongr_apply, eq_comm]
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    mul_one, mul_one]

/-- The signed determinant comparison for two independent row and column orders.
The same two permutations, hence the same signs, work for every replacement of the
entries. In particular one may not introduce a new sorting sign for a changed raw. -/
theorem det_of_fixed_row_column_orders {K R C S : Type*} [CommRing K]
    [Fintype S] [DecidableEq S]
    (A : Matrix R C K) (r r' : S ≃ R) (c c' : S ≃ C) :
    (A.submatrix r c).det =
      ((Equiv.Perm.sign (r.trans r'.symm) : ℤ) : K) *
        ((Equiv.Perm.sign (c.trans c'.symm) : ℤ) : K) * (A.submatrix r' c').det := by
  let P := r.trans r'.symm
  let Q := c.trans c'.symm
  let B := A.submatrix r' c'
  have he : A.submatrix r c = (B.submatrix P id).submatrix id Q := by
    ext i j
    simp [Matrix.submatrix_apply, B, P, Q]
  rw [he, Matrix.det_permute', Matrix.det_permute]
  ring

/-- Increasing the actual maximum row leaves the order of the other physical rows intact. -/
def terminalRowLabel (N : ℤ) (t : ℕ) (x : ℤ) : ℤ :=
  if x = N then x + t else x

/-- A left row probe translates the noninitial columns and keeps the actual zero flag. -/
def initialColumnLabel (t : ℕ) (y : ℤ) : ℤ :=
  if y = 0 then 0 else y + t

theorem terminalRowLabel_strictMonoOn (N : ℤ) (t : ℕ) :
    StrictMonoOn (terminalRowLabel N t) (Set.Iic N) := by
  intro x hx y hy h
  have hx' : x < N := h.trans_le hy
  by_cases hy' : y = N
  · simp only [terminalRowLabel, ite_eq_right hx'.ne, ite_eq_left hy']
    omega
  · simpa only [terminalRowLabel, ite_eq_right hx'.ne, ite_eq_right hy'] using h

/-- Increasing a terminal generic row preserves the weak matching and does not
destroy the determinant, for every cap length. The order on the generic coordinates
does not change, even if the terminal slot is absent from the basis. -/
theorem markedTerminalBasis_ne_zero {r : ℕ} (X Y : Fin r → ℤ) (hX : StrictAnti X)
    (hY : StrictAnti Y) {N : ℤ} (hTop : ∀ i, X i ≤ N)
    (hheight : ∀ x : ℤ, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) x)
    (cap : ℕ) :
    (physicalBetaMatrix (terminalRowLabel N cap ∘ X) Y).det ≠ 0 := by
  have hMono : StrictAnti (terminalRowLabel N cap ∘ X) := by
    intro i j hij
    exact terminalRowLabel_strictMonoOn N cap (hTop j) (hTop i) (hX hij)
  refine physicalBetaMatrix_ne_zero_of_matching _ Y hMono hY ?_
  intro i
  have hi := physicalWeakMatching_of_heights X Y hX hY hheight i
  have hs : X i ≤ terminalRowLabel N cap (X i) := by
    unfold terminalRowLabel
    split <;> omega
  exact hi.trans hs

theorem initialColumnLabel_strictMonoOn (t : ℕ) :
    StrictMonoOn (initialColumnLabel t) (Set.Ici 0) := by
  intro x hx y _ h
  have hy : 0 < y := hx.trans_lt h
  by_cases h₀ : x = 0
  · simp only [initialColumnLabel, ite_eq_left h₀, ite_eq_right hy.ne']
    omega
  · simp only [initialColumnLabel, ite_eq_right h₀, ite_eq_right hy.ne']
    omega

/-- The physical row-label map of the actual right cap moves just the terminal label. -/
theorem rowProbeProfile_xi {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) (i : Fin (r + 1)) :
    (rowProbeProfile P t).xi i = terminalRowLabel (P.xi 0) t (P.xi i) := by
  cases i using Fin.cases with
  | zero => simpa only [terminalRowLabel, ite_true] using rowProbe_xi_zero P t
  | succ i =>
    have hn : P.xi i.succ ≠ P.xi 0 := (P.xi_strictAnti (Fin.succ_pos i)).ne
    rw [terminalRowLabel, ite_eq_right hn, rowProbe_xi_succ]

/-- The rows of the actual left cap are translated without any endpoint exception. -/
theorem leftRowProbeProfile_xi {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) (i : Fin (r + 1)) :
    (rowProbeProfile P.rotate t).rotate.xi i = P.xi i + t := by
  rw [(rowProbeProfile P.rotate t).xi_rotate, rowProbe_xi_zero, rowProbe_zeta,
    P.xi_rotate 0, Fin.rev_zero, P.zeta_last, sub_zero, P.zeta_rotate, Fin.rev_rev]
  ring

/-- The actual left cap preserves the zero column and moves every other column by the
same translation, including columns of scalar proper records. -/
theorem leftRowProbeProfile_zeta {r : ℕ} (P : SkewGluing.Profile r) (t : ℕ) (i : Fin (r + 1)) :
    (rowProbeProfile P.rotate t).rotate.zeta i = initialColumnLabel t (P.zeta i) := by
  by_cases hi : i = Fin.last r
  · subst i
    simp only [(rowProbeProfile P.rotate t).rotate.zeta_last, P.zeta_last, initialColumnLabel,
      ite_true]
  · have hi' : i.rev ≠ 0 := by rwa [Fin.rev_ne_iff, Fin.rev_zero]
    have hx : P.rotate.xi i.rev ≠ P.rotate.xi 0 :=
      (P.rotate.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi')).ne
    have hy : 0 < P.zeta i := by
      have hl := P.zeta_strictAnti (Fin.lt_last_iff_ne_last.mpr hi)
      rwa [P.zeta_last] at hl
    rw [(rowProbeProfile P.rotate t).zeta_rotate, rowProbe_xi_zero, rowProbeProfile_xi,
      terminalRowLabel, ite_eq_right hx, initialColumnLabel, ite_eq_right hy.ne',
      P.xi_rotate 0, P.xi_rotate i.rev, Fin.rev_zero, Fin.rev_rev, P.zeta_last, sub_zero]
    ring

/-- A strictly monotone change of the actual flags leaves their sorting permutation
unchanged. Apply this independently to the rows and columns before comparing the signed
bordered determinants. -/
theorem sortingEquiv_eq_of_label_change {I : Type*} {r : ℕ}
    (x : I → ℤ) (hx : Function.Injective x) (f : ℤ → ℤ)
    (hf : StrictMonoOn f (Set.range x)) (e e' : Fin r ≃ I)
    (he : StrictAnti (x ∘ e)) (he' : StrictAnti ((f ∘ x) ∘ e')) : e = e' := by
  have hs : StrictAnti ((f ∘ x) ∘ e) := fun i j hij =>
    hf (Set.mem_range_self (e j)) (Set.mem_range_self (e i)) (he hij)
  have hr : Set.range ((f ∘ x) ∘ e) = Set.range ((f ∘ x) ∘ e') := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := e'.surjective (e i)
      exact ⟨j, congrArg (f ∘ x) hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective (e' i)
      exact ⟨j, congrArg (f ∘ x) hj⟩
  have h := strictAnti_eq_of_range_eq hs he' hr
  ext i
  exact hx (hf.injOn (Set.mem_range_self (e i)) (Set.mem_range_self (e' i)) (congrFun h i))

/-- The common exact bordered matrix of the four native operations. A selector has
value one only at its removed generic slot. The two inserted raw slots meet through
their actual complete function, including `h_0 = 1`. -/
def coordinatePortBorder {K I J : Type*} [Zero K] [One K]
    (a : ℤ → ℤ → K) (X Y : I → ℤ) (x y : J → ℤ) (insertRow insertCol : Bool) :
    Matrix (I ⊕ J) (I ⊕ J) K :=
  Matrix.fromBlocks (Matrix.of fun i j => a (X i) (Y j))
    (Matrix.of fun i j => if insertCol then a (X i) (y j) else if X i = y j then 1 else 0)
    (Matrix.of fun i j => if insertRow then a (x i) (Y j) else if Y j = x i then 1 else 0)
    (Matrix.of fun i j => if insertRow && insertCol then a (x i) (y j) else 0)

noncomputable def markedPortBorder {I J : Type*}
    (X Y : I → ℤ) (x y : J → ℤ) (insertRow insertCol : Bool) :
    Matrix (I ⊕ J) (I ⊕ J) PhysicalCoframeField :=
  coordinatePortBorder (fun i j => letterOf physicalCoframeLetters (i - j)) X Y x y insertRow insertCol

theorem coordinatePortBorder_hh {K I J : Type*} [Zero K] [One K]
    (a : ℤ → ℤ → K) (X Y : I → ℤ) (x y : J → ℤ) :
    coordinatePortBorder a X Y x y true true =
      Matrix.of (fun i j => a (Sum.elim X x i) (Sum.elim Y y j)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem coordinatePortBorder_vv {K I J : Type*} [Zero K] [One K] [DecidableEq I]
    (a : ℤ → ℤ → K) (X Y : I → ℤ) (x y : J → ℤ) (p q : J → I)
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (hp : ∀ j, X (p j) = y j) (hq : ∀ j, Y (q j) = x j) :
    coordinatePortBorder a X Y x y false false =
      selectorBorder (Matrix.of fun i j => a (X i) (Y j)) p q := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · change (if X i = y j then 1 else 0) = if i = p j then 1 else 0
    simp only [← hp, hX.eq_iff]
  · change (if Y j = x i then 1 else 0) = if j = q i then 1 else 0
    simp only [← hq, hY.eq_iff]
  · rfl

theorem coordinatePortBorder_hv {K I J : Type*} [Zero K] [One K] [DecidableEq I] [DecidableEq J]
    (a : ℤ → ℤ → K) (X Y : I → ℤ) (x y : J → ℤ) (p : J → I)
    (hX : Function.Injective X) (hp : ∀ j, X (p j) = y j) :
    coordinatePortBorder a X Y x y true false =
      (selectorBorder (Matrix.of fun i j => a (Sum.elim X x i) (Y j))
        (Sum.inl ∘ p) (Empty.elim : Empty → I)).submatrix Sum.inl id := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · change (if X i = y j then 1 else 0) = if Sum.inl i = Sum.inl (p j) then 1 else 0
    simp only [← hp, hX.eq_iff, Sum.inl.injEq]
  · rfl
  · change (0 : K) = if Sum.inr i = Sum.inl (p j) then 1 else 0
    simp

theorem coordinatePortBorder_vh {K I J : Type*} [Zero K] [One K] [DecidableEq I] [DecidableEq J]
    (a : ℤ → ℤ → K) (X Y : I → ℤ) (x y : J → ℤ) (q : J → I)
    (hY : Function.Injective Y) (hq : ∀ j, Y (q j) = x j) :
    coordinatePortBorder a X Y x y false true =
      (selectorBorder (Matrix.of fun i j => a (X i) (Sum.elim Y y j))
        (Empty.elim : Empty → I) (Sum.inl ∘ q)).submatrix id Sum.inl := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · change (if Y j = x i then 1 else 0) = if Sum.inl j = Sum.inl (q i) then 1 else 0
    simp only [← hq, hY.eq_iff, Sum.inl.injEq]
  · change (0 : K) = if Sum.inr j = Sum.inl (q i) then 1 else 0
    simp

/-- Build the surviving/selector order from the two injective maps onto its disjoint
parts. This lets the survivor order be the actual physical order rather than an
arbitrary ordering of the surviving set. -/
noncomputable def finitePortSplit {R S J : Type*} (keep : S → R) (port : J → R)
    (hKeep : Function.Injective keep) (hPort : Function.Injective port)
    (hDisj : ∀ i j, keep i ≠ port j)
    (hCover : ∀ r, (∃ i, keep i = r) ∨ ∃ j, port j = r) :
    (S ⊕ J) ≃ R :=
  Equiv.ofBijective (Sum.elim keep port) ⟨by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hKeep h)
    · exact (hDisj i j h).elim
    · exact (hDisj j i h.symm).elim
    · exact congrArg Sum.inr (hPort h), by
    intro r
    rcases hCover r with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr j, hj⟩⟩

@[simp] theorem finitePortSplit_inl {R S J : Type*} (keep : S → R) (port : J → R)
    (hKeep : Function.Injective keep) (hPort : Function.Injective port)
    (hDisj : ∀ i j, keep i ≠ port j)
    (hCover : ∀ r, (∃ i, keep i = r) ∨ ∃ j, port j = r) (i : S) :
    finitePortSplit keep port hKeep hPort hDisj hCover (.inl i) = keep i := rfl

@[simp] theorem finitePortSplit_inr {R S J : Type*} (keep : S → R) (port : J → R)
    (hKeep : Function.Injective keep) (hPort : Function.Injective port)
    (hDisj : ∀ i j, keep i ≠ port j)
    (hCover : ∀ r, (∃ i, keep i = r) ∨ ∃ j, port j = r) (j : J) :
    finitePortSplit keep port hKeep hPort hDisj hCover (.inr j) = port j := rfl

/-- Move a selector border from any pair of square coordinate orders to the actual
surviving minor. Its sign works simultaneously for every raw matrix on the given slots. -/
theorem selectorBorder_signed_order {K R C S I J T : Type*} [CommRing K]
    [DecidableEq R] [DecidableEq C] [Fintype S] [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq S] [DecidableEq I] [DecidableEq J] [DecidableEq T]
    (eR : (S ⊕ J) ≃ R) (eC : (S ⊕ I) ≃ C)
    (a : T ≃ (R ⊕ I)) (b : T ≃ (C ⊕ J)) :
    ∃ ε : ℤˣ, ∀ A : Matrix R C K,
      ((selectorBorder A (eR ∘ Sum.inr) (eC ∘ Sum.inr)).submatrix a b).det =
        ((ε : ℤ) : K) * (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det := by
  let er := eR.sumCongr (Equiv.refl I)
  let ec := (selectorColumnOrder S J I).trans (eC.sumCongr (Equiv.refl J))
  let f := a.trans er.symm
  let u := f.trans er
  let v := f.trans ec
  refine ⟨Equiv.Perm.sign (a.trans u.symm) * Equiv.Perm.sign (b.trans v.symm), fun A => ?_⟩
  let B := selectorBorder A (eR ∘ Sum.inr) (eC ∘ Sum.inr)
  have h : B.submatrix u v = (B.submatrix er ec).submatrix f f := rfl
  rw [show selectorBorder A (eR ∘ Sum.inr) (eC ∘ Sum.inr) = B from rfl,
    det_of_fixed_row_column_orders B a u b v, h, Matrix.det_submatrix_equiv_self,
    show (B.submatrix er ec).det = (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det
      from selectorBorder_det A eR eC, Units.val_mul, Int.cast_mul]

private theorem phase_ports_injective {J : Type*} {τ s : ℤ} (hτ : 0 < τ)
    (x : J → ℤ) (hx : Function.Injective x) :
    Function.Injective (fun j => x j * τ + s) := by
  intro i j hij
  apply hx
  exact mul_right_cancel₀ hτ.ne' (add_right_cancel hij)

/-- The typed operation labels of an actual outer contain neither repeated insertions
nor repeated selectors. This is separate from the mixed same-residue criterion: a row
and a column are different slots even if their numerical labels agree. -/
theorem markedActualPorts_injective {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    {r : ℕ} (P : SkewGluing.Profile r) (s t : ℤ) :
    Function.Injective (fun i => P.xi i * η.period + s) ∧
      Function.Injective (fun i => P.zeta i * η.period + t) :=
  ⟨phase_ports_injective hη.period_pos P.xi P.xi_strictAnti.injective,
    phase_ports_injective hη.period_pos P.zeta P.zeta_strictAnti.injective⟩

private theorem sumElim_injective_of_disjoint {I J : Type*} {f : I → ℤ} {g : J → ℤ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Disjoint (Set.range f) (Set.range g)) : Function.Injective (Sum.elim f g) := by
  rintro (i | j) (i' | j') he
  · exact congrArg Sum.inl (hf he)
  · exact (Set.disjoint_left.mp h (Set.mem_range_self i) ⟨j', he.symm⟩).elim
  · exact (Set.disjoint_left.mp h ⟨i', he.symm⟩ (Set.mem_range_self j)).elim
  · exact congrArg Sum.inr (hg he)

private theorem range_sumElim {I J : Type*} (f : I → ℤ) (g : J → ℤ) :
    Set.range (Sum.elim f g) = Set.range f ∪ Set.range g := by
  ext z
  constructor
  · rintro ⟨i | j, hz⟩
    · exact Or.inl ⟨i, hz⟩
    · exact Or.inr ⟨j, hz⟩
  · rintro (⟨i, hz⟩ | ⟨j, hz⟩)
    · exact ⟨.inl i, hz⟩
    · exact ⟨.inr j, hz⟩

/-- When there are no selectors, the actual physical order is simply the order of the
disjoint union of the two raw lists. This equivalence covers unrepeated raw labels only;
same-residue labels across the two different coordinate spaces are not excluded. -/
theorem exists_rawPortUnionOrder {I J S : Type*} {raw : I → ℤ} {port : J → ℤ}
    {actual : S → ℤ} (hRaw : Function.Injective raw) (hPort : Function.Injective port)
    (hActual : Function.Injective actual)
    (hDisjoint : Disjoint (Set.range raw) (Set.range port))
    (hSet : Set.range actual = Set.range raw ∪ Set.range port) :
    ∃ e : S ≃ I ⊕ J, ∀ i, Sum.elim raw port (e i) = actual i :=
  exists_equiv_of_range_eq hActual (sumElim_injective_of_disjoint hRaw hPort hDisjoint)
    (hSet.trans (range_sumElim raw port).symm)

/-- An actual physical deletion has a canonical order-preserving survivor part and an
independent selector part. Their numerical labels certify the two sections of the
same equivalence. -/
theorem exists_rawPortDeleteOrder {I J S : Type*} {raw : I → ℤ} {port : J → ℤ}
    {actual : S → ℤ} (hRaw : Function.Injective raw) (hPort : Function.Injective port)
    (hActual : Function.Injective actual) (hSubset : Set.range port ⊆ Set.range raw)
    (hSet : Set.range actual = Set.range raw \ Set.range port) :
    ∃ e : (S ⊕ J) ≃ I, (∀ i, raw (e (.inl i)) = actual i) ∧
      ∀ j, raw (e (.inr j)) = port j := by
  classical
  have hD : Disjoint (Set.range actual) (Set.range port) := by
    rw [hSet]
    exact Set.disjoint_left.mpr (fun _ h hp => h.2 hp)
  have hUnion : Set.range actual ∪ Set.range port = Set.range raw := by
    rw [hSet]
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hSubset hx
    · intro hx
      by_cases hp : x ∈ Set.range port
      · exact Or.inr hp
      · exact Or.inl ⟨hx, hp⟩
  obtain ⟨e, he⟩ := exists_equiv_of_range_eq
    (sumElim_injective_of_disjoint hActual hPort hD) hRaw
    ((range_sumElim actual port).trans hUnion)
  exact ⟨e, (fun i => he (Sum.inl i)), fun j => he (Sum.inr j)⟩

private theorem range_eq_of_image_eq {I : Type*} [Fintype I] (f : I → ℤ)
    (S : Finset ℤ) (h : Finset.univ.image f = S) :
    Set.range f = (S : Set ℤ) := by
  classical
  ext x
  rw [← h]
  simp [Set.mem_range]

private theorem markedPhase_range {I : Type*} [Fintype I] (x : I → ℤ)
    {S : Finset ℤ} (h : Finset.univ.image x = S) (τ s : ℤ) :
    Set.range (fun i => x i * τ + s) = (markedPhaseImage τ s S : Set ℤ) := by
  apply range_eq_of_image_eq
  rw [← h, markedPhaseImage, Finset.image_image]
  rfl

/-- The genuine coarse profile furnishes the arrays of raw/selector labels: each
range is the complete transformed beta flag set, including both closed endpoints. -/
theorem markedActualPorts_range {η : SkewGluing.MarkedInner} (O : SkewGluing.Diagram) (s t : ℤ) :
    Set.range (fun i => (SkewGluing.cellProfile O).2.xi i * η.period + s) =
      (markedPhaseImage η.period s (SkewRibbonPeriod.betaX O) : Set ℤ) ∧
    Set.range (fun i => (SkewGluing.cellProfile O).2.zeta i * η.period + t) =
      (markedPhaseImage η.period t (SkewRibbonPeriod.betaY O) : Set ℤ) :=
  ⟨markedPhase_range _ rfl _ _, markedPhase_range _ rfl _ _⟩

private def rightEmptySlotEquiv (A : Type*) : A ⊕ Empty ≃ A where
  toFun := Sum.elim id Empty.elim
  invFun := Sum.inl
  left_inv := by
    rintro (a | h)
    · rfl
    · exact h.elim
  right_inv := fun _ => rfl

private theorem rawMatrix_submatrix {K I J S T : Type*} (a : ℤ → ℤ → K)
    (X : I → ℤ) (Y : J → ℤ) (R : S → ℤ) (C : T → ℤ)
    (f : S → I) (g : T → J) (hf : ∀ i, X (f i) = R i) (hg : ∀ j, Y (g j) = C j) :
    (Matrix.of fun i j => a (X i) (Y j)).submatrix f g =
      Matrix.of (fun i j => a (R i) (C j)) := by
  ext i j
  change a (X (f i)) (Y (g j)) = a (R i) (C j)
  rw [hf, hg]

/-- The square common port border is precisely the surviving physical minor, up to
one signed reindexing. `a` may vary after the sign is fixed, which is necessary for
the same sign at every genuine terminal cap. -/
theorem coordinatePortBorder_signed {K I J S : Type*} [CommRing K]
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (X Y : I → ℤ) (x y : J → ℤ) (R C : S → ℤ) (b c : Bool)
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hR : Function.Injective R) (hC : Function.Injective C)
    (hOccupX : if b then Disjoint (Set.range X) (Set.range x) else Set.range x ⊆ Set.range Y)
    (hOccupY : if c then Disjoint (Set.range Y) (Set.range y) else Set.range y ⊆ Set.range X)
    (hRows : Set.range R =
      (if b then Set.range X ∪ Set.range x else Set.range X) \
        (if c then ∅ else Set.range y))
    (hCols : Set.range C =
      (if c then Set.range Y ∪ Set.range y else Set.range Y) \
        (if b then ∅ else Set.range x)) :
    ∃ ε : ℤˣ, ∀ a : ℤ → ℤ → K, (coordinatePortBorder a X Y x y b c).det =
      ((ε : ℤ) : K) * (Matrix.of fun i j => a (R i) (C j)).det := by
  classical
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Set.sdiff_empty] at hOccupX hOccupY hRows hCols
  · obtain ⟨r, hr, hp⟩ := exists_rawPortDeleteOrder hX hy hR hOccupY hRows
    obtain ⟨s, hs, hq⟩ := exists_rawPortDeleteOrder hY hx hC hOccupX hCols
    obtain ⟨ε, hε⟩ := selectorBorder_signed_order (K := K) r s
      (Equiv.refl (I ⊕ J)) (Equiv.refl (I ⊕ J))
    refine ⟨ε, fun a => ?_⟩
    rw [coordinatePortBorder_vv a X Y x y (r ∘ Sum.inr) (s ∘ Sum.inr) hX hY hp hq]
    calc
      _ = ((ε : ℤ) : K) *
          ((Matrix.of fun i j => a (X i) (Y j)).submatrix (r ∘ Sum.inl) (s ∘ Sum.inl)).det :=
        hε _
      _ = _ := by rw [rawMatrix_submatrix a X Y R C (r ∘ Sum.inl) (s ∘ Sum.inl) hr hs]
  · have hYu : Function.Injective (Sum.elim Y y) := sumElim_injective_of_disjoint hY hy hOccupY
    have hSub : Set.range x ⊆ Set.range (Sum.elim Y y) := by
      intro z hz
      rw [range_sumElim]
      exact Or.inl (hOccupX hz)
    obtain ⟨r, hr⟩ := exists_equiv_of_range_eq hR hX hRows
    rw [← range_sumElim] at hCols
    obtain ⟨s, hs, hq⟩ := exists_rawPortDeleteOrder hYu hx hC hSub hCols
    have hpre (j : J) : ∃ i, Y i = x j := hOccupX (Set.mem_range_self j)
    choose q hq' using hpre
    have he (j : J) : s (.inr j) = .inl (q j) := hYu ((hq j).trans (hq' j).symm)
    let er := (rightEmptySlotEquiv S).trans r
    let f := (rightEmptySlotEquiv (I ⊕ J)).symm
    obtain ⟨ε, hε⟩ := selectorBorder_signed_order (K := K) er s (Equiv.refl (I ⊕ J)) f
    refine ⟨ε, fun a => ?_⟩
    rw [coordinatePortBorder_vh a X Y x y q hY hq']
    have hh : s ∘ Sum.inr = Sum.inl ∘ q := funext he
    have h := hε (Matrix.of fun i j => a (X i) (Sum.elim Y y j))
    have hEmpty : er ∘ Sum.inr = (Empty.elim : Empty → I) := funext fun i => i.elim
    rw [hh, hEmpty] at h
    rw [rawMatrix_submatrix a X (Sum.elim Y y) R C (er ∘ Sum.inl) (s ∘ Sum.inl)
      (fun i => hr i) hs] at h
    exact h
  · have hXu : Function.Injective (Sum.elim X x) := sumElim_injective_of_disjoint hX hx hOccupX
    have hSub : Set.range y ⊆ Set.range (Sum.elim X x) := by
      intro z hz
      rw [range_sumElim]
      exact Or.inl (hOccupY hz)
    rw [← range_sumElim] at hRows
    obtain ⟨r, hr, hp⟩ := exists_rawPortDeleteOrder hXu hy hR hSub hRows
    obtain ⟨s, hs⟩ := exists_equiv_of_range_eq hC hY hCols
    have hpre (j : J) : ∃ i, X i = y j := hOccupY (Set.mem_range_self j)
    choose p hp' using hpre
    have he (j : J) : r (.inr j) = .inl (p j) := hXu ((hp j).trans (hp' j).symm)
    let ec := (rightEmptySlotEquiv S).trans s
    let f := (rightEmptySlotEquiv (I ⊕ J)).symm
    obtain ⟨ε, hε⟩ := selectorBorder_signed_order (K := K) r ec f (Equiv.refl (I ⊕ J))
    refine ⟨ε, fun a => ?_⟩
    rw [coordinatePortBorder_hv a X Y x y p hX hp']
    have hh : r ∘ Sum.inr = Sum.inl ∘ p := funext he
    have hEmpty : ec ∘ Sum.inr = (Empty.elim : Empty → I) := funext fun i => i.elim
    have h := hε (Matrix.of fun i j => a (Sum.elim X x i) (Y j))
    rw [hh, hEmpty] at h
    rw [rawMatrix_submatrix a (Sum.elim X x) Y R C (r ∘ Sum.inl) (ec ∘ Sum.inl)
      hr (fun j => hs j)] at h
    exact h
  · obtain ⟨r, hr⟩ := exists_rawPortUnionOrder hX hx hR hOccupX hRows
    obtain ⟨s, hs⟩ := exists_rawPortUnionOrder hY hy hC hOccupY hCols
    let f := r.symm.trans s
    refine ⟨Equiv.Perm.sign f.symm, fun a => ?_⟩
    rw [coordinatePortBorder_hh]
    let A := Matrix.of fun i j => a (Sum.elim X x i) (Sum.elim Y y j)
    have hM : A.submatrix r s = (Matrix.of fun i j => a (R i) (C j)) :=
      rawMatrix_submatrix a (Sum.elim X x) (Sum.elim Y y) R C _ _ hr hs
    have hp : A = ((A.submatrix r s).submatrix r.symm r.symm).submatrix id f.symm := by
      ext i j
      change A i j = A (r (r.symm i)) (s (r.symm (f.symm j)))
      simp [f]
    change A.det = _
    conv_lhs => rw [hp]
    rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self, hM]

/-- Whether the actual upper attachment uses a raw row or a column selector. -/
def markedInsertRow (η : SkewGluing.MarkedInner) : Bool :=
  match η.case with
  | .a | .c => true
  | .b | .d => false

/-- Whether the actual lower attachment uses a raw column or a row selector. -/
def markedInsertCol (η : SkewGluing.MarkedInner) : Bool :=
  match η.case with
  | .a | .d => true
  | .b | .c => false

private theorem union_diff_of_disjoint {A : Type*} (G P Q : Set A) (h : Disjoint P Q) :
    (G \ Q) ∪ P = (G ∪ P) \ Q := by
  ext z
  constructor
  · rintro (⟨hg, hq⟩ | hp)
    · exact ⟨Or.inl hg, hq⟩
    · exact ⟨Or.inr hp, fun hq => Set.disjoint_left.mp h hp hq⟩
  · rintro ⟨hg | hp, hq⟩
    · exact Or.inl ⟨hg, hq⟩
    · exact Or.inr hp

set_option maxHeartbeats 1800000 in
private theorem markedActualPortOccupancy {η : SkewGluing.MarkedInner}
    (hη : η.IsLegal) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O) :
    let G := markedGenericFlags η s t (SkewGluing.span O)
    let P := markedPhaseImage η.period s (SkewRibbonPeriod.betaX O)
    let Q := markedPhaseImage η.period t (SkewRibbonPeriod.betaY O)
    (if markedInsertRow η then Disjoint (G.1 : Set ℤ) P else (P : Set ℤ) ⊆ G.2) ∧
      (if markedInsertCol η then Disjoint (G.2 : Set ℤ) Q else (Q : Set ℤ) ⊆ G.1) := by
  intro G P Q
  have hm : 0 < SkewGluing.span O := Finset.card_pos.mpr (hO.2.1.image SkewGluing.content)
  have hP {z : ℤ} (hz : z ∈ (P : Set ℤ)) :
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ (SkewGluing.span O : ℤ) ∧ z = j * η.period + s := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj' := Finset.mem_Icc.mp (betaX_subset_closed_span hO hj)
    exact ⟨j, hj'.1, hj'.2, rfl⟩
  have hQ {z : ℤ} (hz : z ∈ (Q : Set ℤ)) :
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ (SkewGluing.span O : ℤ) ∧ z = j * η.period + t := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj' := Finset.mem_Icc.mp (betaY_subset_closed_span hO hj)
    exact ⟨j, hj'.1, hj'.2, rfl⟩
  cases hc : η.case <;> simp only [markedInsertRow, markedInsertCol, hc,
    Bool.false_eq_true, ite_true, ite_false]
  · constructor <;> apply Set.disjoint_left.mpr
    · intro z hg hz
      obtain ⟨j, hj, hj', rfl⟩ := hP hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.1 hg
    · intro z hg hz
      obtain ⟨j, hj, hj', rfl⟩ := hQ hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.2 hg
  · constructor
    · intro z hz
      obtain ⟨j, hj, hj', rfl⟩ := hP hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.1
    · intro z hz
      obtain ⟨j, hj, hj', rfl⟩ := hQ hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.2
  · constructor
    · apply Set.disjoint_left.mpr
      intro z hg hz
      obtain ⟨j, hj, hj', rfl⟩ := hP hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.1 hg
    · intro z hz
      obtain ⟨j, hj, hj', rfl⟩ := hQ hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.2
  · constructor
    · intro z hz
      obtain ⟨j, hj, hj', rfl⟩ := hP hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.1
    · apply Set.disjoint_left.mpr
      intro z hg hz
      obtain ⟨j, hj, hj', rfl⟩ := hQ hz
      have hh := markedGenericFlags_ports hη hph hm hj hj'
      simp only [hc] at hh
      exact hh.2 hg

set_option maxHeartbeats 1800000 in
/-- The exact square border of an actual complete composed diagram, with a single
permutation sign for all possible readings of its raw entries. In particular the
sign is the same for the whole and every physical row-cap length. -/
theorem markedActualBorder_signed {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O)
    {n : ℕ} (X Y : Fin n → ℤ) (hX : Function.Injective X) (hY : Function.Injective Y)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t (SkewGluing.span O)).1)
    (hYset : Finset.univ.image Y = (markedGenericFlags η s t (SkewGluing.span O)).2) :
    let P := (SkewGluing.cellProfile O).2
    let R := (SkewGluing.cellProfile (η.compose O)).2
    ∃ ε : ℤˣ, ∀ a : ℤ → ℤ → PhysicalCoframeField,
      (coordinatePortBorder a X Y (fun i => P.xi i * η.period + s)
        (fun i => P.zeta i * η.period + t) (markedInsertRow η) (markedInsertCol η)).det =
      ((ε : ℤ) : PhysicalCoframeField) * (Matrix.of fun i j => a (R.xi i) (R.zeta j)).det := by
  intro P R
  let x := fun i => P.xi i * η.period + s
  let y := fun i => P.zeta i * η.period + t
  let G := markedGenericFlags η s t (SkewGluing.span O)
  let PP := markedPhaseImage η.period s (SkewRibbonPeriod.betaX O)
  let QQ := markedPhaseImage η.period t (SkewRibbonPeriod.betaY O)
  have hxr : Set.range x = (PP : Set ℤ) := (markedActualPorts_range (η := η) O s t).1
  have hyr : Set.range y = (QQ : Set ℤ) := (markedActualPorts_range (η := η) O s t).2
  have hXr := range_eq_of_image_eq X G.1 hXset
  have hYr := range_eq_of_image_eq Y G.2 hYset
  have hFlags := markedRawFlags_eq hη hf hph hO
  have hRr := range_eq_of_image_eq R.xi (SkewRibbonPeriod.betaX (η.compose O)) rfl
  have hCr := range_eq_of_image_eq R.zeta (SkewRibbonPeriod.betaY (η.compose O)) rfl
  have hOcc := markedActualPortOccupancy hη hph hO
  change (if markedInsertRow η then Disjoint (G.1 : Set ℤ) PP else (PP : Set ℤ) ⊆ G.2) ∧
    (if markedInsertCol η then Disjoint (G.2 : Set ℤ) QQ else (QQ : Set ℤ) ⊆ G.1) at hOcc
  obtain ⟨hx, hy⟩ := markedActualPorts_injective hη P s t
  apply coordinatePortBorder_signed (K := PhysicalCoframeField) X Y x y R.xi R.zeta _ _
    hX hY hx hy R.xi_strictAnti.injective R.zeta_strictAnti.injective
  · rw [hXr, hYr, hxr]
    exact hOcc.1
  · rw [hXr, hYr, hyr]
    exact hOcc.2
  · have hrow : (markedRawFlags η s t O).1 = SkewRibbonPeriod.betaX (η.compose O) :=
      congrArg Prod.fst hFlags
    rw [hRr, hXr, hxr, hyr, ← hrow]
    cases hc : η.case <;> simp only [markedRawFlags, G, PP, QQ, markedInsertRow, markedInsertCol, hc,
      Bool.false_eq_true, ite_true, ite_false, Set.sdiff_empty, Finset.coe_union, Finset.coe_sdiff]
    have hD := hOcc
    simp only [markedInsertRow, markedInsertCol, hc, Bool.false_eq_true, ite_true, ite_false] at hD
    exact union_diff_of_disjoint _ _ _ (Set.disjoint_left.mpr fun _ hp hq =>
      Set.disjoint_left.mp hD.1 (hD.2 hq) hp)
  · have hcol : (markedRawFlags η s t O).2 = SkewRibbonPeriod.betaY (η.compose O) :=
      congrArg Prod.snd hFlags
    rw [hCr, hYr, hyr, hxr, ← hcol]
    cases hc : η.case <;> simp only [markedRawFlags, G, PP, QQ, markedInsertRow, markedInsertCol, hc,
      Bool.false_eq_true, ite_true, ite_false, Set.sdiff_empty, Finset.coe_union, Finset.coe_sdiff]
    have hD := hOcc
    simp only [markedInsertRow, markedInsertCol, hc, Bool.false_eq_true, ite_true, ite_false] at hD
    exact union_diff_of_disjoint _ _ _ (Set.disjoint_left.mpr fun _ hq hp =>
      Set.disjoint_left.mp hD.2 (hD.1 hp) hq)

private theorem rightCap_rawReading_matrix {r : ℕ} (R : SkewGluing.Profile r) (d : ℕ) :
    (Matrix.of fun i j => letterOf physicalCoframeLetters
      (terminalRowLabel (R.xi 0) d (R.xi i) - R.zeta j)) =
    fullMatrixOf physicalCoframeLetters (profileBetaDiagram (rowProbeProfile R d)) := by
  ext i j
  change letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) d (R.xi i) - R.zeta j) =
    letterOf physicalCoframeLetters ((rowProbeProfile R d).xi i - (rowProbeProfile R d).zeta j)
  rw [rowProbeProfile_xi, rowProbe_zeta]

private theorem rightCap_rawReading_det {r : ℕ} (R : SkewGluing.Profile r) (d : ℕ) :
    (Matrix.of (fun i j => letterOf physicalCoframeLetters
      (terminalRowLabel (R.xi 0) d (R.xi i) - R.zeta j))).det =
    algebraMap SkewGluing.Lambda PhysicalCoframeField
      (SkewGluing.cellSchur (rowProbeProfile R d).cells) := by
  rw [rightCap_rawReading_matrix, SkewGluing.cellSchur_cells]
  exact physical_schur_eq (rowProbeProfile R d)

set_option maxHeartbeats 1600000 in
/-- The same exact signed native assembly evaluates each actual right row cap, with
length zero giving the whole. The numerical selector positions stay in the original
coordinates; the shifted raw reading is applied only to matrix entries. -/
theorem markedActualBorder_rightCap_signed {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O)
    {n : ℕ} (X Y : Fin n → ℤ) (hX : Function.Injective X) (hY : Function.Injective Y)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t (SkewGluing.span O)).1)
    (hYset : Finset.univ.image Y = (markedGenericFlags η s t (SkewGluing.span O)).2) :
    let P := (SkewGluing.cellProfile O).2
    let R := (SkewGluing.cellProfile (η.compose O)).2
    ∃ ε : ℤˣ, ∀ d : ℕ,
      (coordinatePortBorder (fun i j =>
        letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) d i - j))
        X Y (fun i => P.xi i * η.period + s) (fun i => P.zeta i * η.period + t)
        (markedInsertRow η) (markedInsertCol η)).det =
      ((ε : ℤ) : PhysicalCoframeField) * algebraMap SkewGluing.Lambda PhysicalCoframeField
        (SkewGluing.cellSchur (rowProbeProfile R d).cells) := by
  intro P R
  obtain ⟨ε, hε⟩ := markedActualBorder_signed hη hf hph hO X Y hX hY hXset hYset
  refine ⟨ε, fun d => ?_⟩
  let a : ℤ → ℤ → PhysicalCoframeField :=
    fun i j => letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) d i - j)
  exact (hε a).trans (congrArg (fun q => ((ε : ℤ) : PhysicalCoframeField) * q)
    (rightCap_rawReading_det R d))

/-- The actual right endpoint is either an unremoved generic row or the final raw
outer port. In the second case it is at the true final residue and no generic row
has the same label. -/
theorem markedActualTerminalSlot {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O)
    {n : ℕ} (X : Fin n → ℤ)
    (hX : Finset.univ.image X = (markedGenericFlags η s t (SkewGluing.span O)).1) :
    let N := (SkewGluing.span (η.compose O) : ℤ)
    let P := (SkewGluing.cellProfile O).2
    let x := fun i => P.xi i * η.period + s
    ((∃ i, X i = N) ∧ (markedInsertRow η = false ∨ ∀ j, x j ≠ N)) ∨
      (markedInsertRow η = true ∧ x 0 = N ∧ s = (η.width : ℤ) ∧
        (∀ i, X i ≠ N) ∧ ∀ j, x j = N → j = 0) := by
  intro N P x
  let G := markedGenericFlags η s t (SkewGluing.span O)
  let Q := markedPhaseImage η.period s (SkewRibbonPeriod.betaX O)
  have hXR : Set.range X = (G.1 : Set ℤ) := range_eq_of_image_eq X _ hX
  have hxR : Set.range x = (Q : Set ℤ) := (markedActualPorts_range (η := η) O s t).1
  have hOcc := (markedActualPortOccupancy hη hph hO).1
  have hDis (hb : markedInsertRow η = true) : Disjoint (Set.range X) (Set.range x) := by
    rw [hXR, hxR]
    simpa only [hb, ite_true] using hOcc
  have hN : N ∈ SkewRibbonPeriod.betaX (η.compose O) := by
    change (SkewGluing.span (η.compose O) : ℤ) ∈ SkewRibbonPeriod.betaX (η.compose O)
    rw [SkewRibbonPeriod.span_eq_xi_zero (hη.isConnectedSkew_compose hO)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have he : (markedRawFlags η s t O).1 = SkewRibbonPeriod.betaX (η.compose O) :=
    congrArg Prod.fst (markedRawFlags_eq hη hf hph hO)
  rw [← he] at hN
  have ht : N ∈ Set.range X ∨ (markedInsertRow η = true ∧ N ∈ Set.range x) := by
    rw [hXR, hxR]
    cases hc : η.case <;> simp only [markedRawFlags, hc] at hN <;>
      simp only [markedInsertRow, hc, Bool.false_eq_true, false_and, or_false, true_and]
    · exact Finset.mem_union.mp hN
    · exact (Finset.mem_sdiff.mp hN).1
    · rcases Finset.mem_union.mp hN with h | h
      · exact Or.inl (Finset.mem_sdiff.mp h).1
      · exact Or.inr h
    · exact hN
  rcases ht with h | ⟨hb, j, hj⟩
  · refine Or.inl ⟨h, ?_⟩
    cases hb : markedInsertRow η
    · exact Or.inl rfl
    · exact Or.inr fun i hi => Set.disjoint_left.mp (hDis hb) h ⟨i, hi⟩
  · have hspan := SkewGluing.MarkedInner.span_compose hO hη
    have hPspan : P.xi 0 = (SkewGluing.span O : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hO).symm
    have hphase := (markedPhase_bounds hη hph).1.2
    have hlast {i} (hi : x i = N) : i = 0 := by
      by_contra hne
      have hlt := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hne)
      have hmul := mul_lt_mul_of_pos_right hlt hη.period_pos
      rw [hPspan] at hmul
      change P.xi i * η.period + s = N at hi
      change N = (SkewGluing.span O : ℤ) * η.period + η.width at hspan
      omega
    have hj₀ := hlast hj
    subst j
    have heq : s = (η.width : ℤ) := by
      change P.xi 0 * η.period + s = N at hj
      rw [hPspan] at hj
      change N = (SkewGluing.span O : ℤ) * η.period + η.width at hspan
      omega
    exact Or.inr ⟨hb, hj, heq, fun i hi => Set.disjoint_left.mp (hDis hb) ⟨i, hi⟩ ⟨0, hj⟩,
      fun _ => hlast⟩

/-- The actual effective response of a coordinate border. Equations and unknowns are
still ordered separately; the two selector directions are not interchanged. -/
noncomputable def markedPortEffective {K I J : Type*} [Field K] [Fintype I]
    [DecidableEq I] (D : Matrix (I ⊕ J) (I ⊕ J) K) : Matrix J J K :=
  D.submatrix Sum.inr Sum.inr -
    D.submatrix Sum.inr Sum.inl * (D.submatrix Sum.inl Sum.inl)⁻¹ *
      D.submatrix Sum.inl Sum.inr

theorem markedPortEffective_det {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (D : Matrix (I ⊕ J) (I ⊕ J) K)
    (hD : (D.submatrix Sum.inl Sum.inl).det ≠ 0) :
    D.det = (D.submatrix Sum.inl Sum.inl).det * (markedPortEffective D).det := by
  let A := D.submatrix Sum.inl Sum.inl
  let U := D.submatrix Sum.inl Sum.inr
  let W := D.submatrix Sum.inr Sum.inl
  let Z := D.submatrix Sum.inr Sum.inr
  have h : Matrix.fromBlocks A U W Z = D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  exact (congrArg (fun B : Matrix (I ⊕ J) (I ⊕ J) K => B.det) h).symm.trans
    (markedBordered_det A U W Z hD)

set_option maxHeartbeats 1800000 in
/-- The single effective position of the genuine row calibrator is read with its
full signed cap, not by adjoining an observation to the lower packet. The same
permutation sign serves all lengths, and only the actual basis determinant is divided
out. -/
theorem markedRightCalibration_effective {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {j : ℕ} (hj : 0 < j)
    {n : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t j).1)
    (hYset : Finset.univ.image Y = (markedGenericFlags η s t j).2)
    (hTop : ∀ i, X i ≤ (SkewGluing.span (markedRowCells η j) : ℤ)) :
    let O := SkewGluing.rowCells 0 (j : ℤ)
    let P := (SkewGluing.cellProfile O).2
    let R := (SkewGluing.cellProfile (markedRowCells η j)).2
    let D (cap : ℕ) := coordinatePortBorder (fun x y =>
      letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) cap x - y))
      X Y (fun i => P.xi i * η.period + s) (fun i => P.zeta i * η.period + t)
      (markedInsertRow η) (markedInsertCol η)
    ∃ ε : ℤˣ, ∀ cap : ℕ,
      ((D cap).submatrix Sum.inl Sum.inl).det * markedPortEffective (D cap) 0 0 =
        ((ε : ℤ) : PhysicalCoframeField) * markedRowDenominator η j *
          (markedRowHeadFactor η j * markedRowCap η j cap false) := by
  intro O P R D
  have hO : SkewGluing.IsConnectedSkew O :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast hj)
  have hm : SkewGluing.span O = j := SkewMarkedFactor.span_rowCells'
  have hX' : Finset.univ.image X = (markedGenericFlags η s t (SkewGluing.span O)).1 := by rwa [hm]
  have hY' : Finset.univ.image Y = (markedGenericFlags η s t (SkewGluing.span O)).2 := by rwa [hm]
  obtain ⟨ε, hε⟩ := markedActualBorder_rightCap_signed hη hf hph hO X Y
    hX.injective hY.injective hX' hY'
  have hzero : (SkewGluing.cellProfile O).1 = 0 := rowCells_profile_rank_zero hj
  let _ : Unique (Fin ((SkewGluing.cellProfile O).1 + 1)) :=
    ⟨⟨0⟩, fun i => Fin.ext (by have hi := i.isLt; omega)⟩
  have hheight (k : ℤ) :
      0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) k := by
    rw [hXset, hYset]
    exact markedGenericFlags_height_nonnegative hη hph hj k
  have hn : R.xi 0 = (SkewGluing.span (markedRowCells η j) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero (markedRowCells_connected hη hj)).symm
  refine ⟨ε, fun cap => ?_⟩
  have ha : ((D cap).submatrix Sum.inl Sum.inl).det ≠ 0 :=
    markedTerminalBasis_ne_zero X Y hX hY (fun i => hn.symm ▸ hTop i) hheight cap
  have hs := markedPortEffective_det (D cap) ha
  have hp : (markedPortEffective (D cap)).det = markedPortEffective (D cap) 0 0 := by
    rw [Matrix.det_unique]
    have hd : (default : Fin ((SkewGluing.cellProfile O).1 + 1)) = 0 := Subsingleton.elim _ _
    rw [hd]
  rw [hp] at hs
  have hc := markedRowCap_with_headFactor hη hj cap false
  change (algebraMap SkewGluing.Lambda PhysicalCoframeField
      (SkewGluing.cellSchur (rowProbeProfile R cap).cells)) / markedRowDenominator η j =
    markedRowHeadFactor η j * markedRowCap η j cap false at hc
  have hd : markedRowDenominator η j ≠ 0 := by
    rintro h
    apply markedRowHeadFactor_ne_zero hη hj
    simp [markedRowHeadFactor, h]
  rw [← hs]
  have he : (D cap).det = ((ε : ℤ) : PhysicalCoframeField) *
      algebraMap SkewGluing.Lambda PhysicalCoframeField
        (SkewGluing.cellSchur (rowProbeProfile R cap).cells) := hε cap
  rw [he, ← hc]
  field_simp [hd]

private theorem coordinatePortBorder_cap_singleRow {I J : Type*}
    [DecidableEq I] [DecidableEq J] (X Y : I → ℤ) (x y : J → ℤ)
    (b c : Bool) (N : ℤ) (p : I ⊕ J)
    (hX : ∀ i, X i = N → Sum.inl i = p)
    (hx : b = true → ∀ i, x i = N → Sum.inr i = p) (cap : ℕ) :
    let D (d : ℕ) := coordinatePortBorder (fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel N d i - j)) X Y x y b c
    D cap = (D 0).updateRow p ((D cap).row p) := by
  intro D
  ext i j
  by_cases h : i = p
  · subst i
    rw [Matrix.updateRow_self, Matrix.row_apply]
  · rw [Matrix.updateRow_ne h]
    rcases i with i | i
    · have hn : X i ≠ N := fun he => h (hX i he)
      rcases j with j | j <;>
        simp [D, coordinatePortBorder, Matrix.fromBlocks, terminalRowLabel, hn]
    · cases hb : b
      · rcases j with j | j <;> simp [D, coordinatePortBorder, Matrix.fromBlocks, hb]
      · have hn : x i ≠ N := fun he => h (hx hb i he)
        rcases j with j | j <;>
          simp [D, coordinatePortBorder, Matrix.fromBlocks, terminalRowLabel, hb, hn]

set_option maxHeartbeats 1200000 in
/-- In the actual native determinant the physical right cap changes only one row.
That row is either a real generic row or the true terminal raw port. Selectors and
their signed orders are unaltered. -/
theorem markedActualBorder_changedRow {η : SkewGluing.MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {O : SkewGluing.Diagram} (hO : SkewGluing.IsConnectedSkew O)
    {n : ℕ} (X Y : Fin n → ℤ) (hX : Function.Injective X)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t (SkewGluing.span O)).1) :
    let N := (SkewGluing.span (η.compose O) : ℤ)
    let P := (SkewGluing.cellProfile O).2
    let D (d : ℕ) := coordinatePortBorder (fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel N d i - j))
      X Y (fun i => P.xi i * η.period + s) (fun i => P.zeta i * η.period + t)
      (markedInsertRow η) (markedInsertCol η)
    ∃ p, ∀ d : ℕ, D d = (D 0).updateRow p ((D d).row p) := by
  intro N P D
  obtain ⟨⟨i, hi⟩, h⟩ | ⟨_, _, _, h, hlast⟩ := markedActualTerminalSlot hη hf hph hO X hXset
  · refine ⟨.inl i, fun d => coordinatePortBorder_cap_singleRow _ _ _ _ _ _ N _ ?_ ?_ d⟩
    · intro j hj
      exact congrArg Sum.inl (hX (hj.trans hi.symm))
    · intro hb j hj
      rcases h with he | he
      · exact nomatch (he.symm.trans hb)
      · exact (he j hj).elim
  · refine ⟨.inr 0, fun d => coordinatePortBorder_cap_singleRow _ _ _ _ _ _ N _ ?_ ?_ d⟩
    · exact fun i hi => (h i hi).elim
    · exact fun _ i hi => congrArg Sum.inr (hlast i hi)

end SelectorDeterminants

end SkewAreaInduction
