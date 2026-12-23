/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.SelfRotation

/-!
# A prefix square returns the actual earlier flags

The least-crossing theorem first gives the two cuts of the complete original
caps. Only then are the earlier solves evaluated and compared at their full
retained precision. This proves the square readout in `a26prefix:square`
without assuming either cut at the entrance.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalCoframe
  physicalEmbed physicalCoframe_map)

noncomputable section

variable {r l : ℕ}
local notation "K" => PhysicalCoframeField
private abbrev PrefixSeat (D : BetaDiagram (r + 1)) (l : ℕ) :=
  BeforeCut (rowPos D) (l + 1)
local notation "Idx" => Fin (l + 1)

/-- The positive-raw embedding retains each physical letter, including the fixed unit. -/
theorem positive_map_letter (k : ℕ) :
    positiveRawEmbedding (physicalCoframeLetters k) = physicalLetters k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [physicalLetters]
  · let j : ℕ+ := ⟨k, hk⟩
    unfold physicalCoframeLetters positiveRawEmbedding
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap CohRing CohField (physInclude (SkewGluing.hPos k)) = physicalLetters k
    rw [show SkewGluing.hPos k = MvPolynomial.X j from SkewGluing.hPos_pnat j,
      show physInclude (MvPolynomial.X j) = MvPolynomial.X (j : ℕ) from MvPolynomial.rename_X _ _,
      physicalLetters, ite_eq_right hk.ne']
    rfl

private def prefixRows (D : BetaDiagram (r + 1)) : PrefixSeat D l ↪ Idx where
  toFun i := ⟨rowPos D i.val, i.property⟩
  inj' := fun _ _ h => Subtype.ext ((rowPos_strictAnti D).injective (congrArg Fin.val h))

private def prefixCols (D : BetaDiagram (r + 1))
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) : PrefixSeat D l ↪ Idx where
  toFun i := ⟨colPos D i.val, (cut i.val).mp i.property⟩
  inj' := fun _ _ h => Subtype.ext ((colPos_strictAnti D).injective (congrArg Fin.val h))

private theorem prefix_rows_zero_absent (D : BetaDiagram (r + 1)) :
    0 ∉ Set.range (prefixRows (l := l) D) := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  exact (rowPos_pos D i.val).ne' he

private theorem prefix_cols_zero_absent (D : BetaDiagram (r + 1))
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) :
    0 ∉ Set.range (prefixCols D cut) := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  exact (colPos_pos D i.val).ne' he

private def earlier (D : BetaDiagram (r + 1)) :
    Matrix (PrefixSeat D l) (PrefixSeat D l) K :=
  (properMatrixOf physicalCoframeLetters D).toSquareBlockProp (fun i => rowPos D i < l + 1)

private theorem earlier_isUnit (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) : IsUnit (earlier (l := l) D) := by
  let A := properMatrixOf physicalCoframeLetters D
  have haMap : physicalEmbed.mapMatrix A =
      properMatrixOf SkewCoframeRigidity.UnitCase.normLetters D := by
    change physicalEmbed.mapMatrix (properMatrixOf physicalCoframeLetters D) = _
    rw [← properMatrixOf_map]
    exact congrArg (fun f => properMatrixOf f D)
      (funext SkewAreaInduction.physicalEmbed_letter)
  have haDet : A.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det haMap
    rw [← RingHom.map_det, hz, map_zero] at he
    exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero hD he.symm
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr haDet.isUnit
  let e := cutFlagEquiv (rowPos D) (l + 1)
  have hs : A.submatrix e e = Matrix.fromBlocks (earlier (l := l) D) 0
      (A.toBlock (fun i => ¬rowPos D i < l + 1) (fun i => rowPos D i < l + 1))
      (A.toSquareBlockProp (fun i => ¬rowPos D i < l + 1)) := by
    ext (i | i) (j | j)
    · rfl
    · have hj := (row_col_from_cut_iff cut j.val).mp (not_lt.mp j.property)
      change letterOf physicalCoframeLetters (D.row i.val.succ - D.col j.val.castSucc) = 0
      rw [← rowPos_sub_colPos]
      exact letterOf_of_neg _ (by have hi := i.property; omega)
    · rfl
    · rfl
  have hu : IsUnit (A.submatrix e e) := (Matrix.isUnit_submatrix_equiv e e).mpr hA
  rw [hs] at hu
  exact (Matrix.isUnit_fromBlocks_zero₁₂.mp hu).1

private theorem prefix_raw_matrix (D : BetaDiagram (r + 1))
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) :
    (physicalRawMatrix (l + 1)).submatrix (prefixRows D) (prefixCols D cut) =
      positiveRawEmbedding.mapMatrix (earlier (l := l) D) := by
  ext i j
  rw [Matrix.submatrix_apply, physical_raw_matrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  change letterOf physicalLetters ((rowPos D i.val : ℤ) - colPos D j.val) =
    positiveRawEmbedding (letterOf physicalCoframeLetters (D.row i.val.succ - D.col j.val.castSucc))
  rw [rowPos_sub_colPos, ← letterOf_map positiveRawEmbedding (map_zero _) _ _,
    show (fun k => positiveRawEmbedding (physicalCoframeLetters k)) = physicalLetters from
      funext positive_map_letter]

private theorem prefix_inverse_laws (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) :
    let A := (physicalRawMatrix (l + 1)).submatrix (prefixRows D) (prefixCols D cut)
    let B := positiveRawEmbedding.mapMatrix (earlier (l := l) D)⁻¹
    A * B = 1 ∧ B * A = 1 := by
  dsimp only
  rw [prefix_raw_matrix D cut]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (earlier_isUnit D hD cut)
  constructor
  · rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
  · rw [← map_mul, Matrix.nonsing_inv_mul _ hunit, map_one]

/-- The prefix physical cap is formed from the genuine earlier square, retaining
all its matched flags and taking its actual inverse. -/
def prefixPhysicalCap (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) : PhysicalCoframeCap l :=
  physicalCoframeCapOfEmbeddings (prefixRows D) (prefixCols D cut)
    (positiveRawEmbedding.mapMatrix (earlier (l := l) D)⁻¹)
    (prefix_rows_zero_absent D) (prefix_cols_zero_absent D cut)
    (prefix_inverse_laws D hD cut).1 (prefix_inverse_laws D hD cut).2

private theorem prefix_cap_preserves (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) :
    let C := prefixPhysicalCap D hD cut
    Set.range C.rowEmbedding = Set.range (prefixRows D) ∧
      Set.range C.colEmbedding = Set.range (prefixCols D cut) ∧
      C.negativeInverse = embeddedNegativeInverse (prefixRows D) (prefixCols D cut)
        (positiveRawEmbedding.mapMatrix (earlier (l := l) D)⁻¹) :=
  physical_coframe_cap_of_embeddings_preserves (prefixRows D) (prefixCols D cut)
    (positiveRawEmbedding.mapMatrix (earlier (l := l) D)⁻¹)
    (prefix_rows_zero_absent D) (prefix_cols_zero_absent D cut)
    (prefix_inverse_laws D hD cut).1 (prefix_inverse_laws D hD cut).2

private theorem embedded_action {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq T] (rows : I ↪ T) (cols : J ↪ T) (B : Matrix J I CohField) (v : T → CohField)
    (k : T) : (embeddedNegativeInverse rows cols B *ᵥ v) k =
      -∑ j : J, if k = cols j then (B *ᵥ (v ∘ rows)) j else 0 := by
  let R := (1 : Matrix T T CohField).submatrix rows id
  let C := ((1 : Matrix T T CohField).submatrix cols id).transpose
  have hR : R *ᵥ v = v ∘ rows := by
    funext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (rows i) (Finset.mem_univ _)]
    · change (1 : Matrix T T CohField) (rows i) (rows i) * v (rows i) = v (rows i)
      rw [Matrix.one_apply_eq, one_mul]
    · intro j _ hj
      change (1 : Matrix T T CohField) (rows i) j * v j = 0
      rw [Matrix.one_apply_ne' hj, zero_mul]
  change ((-(C * B * R)) *ᵥ v) k = _
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (1 : Matrix T T CohField) (cols j) k * (B *ᵥ (v ∘ rows)) j = _
  by_cases he : k = cols j
  · subst k
    rw [Matrix.one_apply_eq, one_mul, ite_eq_left rfl]
  · rw [ite_eq_right he, Matrix.one_apply_ne' he, zero_mul]

private theorem prefix_coefficients (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) (k : Idx) :
    coframeCoefficients (prefixPhysicalCap D hD cut).gauge k =
      positiveRawEmbedding ((coframeBeforeCut D (l + 1)).coeff k.val) := by
  let C := prefixPhysicalCap D hD cut
  let A := earlier (l := l) D
  let B := positiveRawEmbedding.mapMatrix A⁻¹
  let H := physicalRawMatrix (l + 1)
  let e : Idx → CohField := Pi.single 0 1
  let b : PrefixSeat D l → K := topVecOf physicalCoframeLetters D ∘ Subtype.val
  have hB : C.negativeInverse = embeddedNegativeInverse (prefixRows D) (prefixCols D cut) B :=
    (prefix_cap_preserves D hD cut).2.2
  have hx : (H *ᵥ e) ∘ prefixRows D = positiveRawEmbedding ∘ b := by
    change (Shields.toeplitzLower physicalLetters (l + 1) *ᵥ Pi.single 0 1) ∘ prefixRows D = _
    rw [toeplitz_lower_mulVec_first]
    funext i
    change physicalLetters (rowPos D i.val) = positiveRawEmbedding
      (letterOf physicalCoframeLetters (D.row i.val.succ - D.col (Fin.last r)))
    rw [← rowPos_cast, letterOf_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast,
      positive_map_letter]
  have hsol (i : PrefixSeat D l) : (B *ᵥ ((H *ᵥ e) ∘ prefixRows D)) i =
      positiveRawEmbedding ((A⁻¹ *ᵥ b) i) := by
    rw [hx]
    exact (positiveRawEmbedding.map_mulVec A⁻¹ b i).symm
  change (Shields.toeplitzLower C.coefficients (l + 1) *ᵥ Pi.single 0 1) k = _
  rw [toeplitz_lower_mulVec_first]
  change columnCoefficients (creationColumn C.negativeInverse H e) k.val = _
  rw [columnCoefficients, dite_eq_left k.isLt, hB, creationColumn, Pi.add_apply, embedded_action]
  unfold coframeBeforeCut
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, map_add, map_sum]
  congr 1
  · by_cases hk : k = 0
    · subst k
      simp [e]
    · have he : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
      simp [e, Pi.single_eq_of_ne hk, he]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : k = prefixCols D cut j ↔ k.val = colPos D j.val :=
      ⟨congrArg Fin.val, fun he => Fin.ext he⟩
    by_cases hk : k = prefixCols D cut j
    · rw [ite_eq_left hk, hsol, ite_eq_left (hs.mp hk), map_neg]
      rfl
    · rw [ite_eq_right hk, ite_eq_right (fun he => hk (hs.mpr he)), neg_zero, map_zero]

/-- The actual prefix coframe is the readout of the complete original coframe
below the already established cut. -/
theorem prefix_physical_cap_coframe (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) (k : Idx) :
    coframeCoefficients (prefixPhysicalCap D hD cut).gauge k =
      positiveRawEmbedding ((physicalCoframe D).coeff k.val) := by
  rw [prefix_coefficients, physical_coframe_coeff_eq_before_cut hD cut k.isLt]

/-- The actual earlier cap retains exactly the original flags below its cut. -/
theorem prefix_flag_membership (D : BetaDiagram (r + 1)) (hD : D.Connected)
    (cut : HasSquareCutBefore (rowPos D) (colPos D) (l + 1)) (k : Idx) :
    (k ∈ (prefixPhysicalCap D hD cut).rows ↔ k.val ∈ Set.range (rowPos D)) ∧
      (k ∈ (prefixPhysicalCap D hD cut).cols ↔ k.val ∈ Set.range (colPos D)) := by
  let C := prefixPhysicalCap D hD cut
  have hc := prefix_cap_preserves D hD cut
  change (k ∈ C.rows ↔ _) ∧ (k ∈ C.cols ↔ _)
  have hrows : k ∈ C.rows ↔ k ∈ Set.range (prefixRows D) := by
    change k ∈ (C.rows : Set Idx) ↔ _
    rw [← hc.1, C.range_rowEmbedding]
  have hcols : k ∈ C.cols ↔ k ∈ Set.range (prefixCols D cut) := by
    change k ∈ (C.cols : Set Idx) ↔ _
    rw [← hc.2.1, C.range_colEmbedding]
  constructor
  · rw [hrows]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ => ⟨⟨i, by rw [hi]; exact k.isLt⟩, Fin.ext hi⟩⟩
  · rw [hcols]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ => ⟨⟨i, (cut i).mpr (by rw [hi]; exact k.isLt)⟩, Fin.ext hi⟩⟩

/-- A native prefix square observed on two complete original proper caps returns
both genuine cuts, the two pairs of literal retained flag lists, and both native
coframe prefixes (`a26prefix:square`). The top row and bottom reference column of
each completed beta diagram are not proper flags. Precision two is included. -/
theorem native_prefix_square {r₁ r₂ r₀ : ℕ}
    {U : BetaDiagram (r₁ + 1)} {V : BetaDiagram (r₂ + 1)} {G : BetaDiagram (r₀ + 1)}
    (hU : U.Connected) (hV : V.Connected) (hG : G.Connected)
    (nU : IsNorm U) (nV : IsNorm V)
    (cG : HasSquareCutBefore (rowPos G) (colPos G) (l + 1))
    (hprod : ∀ k < l + 1, (physicalCoframe U * physicalCoframe V).coeff k =
      (physicalCoframe G * physicalCoframe G).coeff k) :
    HasSquareCutBefore (rowPos U) (colPos U) (l + 1) ∧
    HasSquareCutBefore (rowPos V) (colPos V) (l + 1) ∧
    ∀ k < l + 1,
      (k ∈ Set.range (rowPos U) ↔ k ∈ Set.range (rowPos G)) ∧
      (k ∈ Set.range (colPos U) ↔ k ∈ Set.range (colPos G)) ∧
      (k ∈ Set.range (rowPos V) ↔ k ∈ Set.range (rowPos G)) ∧
      (k ∈ Set.range (colPos V) ↔ k ∈ Set.range (colPos G)) ∧
      (physicalCoframe U).coeff k = (physicalCoframe G).coeff k ∧
      (physicalCoframe V).coeff k = (physicalCoframe G).coeff k := by
  have hcoh (k : ℕ) (hk : k < l + 1) :
      (coframe U * coframe V).coeff k = (coframe G * coframe G).coeff k := by
    simpa only [← Polynomial.coeff_map, Polynomial.map_mul, physicalCoframe_map] using
      congrArg physicalEmbed (hprod k hk)
  obtain ⟨cU, cV⟩ := paired_square_cut_of_product hU hV nU nV hG hG cG cG hcoh
  let U' := prefixPhysicalCap U hU cU
  let V' := prefixPhysicalCap V hV cV
  let G' := prefixPhysicalCap G hG cG
  have hp (k : Idx) := paired_coframe_product_restrict_at_cut hG hG hU hV cG cG cU cV
    hprod k.val k.isLt
  have hs : truncatedMul (coframeCoefficients U'.gauge) (coframeCoefficients V'.gauge) =
      truncatedMul (coframeCoefficients G'.gauge) (coframeCoefficients G'.gauge) := by
    have hU' : coframeCoefficients U'.gauge =
        fun k : Idx => ((coframeBeforeCut U (l + 1)).map positiveRawEmbedding).coeff k.val := by
      funext k; rw [Polynomial.coeff_map]; exact prefix_coefficients U hU cU k
    have hV' : coframeCoefficients V'.gauge =
        fun k : Idx => ((coframeBeforeCut V (l + 1)).map positiveRawEmbedding).coeff k.val := by
      funext k; rw [Polynomial.coeff_map]; exact prefix_coefficients V hV cV k
    have hG' : coframeCoefficients G'.gauge =
        fun k : Idx => ((coframeBeforeCut G (l + 1)).map positiveRawEmbedding).coeff k.val := by
      funext k; rw [Polynomial.coeff_map]; exact prefix_coefficients G hG cG k
    funext k
    rw [hU', hV', hG', truncated_mul_polynomial_coeff, truncated_mul_polynomial_coeff,
      ← Polynomial.map_mul, ← Polynomial.map_mul, Polynomial.coeff_map, Polynomial.coeff_map, hp k]
  obtain ⟨⟨hpU, hpV⟩, ⟨hrU, hcU⟩, hrV, hcV⟩ := native_square U' V' G' hs
  refine ⟨cU, cV, ?_⟩
  intro k hk
  let j : Idx := ⟨k, hk⟩
  have hu := prefix_flag_membership U hU cU j
  have hv := prefix_flag_membership V hV cV j
  have hg := prefix_flag_membership G hG cG j
  have heU := congrFun hpU j
  have heV := congrFun hpV j
  change coframeCoefficients (prefixPhysicalCap U hU cU).gauge j =
    coframeCoefficients (prefixPhysicalCap G hG cG).gauge j at heU
  change coframeCoefficients (prefixPhysicalCap V hV cV).gauge j =
    coframeCoefficients (prefixPhysicalCap G hG cG).gauge j at heV
  rw [prefix_physical_cap_coframe, prefix_physical_cap_coframe] at heU heV
  refine ⟨hu.1.symm.trans ((by rw [hrU] : j ∈ U'.rows ↔ j ∈ G'.rows).trans hg.1),
    hu.2.symm.trans ((by rw [hcU] : j ∈ U'.cols ↔ j ∈ G'.cols).trans hg.2),
    hv.1.symm.trans ((by rw [hrV] : j ∈ V'.rows ↔ j ∈ G'.rows).trans hg.1),
    hv.2.symm.trans ((by rw [hcV] : j ∈ V'.cols ↔ j ∈ G'.cols).trans hg.2),
    (RingHom.injective positiveRawEmbedding) heU, (RingHom.injective positiveRawEmbedding) heV⟩

private def boundedWeakRows (B : WeakCap r) (N : ℕ) : Fin (r + 1) → ℤ :=
  Fin.cases (N : ℤ) B.X

private theorem bounded_weak_rows_anti (B : WeakCap r) {N : ℕ}
    (hB : ∀ i, B.X i < (N : ℤ)) : StrictAnti (boundedWeakRows B N) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => exact hB j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j => exact B.X_anti (by simpa only [Fin.succ_lt_succ_iff] using hij)

/-- Add only the two exterior beta flags to the complete weak cap. These are
not flags of its proper matrix and do not change its coframe. -/
def boundedWeakCapBeta (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) : BetaDiagram (r + 1) where
  row := boundedWeakRows B N
  col := B.cols
  row_strictAnti := bounded_weak_rows_anti B hB
  col_strictAnti := B.cols_anti
  row_nonempty i := by
    cases i using Fin.lastCases with
    | last =>
      rw [B.cols_last]
      have hp : ∀ j : Fin (r + 1), 0 < boundedWeakRows B N j := by
        intro j
        cases j using Fin.cases with
        | zero =>
          change (0 : ℤ) < (N : ℤ)
          exact_mod_cast hN
        | succ j => exact (B.Y_pos j).trans_le (B.Y_le j)
      exact hp (Fin.last r)
    | cast i =>
      have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
      have hr := bounded_weak_rows_anti B hB hlt
      have hcol : B.cols i.castSucc ≤ boundedWeakRows B N i.succ := by
        simpa only [B.cols_castSucc, boundedWeakRows, Fin.cases_succ] using B.Y_le i
      exact hcol.trans_lt hr

private theorem bounded_weak_beta_connected (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) : (boundedWeakCapBeta B N hN hB).Connected := by
  refine ⟨Nat.succ_pos r, fun i hi => ?_⟩
  cases i using Fin.lastCases with
  | last =>
    have hi' : r + 1 < r + 1 := hi
    omega
  | cast i =>
    change B.cols i.castSucc ≤ boundedWeakRows B N i.succ
    simpa only [B.cols_castSucc, boundedWeakRows, Fin.cases_succ] using B.Y_le i

private theorem bounded_weak_beta_norm (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) : IsNorm (boundedWeakCapBeta B N hN hB) :=
  B.cols_last

private theorem bounded_weak_beta_rowPos (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    rowPos (boundedWeakCapBeta B N hN hB) = fun i => (B.X i).toNat := by
  funext i
  simp only [rowPos, boundedWeakCapBeta, boundedWeakRows, Fin.cases_succ, B.cols_last, sub_zero]

private theorem bounded_weak_beta_colPos (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    colPos (boundedWeakCapBeta B N hN hB) = fun i => (B.Y i).toNat := by
  funext i
  simp only [colPos, boundedWeakCapBeta, B.cols_castSucc, B.cols_last, sub_zero]

/-- The original weak-cap solve, with the true incoming column from zero and
all native row and column positions. No exterior flags occur in the inverse. -/
def weakCapPhysicalCoframe (B : WeakCap r) : K[X] :=
  let A : Matrix (Fin r) (Fin r) K := fun i j => letterOf physicalCoframeLetters (B.X i - B.Y j)
  let b : Fin r → K := fun i => letterOf physicalCoframeLetters (B.X i)
  1 + ∑ j : Fin r, Polynomial.C ((-(A⁻¹ *ᵥ b)) j) * Polynomial.X ^ (B.Y j).toNat

private theorem bounded_weak_beta_coframe (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    physicalCoframe (boundedWeakCapBeta B N hN hB) = weakCapPhysicalCoframe B := by
  let D := boundedWeakCapBeta B N hN hB
  have hA : properMatrixOf physicalCoframeLetters D =
      (fun i j => letterOf physicalCoframeLetters (B.X i - B.Y j) : Matrix (Fin r) (Fin r) K) := by
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, D, boundedWeakCapBeta, B.cols_castSucc,
      boundedWeakRows, Fin.cases_succ]
  have hb : topVecOf physicalCoframeLetters D =
      fun i => letterOf physicalCoframeLetters (B.X i) := by
    funext i
    simp only [topVecOf, D, boundedWeakCapBeta, boundedWeakRows, Fin.cases_succ, B.cols_last,
      sub_zero]
  change physicalCoframe D = weakCapPhysicalCoframe B
  unfold physicalCoframe coframeOf coframeVecOf weakCapPhysicalCoframe
  rw [hA, hb]
  simp only [D, bounded_weak_beta_colPos]

/-- The square theorem on arbitrary bounded weak caps, including empty caps and
genuine units. The weak head has all its flags strictly below the requested
precision; neither of the two original caps is cut at the entrance. -/
theorem weak_cap_native_prefix_square {r₁ r₂ r₀ n : ℕ}
    (U : WeakCap r₁) (V : WeakCap r₂) (G : WeakCap r₀)
    (hU : ∀ i, U.X i < ((n + 1 : ℕ) : ℤ))
    (hV : ∀ i, V.X i < ((n + 1 : ℕ) : ℤ))
    (hG : ∀ i, G.X i < ((l + 1 : ℕ) : ℤ))
    (hprod : ∀ k < l + 1,
      (weakCapPhysicalCoframe U * weakCapPhysicalCoframe V).coeff k =
      (weakCapPhysicalCoframe G * weakCapPhysicalCoframe G).coeff k) :
    HasSquareCutBefore (fun i => (U.X i).toNat) (fun i => (U.Y i).toNat) (l + 1) ∧
    HasSquareCutBefore (fun i => (V.X i).toNat) (fun i => (V.Y i).toNat) (l + 1) ∧
    ∀ k < l + 1,
      (k ∈ Set.range (fun i => (U.X i).toNat) ↔ k ∈ Set.range (fun i => (G.X i).toNat)) ∧
      (k ∈ Set.range (fun i => (U.Y i).toNat) ↔ k ∈ Set.range (fun i => (G.Y i).toNat)) ∧
      (k ∈ Set.range (fun i => (V.X i).toNat) ↔ k ∈ Set.range (fun i => (G.X i).toNat)) ∧
      (k ∈ Set.range (fun i => (V.Y i).toNat) ↔ k ∈ Set.range (fun i => (G.Y i).toNat)) ∧
      (weakCapPhysicalCoframe U).coeff k = (weakCapPhysicalCoframe G).coeff k ∧
      (weakCapPhysicalCoframe V).coeff k = (weakCapPhysicalCoframe G).coeff k := by
  let U' := boundedWeakCapBeta U (n + 1) (Nat.succ_pos n) hU
  let V' := boundedWeakCapBeta V (n + 1) (Nat.succ_pos n) hV
  let G' := boundedWeakCapBeta G (l + 1) (Nat.succ_pos l) hG
  have cG : HasSquareCutBefore (rowPos G') (colPos G') (l + 1) := by
    simp only [G', bounded_weak_beta_rowPos, bounded_weak_beta_colPos]
    intro i
    have hrow : (G.X i).toNat < l + 1 := by have := hG i; omega
    have hcol : (G.Y i).toNat < l + 1 := by
      have := (G.Y_le i).trans_lt (hG i)
      omega
    exact ⟨fun _ => hcol, fun _ => hrow⟩
  have hp (k : ℕ) (hk : k < l + 1) :
      (physicalCoframe U' * physicalCoframe V').coeff k =
      (physicalCoframe G' * physicalCoframe G').coeff k := by
    simpa only [U', V', G', bounded_weak_beta_coframe] using hprod k hk
  have h := native_prefix_square (bounded_weak_beta_connected _ _ _ hU)
    (bounded_weak_beta_connected _ _ _ hV) (bounded_weak_beta_connected _ _ _ hG)
    (bounded_weak_beta_norm _ _ _ hU) (bounded_weak_beta_norm _ _ _ hV) cG hp
  simpa only [U', V', G', bounded_weak_beta_rowPos, bounded_weak_beta_colPos,
    bounded_weak_beta_coframe] using h

open SkewGluing (Diagram IsConnectedSkew cellSchur cellProfile rotate)
open SkewAreaInduction (cellPhysicalCoframe profileBetaDiagram profileBetaDiagram_connected)

/-- Two equal earlier source solves on the genuine directed cuts give an
original physical square on the complete coequal mate, not an equality of
restricted whole functions. This supplies the entrance of `native_prefix_square`
in the balanced branch of `a26admit:balanced-transfer`. -/
theorem coequal_paired_product_is_square_before_cut {A B : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (heq : cellSchur A = cellSchur B)
    {L : ℕ} (hL : L ≤ SkewGluing.span A)
    (cA : HasPhysicalSquareCutBefore A L) (cAr : HasPhysicalSquareCutBefore (rotate A) L)
    (hhead : cellCoframeBeforeCut (rotate A) L = cellCoframeBeforeCut A L) :
    ∀ k < L, (cellPhysicalCoframe (rotate B) * cellPhysicalCoframe B).coeff k =
      (cellPhysicalCoframe A * cellPhysicalCoframe A).coeff k := by
  have hp (j : ℕ) (hj : j < L) :
      (cellPhysicalCoframe (rotate A)).coeff j = (cellPhysicalCoframe A).coeff j := by
    change (physicalCoframe (profileBetaDiagram (cellProfile (rotate A)).2)).coeff j =
      (physicalCoframe (profileBetaDiagram (cellProfile A).2)).coeff j
    rw [physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) cAr hj,
      physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) cA hj]
    exact congrArg (fun p : K[X] => p.coeff j) hhead
  intro k hk
  rw [original_paired_coframe_product_before_cut hA hB heq hL k hk,
    Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [hp _ (by omega)]

end

end SkewRestorationBash
