/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.CapRecognition.Cap
import SkewCoframeRigidity.Coframe.Coherent
import SkewRestorationBash.CoframeProductGradient

/-!
# Actual weak caps and their physical inverses

A bounded positive weak cap supplies the retained physical submatrix in
`a24cap:definitions`. The nonzero determinant of its complete board stays
nonzero after embedding the physical raw alphabet into the coframe field.
The row and column lists have separate inclusions; coincident row and column
labels are never deleted. The construction also applies to the empty cap.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (CompleteRing betaBoard complete)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters letterOf letterOf_map
  physInclude physInclude_injective physSpec physSpec_letterOf)

/-- Embed the fixed-unit physical generator ring into the coframe fraction field. -/
noncomputable def completeIntoCohField : CompleteRing →+* CohField :=
  (algebraMap CohRing CohField).comp physInclude.toRingHom

private theorem complete_into_coh_field_injective : Function.Injective completeIntoCohField :=
  (IsFractionRing.injective CohRing CohField).comp physInclude_injective

private theorem complete_into_coh_field_letter (k : ℤ) :
    completeIntoCohField (complete k) = letterOf physicalLetters k := by
  let e : CohRing →+* CohField := algebraMap CohRing CohField
  have hletters : (fun j : ℕ => e (physSpec (MvPolynomial.X j))) = physicalLetters := by
    funext j
    by_cases hj : j = 0 <;> simp [e, physSpec, physicalLetters, cohLetters, hj]
  change e (physInclude (complete k)) = _
  rw [← physSpec_letterOf, ← letterOf_map physSpec (map_zero physSpec),
    ← letterOf_map e (map_zero e), hletters]

variable {r n : ℕ}

private def positiveFlagEmbedding (x : Fin r → ℤ) (hx : StrictAnti x)
    (hpos : ∀ i, 0 < x i) (hbound : ∀ i, x i < ((n + 1 : ℕ) : ℤ)) : Fin r ↪ Fin (n + 1) where
  toFun i := ⟨(x i).toNat, by
    have hp := hpos i
    have hb := hbound i
    omega⟩
  inj' := by
    intro i j h
    apply hx.injective
    have hv := congrArg Fin.val h
    change (x i).toNat = (x j).toNat at hv
    have hpi := hpos i
    have hpj := hpos j
    omega

/-- Retained physical row flags. Both exterior coordinates are excluded: the weak cap
has positive labels and the true terminal label is `n+1`. -/
def weakCapRowEmbedding (c : WeakCap r) (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) :
    Fin r ↪ Fin (n + 1) :=
  positiveFlagEmbedding c.X c.X_anti (fun i => (c.Y_pos i).trans_le (c.Y_le i)) hbound

/-- Retained physical column flags, embedded independently of the rows. -/
def weakCapColEmbedding (c : WeakCap r) (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) :
    Fin r ↪ Fin (n + 1) :=
  positiveFlagEmbedding c.Y c.Y_anti c.Y_pos (fun i => (c.Y_le i).trans_lt (hbound i))

@[simp] theorem weak_cap_row_embedding_int (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) (i : Fin r) :
    ((weakCapRowEmbedding c hbound i).val : ℤ) = c.X i :=
  Int.toNat_of_nonneg ((c.Y_pos i).le.trans (c.Y_le i))

@[simp] theorem weak_cap_col_embedding_int (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) (i : Fin r) :
    ((weakCapColEmbedding c hbound i).val : ℤ) = c.Y i :=
  Int.toNat_of_nonneg (c.Y_pos i).le

private theorem weak_cap_row_embedding_ne_zero (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) (i : Fin r) :
    weakCapRowEmbedding c hbound i ≠ 0 := by
  intro hz
  have h := weak_cap_row_embedding_int c hbound i
  rw [hz] at h
  exact (ne_of_gt ((c.Y_pos i).trans_le (c.Y_le i))) h.symm

private theorem weak_cap_col_embedding_ne_zero (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) (i : Fin r) :
    weakCapColEmbedding c hbound i ≠ 0 := by
  intro hz
  have h := weak_cap_col_embedding_int c hbound i
  rw [hz] at h
  exact (ne_of_gt (c.Y_pos i)) h.symm

/-- The actual raw square cut in its complete decreasing row and column orders. -/
noncomputable def weakCapRawSubmatrix (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) : Matrix (Fin r) (Fin r) CohField :=
  (physicalRawMatrix (n + 1)).submatrix
    (weakCapRowEmbedding c hbound) (weakCapColEmbedding c hbound)

/-- The square cut is the image of the actual weak Jacobi–Trudi board: no diagonal
or triangular crossing is divided out. -/
theorem weak_cap_raw_submatrix_eq_map_betaBoard (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) :
    weakCapRawSubmatrix c hbound = (betaBoard c.X c.Y).map completeIntoCohField := by
  ext i j
  rw [weakCapRawSubmatrix, Matrix.submatrix_apply, physical_raw_matrix_apply,
    weak_cap_row_embedding_int, weak_cap_col_embedding_int]
  exact (complete_into_coh_field_letter (c.X i - c.Y j)).symm

/-- Weak feasibility, including ties on actual occupied flags, gives a nonzero determinant
in the physical field. -/
theorem weak_cap_raw_submatrix_det_ne_zero (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) : (weakCapRawSubmatrix c hbound).det ≠ 0 := by
  rw [weak_cap_raw_submatrix_eq_map_betaBoard]
  change (completeIntoCohField.mapMatrix (betaBoard c.X c.Y)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff completeIntoCohField complete_into_coh_field_injective).2 c.detA_ne_zero

private noncomputable def weakCapRawInverse (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) : Matrix (Fin r) (Fin r) CohField :=
  (weakCapRawSubmatrix c hbound)⁻¹

/-- The actual cap inverse is a right inverse, not an input to the construction. -/
theorem weak_cap_raw_mul_inverse (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) :
    weakCapRawSubmatrix c hbound * weakCapRawInverse c hbound = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (weak_cap_raw_submatrix_det_ne_zero c hbound))

/-- The very same matrix is a left inverse. -/
theorem weak_cap_inverse_mul_raw (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) :
    weakCapRawInverse c hbound * weakCapRawSubmatrix c hbound = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (weak_cap_raw_submatrix_det_ne_zero c hbound))

private noncomputable def flagEquiv {I : Type*} [Fintype I] (e : I ↪ Fin (n + 1)) :
    I ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩)

private theorem flag_equiv_symm_value {I : Type*} [Fintype I] (e : I ↪ Fin (n + 1))
    (i : ↥(Finset.univ.map e)) : e ((flagEquiv e).symm i) = i.val :=
  congrArg Subtype.val ((flagEquiv e).apply_symm_apply i)

/-- Reindex a physical weak inverse into its retained finite-set flags.
The two independent embeddings keep their exact ranges. -/
noncomputable def physicalCoframeCapOfEmbeddings {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I CohField)
    (hrows : 0 ∉ Set.range rows) (hcols : 0 ∉ Set.range cols)
    (hAB : (physicalRawMatrix (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix rows cols = 1) :
    PhysicalCoframeCap n := by
  let Rset := Finset.univ.map rows
  let Cset := Finset.univ.map cols
  let eR : I ≃ ↥Rset := flagEquiv rows
  let eC : C ≃ ↥Cset := flagEquiv cols
  let H := physicalRawMatrix (n + 1)
  let A := H.submatrix rows cols
  have hA : H.submatrix (Subtype.val : ↥Rset → Fin (n + 1))
      (Subtype.val : ↥Cset → Fin (n + 1)) = A.submatrix eR.symm eC.symm := by
    ext i j
    change H i.val j.val = H (rows (eR.symm i)) (cols (eC.symm j))
    rw [flag_equiv_symm_value rows i, flag_equiv_symm_value cols j]
  refine
    { rows := Rset
      cols := Cset
      row_zero_absent := ?_
      column_zero_absent := ?_
      inverse := B.submatrix eC.symm eR.symm
      raw_mul_inverse := ?_
      inverse_mul_raw := ?_ }
  · intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact hrows ⟨i, hi⟩
  · intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact hcols ⟨i, hi⟩
  · change H.submatrix (Subtype.val : ↥Rset → Fin (n + 1)) (Subtype.val : ↥Cset → Fin (n + 1)) *
      B.submatrix eC.symm eR.symm = 1
    have h : A * B = 1 := hAB
    rw [hA, Matrix.submatrix_mul_equiv A B eR.symm eC.symm eR.symm, h,
      Matrix.submatrix_one_equiv]
  · change B.submatrix eC.symm eR.symm *
      H.submatrix (Subtype.val : ↥Rset → Fin (n + 1)) (Subtype.val : ↥Cset → Fin (n + 1)) = 1
    have h : B * A = 1 := hBA
    rw [hA, Matrix.submatrix_mul_equiv B A eC.symm eR.symm eC.symm, h,
      Matrix.submatrix_one_equiv]

/-- Reindexing does not change either retained flag range nor the ambient negative inverse. -/
theorem physical_coframe_cap_of_embeddings_preserves {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I CohField)
    (hrows : 0 ∉ Set.range rows) (hcols : 0 ∉ Set.range cols)
    (hAB : (physicalRawMatrix (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix rows cols = 1) :
    let cap := physicalCoframeCapOfEmbeddings rows cols B hrows hcols hAB hBA
    Set.range cap.rowEmbedding = Set.range rows ∧ Set.range cap.colEmbedding = Set.range cols ∧
      cap.negativeInverse = embeddedNegativeInverse rows cols B := by
  let cap := physicalCoframeCapOfEmbeddings rows cols B hrows hcols hAB hBA
  change Set.range cap.rowEmbedding = Set.range rows ∧
    Set.range cap.colEmbedding = Set.range cols ∧
    cap.negativeInverse = embeddedNegativeInverse rows cols B
  have hr : Set.range cap.rowEmbedding = Set.range rows := by
    rw [cap.range_rowEmbedding]
    ext x
    change x ∈ Finset.univ.map rows ↔ x ∈ Set.range rows
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  have hc : Set.range cap.colEmbedding = Set.range cols := by
    rw [cap.range_colEmbedding]
    ext x
    change x ∈ Finset.univ.map cols ↔ x ∈ Set.range cols
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  exact ⟨hr, hc, embedded_inverse_eq_of_flag_ranges cap.rowEmbedding cap.colEmbedding rows cols
    (physicalRawMatrix (n + 1)) cap.inverse B cap.inverse_mul_raw hAB hr hc⟩

/-- The actual weak cap in physical finite-set coordinates. Its inverse and endpoint
exclusions are supplied by the complete weak lists. -/
noncomputable def physicalCoframeCapOfWeakCap (c : WeakCap r)
    (hbound : ∀ i, c.X i < ((n + 1 : ℕ) : ℤ)) : PhysicalCoframeCap n :=
  physicalCoframeCapOfEmbeddings (weakCapRowEmbedding c hbound) (weakCapColEmbedding c hbound)
    (weakCapRawInverse c hbound)
    (fun ⟨i, hi⟩ => weak_cap_row_embedding_ne_zero c hbound i hi)
    (fun ⟨i, hi⟩ => weak_cap_col_embedding_ne_zero c hbound i hi)
    (weak_cap_raw_mul_inverse c hbound) (weak_cap_inverse_mul_raw c hbound)

/-- The original product entrance for actual weak caps, with all inverse certificates
supplied by their flag lists. The upper-shift and literal recognition conclusions
of `a24cap:native-power` are separate. -/
theorem weighted_normalized_eq_of_weak_cap_product {ι : Type*} {size : ι → ℕ}
    (s : Finset ι) (weight : ι → ℕ) (caps : ∀ i, WeakCap (size i)) (base : WeakCap r)
    (hbound : ∀ i j, (caps i).X j < ((n + 1 : ℕ) : ℤ))
    (hbase : ∀ j, base.X j < ((n + 1 : ℕ) : ℤ))
    (hprod : coframeCoefficients (weightedCoframeProduct s weight
        (fun i => physicalCoframeCapOfWeakCap (caps i) (hbound i))) =
      coframeCoefficients ((physicalCoframeCapOfWeakCap base hbase).gauge ^ (∑ i ∈ s, weight i))) :
    (∑ i ∈ s, weight i • (physicalCoframeCapOfWeakCap (caps i) (hbound i)).normalized) =
      (∑ i ∈ s, weight i) • (physicalCoframeCapOfWeakCap base hbase).normalized :=
  weighted_normalized_eq_of_coframe_product s weight
    (fun i => physicalCoframeCapOfWeakCap (caps i) (hbound i))
    (physicalCoframeCapOfWeakCap base hbase) hprod

end SkewRestorationBash
