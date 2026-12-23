/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import SkewRestorationBash.PhysicalRawShift

/-!
# Upper recognition of physical flags

The northeast rank increments are detected by the corresponding columns and
rows of the raw matrix. Lower triangular conjugation preserves each northeast
rank. The three rectangles at a corner lie on or above the diagonal, so their
ranks recover the literal flags in `a24cap:upper-recognition`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section Recognition

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
local notation "Mat" => Matrix ι ι K
local notation "Sel" => fun e => Matrix.submatrix (1 : Mat) e id
local notation "Inc" => fun e => Matrix.submatrix (1 : Mat) id e

private theorem select_mul {I J : Type*} (e : I → ι) (A : Matrix ι J K) :
    Sel e * A = A.submatrix e id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl ι) A

private theorem mul_include {I J : Type*} (A : Matrix J ι K) (e : I → ι) :
    A * Inc e = A.submatrix id e := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl ι) e A

variable {I C I' C' : Type*} [Fintype I] [Fintype C] [Fintype I'] [Fintype C']

omit [Fintype ι] in
private theorem embedded_eq (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) :
    embeddedNegativeInverse rows cols B = -(Inc cols * B * Sel rows) := by
  change -(Matrix.transpose (Sel cols) * B * Sel rows) = _
  rw [Matrix.transpose_submatrix, Matrix.transpose_one]

omit [Fintype ι] in
private theorem embedded_output_zero (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    {i j : ι} (hi : i ∉ Set.range cols) : embeddedNegativeInverse rows cols B i j = 0 := by
  rw [embedded_eq, Matrix.mul_assoc, Matrix.neg_apply]
  suffices (Inc cols * (B * Sel rows)) i j = 0 by rw [this, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : (Inc cols : Matrix ι C K) i k = 0 :=
    Matrix.one_apply_ne (fun he => hi ⟨k, he.symm⟩)
  rw [h, zero_mul]

omit [Fintype ι] in
private theorem embedded_input_zero (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    {i j : ι} (hj : j ∉ Set.range rows) : embeddedNegativeInverse rows cols B i j = 0 := by
  rw [embedded_eq, Matrix.neg_apply]
  suffices (Inc cols * B * Sel rows) i j = 0 by rw [this, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : (Sel rows : Matrix I ι K) k j = 0 :=
    Matrix.one_apply_ne (fun he => hj ⟨k, he⟩)
  rw [h, mul_zero]

omit [Fintype I] [Fintype C] in
private theorem selected_raw (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) :
    Sel rows * H * Inc cols = H.submatrix rows cols := by
  simp only [select_mul, mul_include, Matrix.submatrix_submatrix, Function.comp_id,
    Function.id_comp]

private theorem embedded_mul_raw_apply [DecidableEq C]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (B : Matrix C I K)
    (hBA : B * H.submatrix rows cols = 1) (i : ι) (c : C) :
    (embeddedNegativeInverse rows cols B * H) i (cols c) = -(1 : Mat) i (cols c) := by
  have h : (embeddedNegativeInverse rows cols B * H) * Inc cols = -Inc cols := by
    rw [embedded_eq, Matrix.neg_mul, Matrix.neg_mul]
    congr 1
    calc
      _ = Inc cols * (B * (Sel rows * H * Inc cols)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [selected_raw, hBA, Matrix.mul_one]
  rw [mul_include] at h
  exact congrArg (fun (A : Matrix ι C K) => A i c) h

private theorem raw_mul_embedded_apply [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (r : I) (j : ι) :
    (H * embeddedNegativeInverse rows cols B) (rows r) j = -(1 : Mat) (rows r) j := by
  have h : Sel rows * (H * embeddedNegativeInverse rows cols B) = -Sel rows := by
    rw [embedded_eq, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((Sel rows * H * Inc cols) * B) * Sel rows := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [selected_raw, hAB, Matrix.one_mul]
  rw [select_mul] at h
  exact congrArg (fun (A : Matrix I ι K) => A r j) h

/-- A column supported at or after `c` can reach the corner output while vanishing on
all earlier outputs. This is the witness for the output-row rank jump. -/
def northeastOutputWitness (P : Mat) (c : ι) : Prop :=
  ∃ v : ι → K, (∀ j < c, v j = 0) ∧
    (∀ i < c, (P *ᵥ v) i = 0) ∧ (P *ᵥ v) c ≠ 0

/-- A row supported at or before `c` can reach the corner input while vanishing on
all later inputs. This is the witness for the input-column rank jump. -/
def northeastInputWitness (P : Mat) (c : ι) : Prop :=
  ∃ v : ι → K, (∀ i, c < i → v i = 0) ∧
    (∀ j, c < j → (v ᵥ* P) j = 0) ∧ (v ᵥ* P) c ≠ 0

/-- The raw northeast output test detects the original column flags, which are the
rows of the negative embedded inverse. -/
theorem embedded_output_witness_iff [DecidableEq C]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hBA : B * H.submatrix rows cols = 1) (c : ι) :
    northeastOutputWitness (embeddedNegativeInverse rows cols B) c ↔ c ∈ Set.range cols := by
  constructor
  · rintro ⟨v, _, _, hnz⟩
    by_contra hc
    apply hnz
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [embedded_output_zero rows cols B hc, zero_mul]
  · rintro ⟨k, rfl⟩
    refine ⟨H.col (cols k), fun j hj => hH hj, ?_, ?_⟩
    · intro i hi
      change (embeddedNegativeInverse rows cols B * H) i (cols k) = 0
      rw [embedded_mul_raw_apply rows cols H B hBA, Matrix.one_apply_ne hi.ne, neg_zero]
    · change (embeddedNegativeInverse rows cols B * H) (cols k) (cols k) ≠ 0
      rw [embedded_mul_raw_apply rows cols H B hBA, Matrix.one_apply_eq]
      exact neg_ne_zero.mpr one_ne_zero

/-- The raw northeast input test detects the original row flags, which are the
columns of the negative embedded inverse. -/
theorem embedded_input_witness_iff [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (c : ι) :
    northeastInputWitness (embeddedNegativeInverse rows cols B) c ↔ c ∈ Set.range rows := by
  constructor
  · rintro ⟨v, _, _, hnz⟩
    by_contra hc
    apply hnz
    rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [embedded_input_zero rows cols B hc, mul_zero]
  · rintro ⟨k, rfl⟩
    refine ⟨H.row (rows k), fun i hi => hH hi, ?_, ?_⟩
    · intro j hj
      change (H * embeddedNegativeInverse rows cols B) (rows k) j = 0
      rw [raw_mul_embedded_apply rows cols H B hAB, Matrix.one_apply_ne hj.ne, neg_zero]
    · change (H * embeddedNegativeInverse rows cols B) (rows k) (rows k) ≠ 0
      rw [raw_mul_embedded_apply rows cols H B hAB, Matrix.one_apply_eq]
      exact neg_ne_zero.mpr one_ne_zero

private theorem lower_inv (G : Matˣ) (hG : (G : Mat).IsLowerTriangular) :
    (↑G⁻¹ : Mat).IsLowerTriangular := by
  let := G.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG

private theorem normalized_inverse_undo (G : Matˣ) (P : Mat) :
    normalizedInverse G⁻¹ (normalizedInverse G P) = P := by
  change (↑((G⁻¹)⁻¹) : Mat) * ((↑G⁻¹ : Mat) * P * (↑G : Mat)) * (↑G⁻¹ : Mat) = P
  rw [inv_inv]
  calc
    _ = ((G : Mat) * (↑G⁻¹ : Mat)) * P * ((G : Mat) * (↑G⁻¹ : Mat)) := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

omit [Fintype ι] in
/-- Equal physical flag sets force the same embedded inverse, independently of the
indexing of the two copies of each set. -/
theorem embedded_inverse_eq_of_flag_ranges [Finite ι] [DecidableEq C] [DecidableEq I']
    (rows : I ↪ ι) (cols : C ↪ ι) (rows' : I' ↪ ι) (cols' : C' ↪ ι) (H : Mat)
    (B : Matrix C I K) (B' : Matrix C' I' K)
    (hBA : B * H.submatrix rows cols = 1) (hAB' : H.submatrix rows' cols' * B' = 1)
    (hr : Set.range rows = Set.range rows') (hc : Set.range cols = Set.range cols') :
    embeddedNegativeInverse rows cols B = embeddedNegativeInverse rows' cols' B' := by
  let := Fintype.ofFinite ι
  let P := embeddedNegativeInverse rows cols B
  let Q := embeddedNegativeInverse rows' cols' B'
  change P = Q
  have hPQ : (P * H) * Q = (-1 : Mat) * Q := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ Set.range cols
    · obtain ⟨l, rfl⟩ := hk
      rw [show (P * H) i (cols l) = -(1 : Mat) i (cols l) from
        embedded_mul_raw_apply rows cols H B hBA i l, Matrix.neg_apply]
    · have hQ : Q k j = 0 := embedded_output_zero rows' cols' B' (hc ▸ hk)
      rw [hQ, mul_zero, mul_zero]
  have hQP : P * (H * Q) = P * (-1 : Mat) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ Set.range rows'
    · obtain ⟨l, rfl⟩ := hk
      rw [show (H * Q) (rows' l) j = -(1 : Mat) (rows' l) j from
        raw_mul_embedded_apply rows' cols' H B' hAB' l j, Matrix.neg_apply]
    · have hP : P i k = 0 := embedded_input_zero rows cols B (hr.symm ▸ hk)
      rw [hP, zero_mul, zero_mul]
  apply neg_injective
  calc
    -P = P * (-1 : Mat) := by rw [Matrix.mul_neg, Matrix.mul_one]
    _ = P * (H * Q) := hQP.symm
    _ = (P * H) * Q := (Matrix.mul_assoc _ _ _).symm
    _ = (-1 : Mat) * Q := hPQ
    _ = -Q := by rw [Matrix.neg_mul, Matrix.one_mul]

end Recognition

section NortheastRank

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
local notation "Mat" => Matrix ι ι K

private theorem lower_mul_toBlock (A P : Mat) (hA : A.IsLowerTriangular)
    (p q : ι → Prop) [DecidablePred p]
    (hp : ∀ i j, p i → ¬ p j → i < j) :
    (A * P).toBlock p q = A.toBlock p p * P.toBlock p q := by
  rw [Matrix.toBlock_mul_eq_add p p q]
  have hzero : A.toBlock p (fun i => ¬ p i) = 0 := by
    ext i j
    exact hA (hp i j i.property j.property)
  rw [hzero, Matrix.zero_mul, add_zero]

private theorem toBlock_mul_lower (P A : Mat) (hA : A.IsLowerTriangular)
    (p q : ι → Prop) [DecidablePred q]
    (hq : ∀ i j, ¬ q i → q j → i < j) :
    (P * A).toBlock p q = P.toBlock p q * A.toBlock q q := by
  rw [Matrix.toBlock_mul_eq_add p q q]
  have hzero : A.toBlock (fun i => ¬ q i) q = 0 := by
    ext i j
    exact hA (hq i j i.property j.property)
  rw [hzero, Matrix.mul_zero, add_zero]

private theorem northeast_rank_normalized_le (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (P : Mat) (p q : ι → Prop) [DecidablePred q]
    (hp : ∀ i j, p i → ¬ p j → i < j) (hq : ∀ i j, ¬ q i → q j → i < j) :
    ((normalizedInverse G P).toBlock p q).rank ≤ (P.toBlock p q).rank := by
  classical
  rw [normalizedInverse, toBlock_mul_lower _ _ hG p q hq,
    lower_mul_toBlock _ _ (lower_inv G hG) p q hp]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Every northeast rectangular rank is invariant under lower triangular
conjugation (`a24cap:upper-recognition`). An initial row interval and a final
column interval may use either a weak or a strict endpoint, and may be empty. -/
theorem northeast_rank_normalized (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (P : Mat) (p q : ι → Prop) [DecidablePred q]
    (hp : ∀ i j, p i → ¬ p j → i < j) (hq : ∀ i j, ¬ q i → q j → i < j) :
    ((normalizedInverse G P).toBlock p q).rank = (P.toBlock p q).rank := by
  apply le_antisymm (northeast_rank_normalized_le G hG P p q hp hq)
  simpa only [normalized_inverse_undo] using
    northeast_rank_normalized_le G⁻¹ (lower_inv G hG) (normalizedInverse G P) p q hp hq

omit [LinearOrder ι] in
private theorem row_not_mem_span_of_witness (P : Mat) (p q : ι → Prop)
    (c : ι) (v : ι → K) (hv : ∀ j, ¬q j → v j = 0)
    (hw : ∀ i, p i → (P *ᵥ v) i = 0) (hn : (P *ᵥ v) c ≠ 0) :
    (fun j : {j // q j} => P c j) ∉ Submodule.span K (Set.range (P.toBlock p q).row) := by
  classical
  let d : ({j // q j} → K) →ₗ[K] K := dotProductBilin K K (v ∘ Subtype.val)
  have hcut (i : ι) : d (fun j => P i j) = (P *ᵥ v) i := by
    change dotProduct (v ∘ Subtype.val) (fun j : {j // q j} => P i j) = _
    rw [dotProduct_comm]
    change (∑ j : {j // q j}, P i j * v j) = ∑ j : ι, P i j * v j
    have hz : (∑ j : {j // ¬q j}, P i j * v j) = 0 := by
      exact Finset.sum_eq_zero fun j _ => by rw [hv j j.property, mul_zero]
    rw [← Fintype.sum_subtype_add_sum_subtype q (fun j => P i j * v j), hz, add_zero]
  have hspan : Submodule.span K (Set.range (P.toBlock p q).row) ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr ((hcut i).trans (hw i i.property))
  intro hc
  exact hn ((hcut c).symm.trans (LinearMap.mem_ker.mp (hspan hc)))

omit [LinearOrder ι] in
private theorem rank_toBlock_row_increment (P : Mat) (p p' q : ι → Prop)
    [DecidablePred q] (c : ι) (he : ∀ i, p' i ↔ p i ∨ i = c)
    (flag : Prop) [Decidable flag]
    (hpos : flag → ∃ v : ι → K, (∀ j, ¬q j → v j = 0) ∧
      (∀ i, p i → (P *ᵥ v) i = 0) ∧ (P *ᵥ v) c ≠ 0)
    (hzero : ¬flag → ∀ j, P c j = 0) :
    (P.toBlock p' q).rank - (P.toBlock p q).rank = if flag then 1 else 0 := by
  let r : {j // q j} → K := fun j => P c j
  let s := Set.range (P.toBlock p q).row
  have hset : Set.range (P.toBlock p' q).row = insert r s := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      rcases (he i).mp i.property with hi | hi
      · exact Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩
      · exact Set.mem_insert_iff.mpr (Or.inl (funext fun j => congrArg (fun k : ι => P k j) hi))
    · rw [Set.mem_insert_iff]
      rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨c, (he c).mpr (Or.inr rfl)⟩, rfl⟩
      · exact ⟨⟨i, (he i).mpr (Or.inl i.property)⟩, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hset,
    Submodule.span_insert, sup_comm]
  change Module.finrank K
      (Submodule.span K s ⊔ Submodule.span K {r} : Submodule K ({j // q j} → K)) -
    Module.finrank K (Submodule.span K s) = _
  by_cases hf : flag
  · obtain ⟨v, hv, hw, hn⟩ := hpos hf
    have hr : r ∉ Submodule.span K s := row_not_mem_span_of_witness P p q c v hv hw hn
    rw [Submodule.finrank_sup_span_singleton hr, ite_eq_left hf, Nat.add_sub_cancel_left]
  · have hr : r = 0 := funext fun j => hzero hf j
    have hle : Submodule.span K {r} ≤ Submodule.span K s :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (by rw [hr]; exact Submodule.zero_mem _)
    rw [sup_eq_left.mpr hle, Nat.sub_self, ite_eq_right hf]

variable {I C : Type*} [Fintype I] [Fintype C]

open Classical in
/-- In the raw inverse, the output-row rank increment is exactly the column
flag indicator. The retained physical column supplies the separating vector. -/
theorem embedded_output_rank_increment [DecidableEq C]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hBA : B * H.submatrix rows cols = 1) (c : ι) :
    let P := embeddedNegativeInverse rows cols B
    (P.toBlock (· ≤ c) (c ≤ ·)).rank - (P.toBlock (· < c) (c ≤ ·)).rank =
      if c ∈ Set.range cols then 1 else 0 := by
  dsimp only
  refine rank_toBlock_row_increment _ _ _ _ c (fun _ => le_iff_lt_or_eq)
    (c ∈ Set.range cols) ?_ ?_
  · intro hc
    obtain ⟨v, hv, hw, hn⟩ := (embedded_output_witness_iff rows cols H hH B hBA c).mpr hc
    exact ⟨v, fun j hj => hv j (lt_of_not_ge hj), hw, hn⟩
  · exact fun hc _ => embedded_output_zero rows cols B hc

open Classical in
/-- In the raw inverse, the input-column rank increment is exactly the row
flag indicator. Transposition interchanges the two rank computations. -/
theorem embedded_input_rank_increment [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (c : ι) :
    let P := embeddedNegativeInverse rows cols B
    (P.toBlock (· ≤ c) (c ≤ ·)).rank - (P.toBlock (· ≤ c) (c < ·)).rank =
      if c ∈ Set.range rows then 1 else 0 := by
  let P := embeddedNegativeInverse rows cols B
  change (P.toBlock (· ≤ c) (c ≤ ·)).rank - (P.toBlock (· ≤ c) (c < ·)).rank = _
  have ht (q : ι → Prop) : (P.transpose.toBlock q (· ≤ c)).transpose = P.toBlock (· ≤ c) q := rfl
  rw [← ht (c ≤ ·), ← ht (c < ·), Matrix.rank_transpose, Matrix.rank_transpose]
  have he (i : ι) : c ≤ i ↔ c < i ∨ i = c :=
    ⟨fun hi => hi.lt_or_eq.imp id Eq.symm, fun hi => hi.elim le_of_lt (fun h => h.symm.le)⟩
  refine rank_toBlock_row_increment _ _ _ _ c he (c ∈ Set.range rows) ?_ ?_
  · intro hc
    obtain ⟨v, hv, hw, hn⟩ := (embedded_input_witness_iff rows cols H hH B hAB c).mpr hc
    exact ⟨v, fun j hj => hv j (lt_of_not_ge hj), by simpa only [Matrix.mulVec_transpose] using hw,
      by simpa only [Matrix.mulVec_transpose] using hn⟩
  · exact fun hc _ => embedded_input_zero rows cols B hc

open Classical in
/-- The first formula of `a24cap:rank-increments` for the actual normalized inverse. -/
theorem normalized_embedded_output_rank_increment [DecidableEq C]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hBA : B * H.submatrix rows cols = 1) (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (c : ι) :
    let Q := normalizedInverse G (embeddedNegativeInverse rows cols B)
    (Q.toBlock (· ≤ c) (c ≤ ·)).rank - (Q.toBlock (· < c) (c ≤ ·)).rank =
      if c ∈ Set.range cols then 1 else 0 := by
  let P := embeddedNegativeInverse rows cols B
  dsimp only
  have hr (i j : ι) (hi : i ≤ c) (hj : ¬ j ≤ c) : i < j := hi.trans_lt (lt_of_not_ge hj)
  have hs (i j : ι) (hi : i < c) (hj : ¬ j < c) : i < j := hi.trans_le (le_of_not_gt hj)
  have hc (i j : ι) (hi : ¬ c ≤ i) (hj : c ≤ j) : i < j := (lt_of_not_ge hi).trans_le hj
  rw [northeast_rank_normalized G hG P _ _ hr hc, northeast_rank_normalized G hG P _ _ hs hc]
  exact embedded_output_rank_increment rows cols H hH B hBA c

open Classical in
/-- The second formula of `a24cap:rank-increments` for the actual normalized inverse. -/
theorem normalized_embedded_input_rank_increment [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (hH : H.IsLowerTriangular) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (c : ι) :
    let Q := normalizedInverse G (embeddedNegativeInverse rows cols B)
    (Q.toBlock (· ≤ c) (c ≤ ·)).rank - (Q.toBlock (· ≤ c) (c < ·)).rank =
      if c ∈ Set.range rows then 1 else 0 := by
  let P := embeddedNegativeInverse rows cols B
  dsimp only
  have hr (i j : ι) (hi : i ≤ c) (hj : ¬ j ≤ c) : i < j := hi.trans_lt (lt_of_not_ge hj)
  have hc (i j : ι) (hi : ¬ c ≤ i) (hj : c ≤ j) : i < j := (lt_of_not_ge hi).trans_le hj
  have hs (i j : ι) (hi : ¬ c < i) (hj : c < j) : i < j := (le_of_not_gt hi).trans_lt hj
  rw [northeast_rank_normalized G hG P _ _ hr hc, northeast_rank_normalized G hG P _ _ hr hs]
  exact embedded_input_rank_increment rows cols H hH B hAB c

variable {I' C' : Type*} [Fintype I'] [Fintype C']

/-- The diagonal and upper triangle of the normalized actual inverse determine both
physical flag sets and the entire embedded inverse (`a24cap:upper-recognition`). The
raw matrix need only be lower triangular, and the two lower gauges may differ. -/
theorem upper_recognition [DecidableEq I] [DecidableEq C] [DecidableEq I'] [DecidableEq C']
    (rows : I ↪ ι) (cols : C ↪ ι) (rows' : I' ↪ ι) (cols' : C' ↪ ι) (H : Mat)
    (hH : H.IsLowerTriangular) (B : Matrix C I K) (B' : Matrix C' I' K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1)
    (hAB' : H.submatrix rows' cols' * B' = 1) (hBA' : B' * H.submatrix rows' cols' = 1)
    (G G' : Matˣ) (hG : (G : Mat).IsLowerTriangular) (hG' : (G' : Mat).IsLowerTriangular)
    (hupper : ∀ i j, i ≤ j → normalizedInverse G (embeddedNegativeInverse rows cols B) i j =
      normalizedInverse G' (embeddedNegativeInverse rows' cols' B') i j) :
    Set.range rows = Set.range rows' ∧ Set.range cols = Set.range cols' ∧
      embeddedNegativeInverse rows cols B = embeddedNegativeInverse rows' cols' B' := by
  classical
  let Q := normalizedInverse G (embeddedNegativeInverse rows cols B)
  let Q' := normalizedInverse G' (embeddedNegativeInverse rows' cols' B')
  have hblock (p q : ι → Prop) (h : ∀ i j, p i → q j → i ≤ j) :
      Q.toBlock p q = Q'.toBlock p q := by
    ext i j
    exact hupper i j (h i j i.property j.property)
  have h00 (c : ι) : Q.toBlock (· ≤ c) (c ≤ ·) = Q'.toBlock (· ≤ c) (c ≤ ·) :=
    hblock _ _ fun _ _ hi hj => hi.trans hj
  have h01 (c : ι) : Q.toBlock (· ≤ c) (c < ·) = Q'.toBlock (· ≤ c) (c < ·) :=
    hblock _ _ fun _ _ hi hj => hi.trans hj.le
  have h10 (c : ι) : Q.toBlock (· < c) (c ≤ ·) = Q'.toBlock (· < c) (c ≤ ·) :=
    hblock _ _ fun _ _ hi hj => hi.le.trans hj
  have hr : Set.range rows = Set.range rows' := by
    ext c
    have h := normalized_embedded_input_rank_increment rows cols H hH B hAB G hG c
    change (Q.toBlock (· ≤ c) (c ≤ ·)).rank - (Q.toBlock (· ≤ c) (c < ·)).rank = _ at h
    rw [h00 c, h01 c] at h
    have he := h.symm.trans
      (normalized_embedded_input_rank_increment rows' cols' H hH B' hAB' G' hG' c)
    by_cases h₁ : c ∈ Set.range rows <;> by_cases h₂ : c ∈ Set.range rows' <;> simp_all
  have hc : Set.range cols = Set.range cols' := by
    ext c
    have h := normalized_embedded_output_rank_increment rows cols H hH B hBA G hG c
    change (Q.toBlock (· ≤ c) (c ≤ ·)).rank - (Q.toBlock (· < c) (c ≤ ·)).rank = _ at h
    rw [h00 c, h10 c] at h
    have he := h.symm.trans
      (normalized_embedded_output_rank_increment rows' cols' H hH B' hBA' G' hG' c)
    by_cases h₁ : c ∈ Set.range cols <;> by_cases h₂ : c ∈ Set.range cols' <;> simp_all
  exact ⟨hr, hc, embedded_inverse_eq_of_flag_ranges rows cols rows' cols' H B B' hBA hAB' hr hc⟩

end NortheastRank

section ToeplitzRecognition

variable {n : ℕ} {K I C I' C' : Type*} [Field K]
variable [Fintype I] [Fintype C] [Fintype I'] [Fintype C']
local notation "CapMat" => Matrix (Fin (n + 1)) (Fin (n + 1)) K

private theorem lower_of_toeplitz (a : ℕ → K) :
    (Shields.toeplitzLower a (n + 1)).IsLowerTriangular := by
  intro i j hij
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]

/-- The own Toeplitz gauge of a physical embedded inverse, formed from its
complete creation column (`a24cap:definitions`). The output flag zero is absent. -/
noncomputable def physicalCapGauge (H : CapMat) (rows : I ↪ Fin (n + 1))
    (cols : C ↪ Fin (n + 1)) (B : Matrix C I K) (hzero : 0 ∉ Set.range cols) : CapMatˣ :=
  toeplitzGaugeUnit (n + 1)
    (a := columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B) H
      (Pi.single 0 1))) (by
    have hv : ((embeddedNegativeInverse rows cols B) *ᵥ (H *ᵥ Pi.single 0 1)) 0 = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [embedded_output_zero rows cols B hzero, zero_mul]
    have hz : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [columnCoefficients, dite_eq_left (Nat.zero_lt_succ n), hz]
    let e : Fin (n + 1) → K := Pi.single 0 1
    change e 0 + ((embeddedNegativeInverse rows cols B) *ᵥ (H *ᵥ e)) 0 = 1
    rw [hv, add_zero]
    exact Pi.single_eq_same 0 1)

/-- Agreeing diagonal and upper entries in the two *own* coframes force literal
equality of both flags and equality of the full normalized matrices
(`a24cap:upper-recognition`). The proof includes empty and unit flag pairs. -/
theorem physical_upper_recognition [DecidableEq I] [DecidableEq C]
    [DecidableEq I'] [DecidableEq C']
    (H : CapMat) (hH : H.IsLowerTriangular)
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (rows' : I' ↪ Fin (n + 1)) (cols' : C' ↪ Fin (n + 1))
    (B : Matrix C I K) (B' : Matrix C' I' K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1)
    (hAB' : H.submatrix rows' cols' * B' = 1) (hBA' : B' * H.submatrix rows' cols' = 1)
    (hz : 0 ∉ Set.range cols) (hz' : 0 ∉ Set.range cols') :
    let P := embeddedNegativeInverse rows cols B
    let P' := embeddedNegativeInverse rows' cols' B'
    let Q := normalizedInverse (physicalCapGauge H rows cols B hz) P
    let Q' := normalizedInverse (physicalCapGauge H rows' cols' B' hz') P'
    (∀ i j, i ≤ j → Q i j = Q' i j) →
      Set.range rows = Set.range rows' ∧ Set.range cols = Set.range cols' ∧ P = P' ∧ Q = Q' := by
  dsimp only
  intro hupper
  let G := physicalCapGauge H rows cols B hz
  let G' := physicalCapGauge H rows' cols' B' hz'
  obtain ⟨hr, hc, hp⟩ := upper_recognition rows cols rows' cols' H hH B B'
    hAB hBA hAB' hBA' G G' (lower_of_toeplitz _) (lower_of_toeplitz _) hupper
  refine ⟨hr, hc, hp, ?_⟩
  have hg : G = G' := by
    apply Units.ext
    let e : Fin (n + 1) → K := Pi.single 0 1
    change Shields.toeplitzLower
      (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B) H e)) (n + 1) =
      Shields.toeplitzLower
        (columnCoefficients (creationColumn (embeddedNegativeInverse rows' cols' B') H e)) (n + 1)
    rw [hp]
  change normalizedInverse G (embeddedNegativeInverse rows cols B) =
    normalizedInverse G' (embeddedNegativeInverse rows' cols' B')
  rw [hg, hp]

end ToeplitzRecognition

end SkewRestorationBash
