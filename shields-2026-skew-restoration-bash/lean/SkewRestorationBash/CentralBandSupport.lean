/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralLaurentEnergy
import SkewRestorationBash.LivePoleInventory
import SkewRestorationBash.PureCellGridCuts
import SkewRestorationBash.PureCellSynchronization

/-!
# Physical support of the central Laurent test

Actual cuts restrict the original inverse before it is conjugated. The later
component still receives the entire earlier creation column through the raw
crossing. The same rule retains the lower crossing beside a positioned high
child in `eq:central-laurent-R1`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField letterOf letterOf_of_neg)
open SkewCoframeRigidity.FixedCap (letterField cohLetters_mem_letterField)

noncomputable section

section FlagBands

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem units_at_cut {K : Type*} [Field K]
    (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : I → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col)) :
    IsUnit ((cutRawMatrix raw row col).toSquareBlockProp (fun i => row i < L)) ∧
      IsUnit ((cutRawMatrix raw row col).toSquareBlockProp (fun i => ¬row i < L)) := by
  let A := cutRawMatrix raw row col
  let e := cutFlagEquiv row L
  have ht : A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp (fun i => row i < L)) 0
      (A.toBlock (fun i => ¬row i < L) (fun i => row i < L))
      (A.toSquareBlockProp (fun i => ¬row i < L)) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · change raw ((row i.val : ℤ) - col j.val) = 0
      have hi := i.property
      have hj := (row_col_from_cut_iff hcut j.val).mp (not_lt.mp j.property)
      exact hneg _ (by omega)
    · rfl
    · rfl
  have hU := (Matrix.isUnit_submatrix_equiv e e).mpr hA
  rw [ht] at hU
  exact Matrix.isUnit_fromBlocks_zero₁₂.mp hU

/-- The two square cuts retain exactly these matched flag indices; a flag at
`a` is retained, while a flag at `b` belongs to the next block. -/
abbrev CentralBandFlags (row : I → ℕ) (a b : ℕ) :=
  BeforeCut (fun i : FromCut row a => row i.val) b

private theorem central_flag_band_unit {K : Type*} [Field K]
    (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0) (row col : I → ℕ) (a b : ℕ)
    (ha : HasSquareCutBefore row col a) (hb : HasSquareCutBefore row col b)
    (hA : IsUnit (cutRawMatrix raw row col)) :
    let e : CentralBandFlags row a b → I := fun i => i.val.val
    IsUnit ((cutRawMatrix raw row col).submatrix e e) := by
  let r : FromCut row a → ℕ := row ∘ Subtype.val
  let c : FromCut row a → ℕ := col ∘ Subtype.val
  have hU : IsUnit (cutRawMatrix raw r c) := (units_at_cut raw hneg row col a ha hA).2
  exact (units_at_cut raw hneg r c b (fun i => hb i.val) hU).1

private def bandEmbedding {N a d : ℕ} (e : I ↪ Fin N) {J : Type*}
    (f : J ↪ I) (hlo : ∀ i, a ≤ (e (f i)).val) (hhi : ∀ i, (e (f i)).val < a + d) :
    J ↪ Fin d where
  toFun i := ⟨(e (f i)).val - a, by have := hlo i; have := hhi i; omega⟩
  inj' := by
    intro i j h
    apply f.injective
    apply e.injective
    apply Fin.ext
    have hval := congrArg Fin.val h
    have hi := hlo i
    have hj := hlo j
    change (e (f i)).val - a = (e (f j)).val - a at hval
    omega

omit [Fintype I] [DecidableEq I] in
private theorem band_embedding_place {N a d : ℕ} (e : I ↪ Fin N) {J : Type*}
    (f : J ↪ I) (h : a + d ≤ N) (hlo : ∀ i, a ≤ (e (f i)).val)
    (hhi : ∀ i, (e (f i)).val < a + d) :
    ∀ i, strideWindow h (bandEmbedding e f hlo hhi i) = e (f i) := by
  intro i
  apply Fin.ext
  change a + ((e (f i)).val - a) = (e (f i)).val
  have := hlo i
  omega

private def bandFlagInclusion (row : I → ℕ) (a b : ℕ) : CentralBandFlags row a b ↪ I :=
  ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

/-- The translated row and column inclusions of the original two-cut band. -/
def centralBandEmbeddings {N a d : ℕ} (rows cols : I ↪ Fin N)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d)) :
    let J := CentralBandFlags (fun i => (rows i).val) a (a + d)
    (J ↪ Fin d) × (J ↪ Fin d) := by
  let E := bandFlagInclusion (fun i => (rows i).val) a (a + d)
  exact ⟨bandEmbedding rows E (fun i => Nat.le_of_not_gt i.val.property) (fun i => i.property),
    bandEmbedding cols E
      (fun i => (row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt i.val.property))
      (fun i => (hb _).mp i.property)⟩

omit [Fintype I] [DecidableEq I] in
private theorem band_inclusion_range {N a d : ℕ} (rows cols : I ↪ Fin N)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d))
    (i : I) : (a ≤ (cols i).val ∧ (cols i).val < a + d) ↔
      i ∈ Set.range (bandFlagInclusion (fun j => (rows j).val) a (a + d)) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨⟨i, not_lt.mpr ((row_col_from_cut_iff ha i).mpr hlo)⟩, (hb i).mpr hhi⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt j.val.property),
      (hb _).mp j.property⟩

/-- On a complete coordinate window bounded by two genuine square cuts,
restrict the full embedded inverse and obtain the native embedded inverse of
exactly its original flags. The identification is pointwise, including every
absent coordinate and every unit flag in the window. -/
theorem central_band_embedded_inverse {N a d : ℕ}
    (h : a + (d + 1) ≤ N + 1) (rows cols : I ↪ Fin (N + 1))
    (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (d + 1))) :
    let legs := centralBandEmbeddings rows cols ha hb
    (embeddedNegativeInverse rows cols B).submatrix (strideWindow h) (strideWindow h) =
      embeddedNegativeInverse legs.1 legs.2
        ((physicalRawMatrix (d + 1)).submatrix legs.1 legs.2)⁻¹ := by
  let r := fun i => (rows i).val
  let J := CentralBandFlags r a (a + (d + 1))
  let E := bandFlagInclusion r a (a + (d + 1))
  let legs := centralBandEmbeddings rows cols ha hb
  have hrow (i : J) : strideWindow h (legs.1 i) = rows (E i) :=
    band_embedding_place rows E h (fun j => Nat.le_of_not_gt j.val.property)
      (fun j => j.property) i
  have hcol (i : J) : strideWindow h (legs.2 i) = cols (E i) :=
    band_embedding_place cols E h
      (fun j => (row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt j.val.property))
      (fun j => (hb _).mp j.property) i
  exact embedded_inverse_of_original_window h rows cols legs.1 legs.2 E B ha hb
    (band_inclusion_range rows cols ha hb) hrow hcol hAB hBA

omit [Fintype I] [DecidableEq I] in
/-- A third actual square cut inside the selected band remains a square cut
for its translated row and column inclusions. -/
theorem central_inside_band_cut {N a d b : ℕ}
    (h : a + d ≤ N) (rows cols : I ↪ Fin N)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d))
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + b)) :
    let legs := centralBandEmbeddings rows cols ha hb
    HasSquareCutBefore (fun i => (legs.1 i).val) (fun i => (legs.2 i).val) b := by
  let E := bandFlagInclusion (fun i => (rows i).val) a (a + d)
  let legs := centralBandEmbeddings rows cols ha hb
  dsimp only
  intro i
  have hrow := congrArg Fin.val (band_embedding_place rows E h
    (fun i => Nat.le_of_not_gt i.val.property) (fun i => i.property) i)
  have hcol := congrArg Fin.val (band_embedding_place cols E h
    (fun i => (row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt i.val.property))
    (fun i => (hb _).mp i.property) i)
  change a + (legs.1 i).val = (rows (E i)).val at hrow
  change a + (legs.2 i).val = (cols (E i)).val at hcol
  have hh := hcut (E i)
  change ((rows (E i)).val < a + b ↔ (cols (E i)).val < a + b) at hh
  rw [← hrow, ← hcol, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left] at hh
  exact hh

/-- The actual whole gauge restricted to a square band. Both multipliers are
the original gauge, not the gauge obtained by creating from the selected band. -/
theorem central_normalized_band_of_cuts {N a d : ℕ} (h : a + (d + 1) ≤ N + 1)
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (d + 1)))
    (G : (Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)ˣ)
    (hG : (G : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular) :
    let legs := centralBandEmbeddings rows cols ha hb
    (normalizedInverse G (embeddedNegativeInverse rows cols B)).submatrix
      (strideWindow h) (strideWindow h) =
      normalizedInverse (regularWindowGauge h G hG)
        (embeddedNegativeInverse legs.1 legs.2
          ((physicalRawMatrix (d + 1)).submatrix legs.1 legs.2)⁻¹) := by
  dsimp only
  rw [normalized_regular_window h G (embeddedNegativeInverse rows cols B) hG
    (physical_embedded_inverse_has_cut rows cols B a ha hAB hBA)
    (physical_embedded_inverse_has_cut rows cols B (a + (d + 1)) hb hAB hBA),
    central_band_embedded_inverse h rows cols B hAB hBA ha hb]

private theorem slice_gauge_multiply {N : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (rows : R ↪ Fin N) (cols : C ↪ Fin N) (A : Matrix C R CohField)
    (U V : Matrix (Fin N) (Fin N) CohField) :
    U * embeddedNegativeInverse rows cols A * V =
      U.submatrix id cols * (-A) * V.submatrix rows id := by
  let Id : Matrix (Fin N) (Fin N) CohField := 1
  change U * -(Matrix.transpose (Id.submatrix cols id) * A * Id.submatrix rows id) * V = _
  have hswap : Matrix.transpose (Id.submatrix cols id) = Id.submatrix id cols := by
    rw [Matrix.transpose_submatrix]
    simp only [Id, Matrix.transpose_one]
  have hleft : U * Id.submatrix id cols = U.submatrix id cols := by
    simpa only [Id, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.mul_submatrix_one (Equiv.refl (Fin N)) cols U
  have hright : Id.submatrix rows id * V = V.submatrix rows id := by
    simpa only [Id, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.one_submatrix_mul rows (Equiv.refl (Fin N)) V
  simp only [hswap, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc
    _ = (U * Id.submatrix id cols) * A * (Id.submatrix rows id * V) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hleft, hright]

/-- The signed two-block column at one actual input. The three factors are
evaluated on the complete selected flag lists of the two intervals. -/
def centralTwoBlockColumn {N : ℕ} (rows cols : I ↪ Fin (N + 1)) (L : ℕ)
    (U V : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField) (u i : Fin (N + 1)) : CohField :=
  let row := fun j => (rows j).val
  let J₀ := BeforeCut row L
  let J₁ := FromCut row L
  let A := (physicalRawMatrix (N + 1)).submatrix rows cols
  let P := -(A.toSquareBlockProp (fun j => row j < L))⁻¹
  let R := -(A.toSquareBlockProp (fun j => ¬row j < L))⁻¹
  let K := A.toBlock (fun j => ¬row j < L) (fun j => row j < L)
  let U₀ : Matrix (Fin (N + 1)) J₀ CohField := U.submatrix id (cols ∘ Subtype.val)
  let U₁ : Matrix (Fin (N + 1)) J₁ CohField := U.submatrix id (cols ∘ Subtype.val)
  let v₀ : J₀ → CohField := fun j => V (rows j.val) u
  let v₁ : J₁ → CohField := fun j => V (rows j.val) u
  (U₁ *ᵥ (R *ᵥ v₁)) i + ((U₀ + U₁ * R * K) *ᵥ (P *ᵥ v₀)) i

/-- A column of the entire normalized cut band, in the original gauge.
This is the direct retained-flag form of the two-block column: the actual
raw crossing `K` and both triangular gauge crossings are present. -/
theorem central_two_block_selected_column {N : ℕ}
    (rows cols : I ↪ Fin (N + 1)) (L : ℕ)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
    (hA : IsUnit ((physicalRawMatrix (N + 1)).submatrix rows cols))
    (U V : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField) (u i : Fin (N + 1)) :
    (U * embeddedNegativeInverse rows cols
      ((physicalRawMatrix (N + 1)).submatrix rows cols)⁻¹ * V) i u =
      centralTwoBlockColumn rows cols L U V u i := by
  let row := fun j => (rows j).val
  let J₀ := BeforeCut row L
  let J₁ := FromCut row L
  let e := cutFlagEquiv row L
  let A := (physicalRawMatrix (N + 1)).submatrix rows cols
  let P := -(A.toSquareBlockProp (fun j => row j < L))⁻¹
  let R := -(A.toSquareBlockProp (fun j => ¬row j < L))⁻¹
  let K := A.toBlock (fun j => ¬row j < L) (fun j => row j < L)
  let U₀ : Matrix (Fin (N + 1)) J₀ CohField := U.submatrix id (cols ∘ Subtype.val)
  let U₁ : Matrix (Fin (N + 1)) J₁ CohField := U.submatrix id (cols ∘ Subtype.val)
  let v₀ : J₀ → CohField := fun j => V (rows j.val) u
  let v₁ : J₁ → CohField := fun j => V (rows j.val) u
  let F := U.submatrix id (cols ∘ e)
  let v : J₀ ⊕ J₁ → CohField := Sum.elim v₀ v₁
  have hcol : (V.submatrix (rows ∘ e) id) *ᵥ Pi.single u 1 = v := by
    rw [Matrix.mulVec_single_one]
    funext j
    cases j <;> rfl
  have hinv : (-A⁻¹).submatrix e e = Matrix.fromBlocks P 0 (R * K * P) R :=
    central_two_block_negative_inverse rows cols L hcut hA
  have hmat :
      (U.submatrix id cols) * (-A⁻¹) * V.submatrix rows id =
        F * Matrix.fromBlocks P 0 (R * K * P) R * V.submatrix (rows ∘ e) id := by
    rw [← hinv]
    change (U.submatrix id cols) * (-A⁻¹) * V.submatrix rows id =
      ((U.submatrix id cols).submatrix (Equiv.refl _) e) *
        ((-A⁻¹).submatrix e e) * (V.submatrix rows id).submatrix e (Equiv.refl _)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  unfold centralTwoBlockColumn
  change (U * embeddedNegativeInverse rows cols A⁻¹ * V) i u = _
  rw [slice_gauge_multiply, hmat]
  have hout : ((F * Matrix.fromBlocks P 0 (R * K * P) R * V.submatrix (rows ∘ e) id) i u) =
      (F *ᵥ (Matrix.fromBlocks P 0 (R * K * P) R *ᵥ v)) i := by
    rw [← hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [hout, Matrix.fromBlocks_mulVec]
  change (F *ᵥ Sum.elim (P *ᵥ v₀ + 0 *ᵥ v₁)
    ((R * K * P) *ᵥ v₀ + R *ᵥ v₁)) i = _
  simp only [Matrix.zero_mulVec, add_zero, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    F, Matrix.submatrix_apply, Function.comp_apply, id_eq, Sum.elim_inl, Sum.elim_inr]
  -- Reassociate the typed later-block contraction before splitting its two inputs.
  change (U₀ *ᵥ (P *ᵥ v₀)) i +
      (U₁ *ᵥ ((R * K * P) *ᵥ v₀ + R *ᵥ v₁)) i =
      (U₁ *ᵥ (R *ᵥ v₁)) i + ((U₀ + U₁ * R * K) *ᵥ (P *ᵥ v₀)) i
  rw [Matrix.mulVec_add, Matrix.add_mulVec]
  simp only [Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- The selected raw square is invertible at two actual matching flag cuts. -/
theorem central_band_raw_unit {N a d : ℕ} (h : a + d ≤ N)
    (rows cols : I ↪ Fin N)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d))
    (hwhole : IsUnit ((physicalRawMatrix N).submatrix rows cols)) :
    let legs := centralBandEmbeddings rows cols ha hb
    IsUnit ((physicalRawMatrix d).submatrix legs.1 legs.2) := by
  let r := fun j => (rows j).val
  let c := fun j => (cols j).val
  let E := bandFlagInclusion r a (a + d)
  let legs := centralBandEmbeddings rows cols ha hb
  let raw := letterOf physicalLetters
  have hraw : cutRawMatrix raw r c = (physicalRawMatrix N).submatrix rows cols := by
    apply Matrix.ext
    intro i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hsub : (cutRawMatrix raw r c).submatrix E E =
      (physicalRawMatrix d).submatrix legs.1 legs.2 := by
    apply Matrix.ext
    intro i j
    have hrow := congrArg Fin.val (band_embedding_place rows E h
      (fun k => Nat.le_of_not_gt k.val.property) (fun k => k.property) i)
    have hcol := congrArg Fin.val (band_embedding_place cols E h
      (fun k => (row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt k.val.property))
      (fun k => (hb _).mp k.property) j)
    change a + (legs.1 i).val = (rows (E i)).val at hrow
    change a + (legs.2 j).val = (cols (E j)).val at hcol
    change raw ((r (E i) : ℤ) - c (E j)) = physicalRawMatrix d (legs.1 i) (legs.2 j)
    rw [physical_raw_matrix_apply]
    change raw (((rows (E i)).val : ℤ) - (cols (E j)).val) = _
    rw [← hrow, ← hcol]
    congr 1
    push_cast
    omega
  have hu := central_flag_band_unit raw (fun _ hs => letterOf_of_neg _ hs)
    r c a (a + d) ha hb (hraw.symm ▸ hwhole)
  change IsUnit ((cutRawMatrix raw r c).submatrix E E) at hu
  rw [hsub] at hu
  exact hu

/-- Identification of the whole `Q` entry with its genuine adjacent-block
column. The three actual square cuts are the two exterior boundaries and
the boundary between the full child and its next central block. No equality
for a selected inverse, or for any auxiliary chart, is a hypothesis. -/
theorem central_actual_consecutive_column {N a d L : ℕ} (h : a + (d + 1) ≤ N + 1)
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (d + 1)))
    (hm : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + L))
    (G : (Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)ˣ)
    (hG : (G : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular)
    (u i : Fin (d + 1)) :
    let legs := centralBandEmbeddings rows cols ha hb
    let G' := regularWindowGauge h G hG
    normalizedInverse G (embeddedNegativeInverse rows cols B) (strideWindow h i)
        (strideWindow h u) =
      centralTwoBlockColumn legs.1 legs.2 L
        (↑G'⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField) ↑G' u i := by
  let legs := centralBandEmbeddings rows cols ha hb
  let G' := regularWindowGauge h G hG
  have houter := central_normalized_band_of_cuts h rows cols B hAB hBA ha hb G hG
  have hwhole : IsUnit ((physicalRawMatrix (N + 1)).submatrix rows cols) :=
    ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have hu := central_band_raw_unit h rows cols ha hb hwhole
  have hmid := central_inside_band_cut h rows cols ha hb hm
  have hinner := central_two_block_selected_column legs.1 legs.2 L hmid hu
    (↑G'⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField) ↑G' u i
  exact (congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField => M i u) houter).trans
    hinner


/-- Forward substitution on the actual flag band. The incoming column is the
original corner column plus the raw crossing against every actual earlier
creation coefficient. Inputs beyond the right square cut vanish only in this
raw equation, not in the physical derivative. -/
theorem central_actual_flag_band_solve {K : Type*} [Field K]
    (raw : ℤ → K) (hneg : ∀ k < 0, raw k = 0) (row col : I → ℕ) (a b : ℕ)
    (ha : HasSquareCutBefore row col a) (hb : HasSquareCutBefore row col b)
    (hA : IsUnit (cutRawMatrix raw row col))
    (x f : I → K) (hsolve : cutRawMatrix raw row col *ᵥ x = -f) :
    let J := CentralBandFlags row a b
    let E : J → I := fun i => i.val.val
    let A := (cutRawMatrix raw row col).submatrix E E
    let v : J → K := fun i => f (E i) +
      ∑ j : BeforeCut row a, raw ((row (E i) : ℤ) - col j.val) * x j.val
    x ∘ E = -(A⁻¹ *ᵥ v) := by
  let J := CentralBandFlags row a b
  let E : J → I := fun i => i.val.val
  let A := (cutRawMatrix raw row col).submatrix E E
  let v : J → K := fun i => f (E i) +
    ∑ j : BeforeCut row a, raw ((row (E i) : ℤ) - col j.val) * x j.val
  have hU : IsUnit A := central_flag_band_unit raw hneg row col a b ha hb hA
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hv : A *ᵥ (x ∘ E) = -v := by
    funext i
    let m (j : I) := raw ((row (E i) : ℤ) - col j) * x j
    have hsum : (∑ j : I, m j) = (∑ j : BeforeCut row a, m j.val) + ∑ j : J, m (E j) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : I => row j < a) m]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : FromCut row a => row j.val < b)
        (fun j : FromCut row a => m j.val)]
      have hz : (∑ j : {j : FromCut row a // ¬row j.val < b}, m j.val.val) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hrow : row (E i) < b := i.property
        have hcol : b ≤ col j.val.val :=
          (row_col_from_cut_iff hb j.val.val).mp (Nat.le_of_not_gt j.property)
        dsimp only [m]
        rw [hneg _ (by omega), zero_mul]
      rw [hz, add_zero]
    have he := congrFun hsolve (E i)
    change (∑ j, m j) = -f (E i) at he
    rw [hsum] at he
    change (∑ j : J, m (E j)) =
      -(f (E i) + ∑ j : BeforeCut row a, m j.val)
    calc
      _ = (∑ j : BeforeCut row a, m j.val) + (∑ j : J, m (E j)) -
          (∑ j : BeforeCut row a, m j.val) := by abel
      _ = _ := by rw [he]; abel
  have hs := congrArg (fun z => A⁻¹ *ᵥ z) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hs
  exact hs

/-- The exact solve for the actual whole coframe's first later band. `b`
is `2*p` at a free grid, and `2*p+w+1` when the band is a full high child
starting at `p`. In the latter case the terminal row is part of the solve. -/
theorem central_physical_band_creation {N a b : ℕ}
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hnz : ∀ i, cols i ≠ 0)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) b) :
    let row := fun i => (rows i).val
    let J := CentralBandFlags row a b
    let E : J → I := fun i => i.val.val
    let H := physicalRawMatrix (N + 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    let A := H.submatrix (rows ∘ E) (cols ∘ E)
    let v : J → CohField := fun i => H (rows (E i)) 0 +
      ∑ j : BeforeCut row a, H (rows (E i)) (cols j.val) * g (cols j.val)
    (g ∘ cols ∘ E) = -(A⁻¹ *ᵥ v) := by
  let H := physicalRawMatrix (N + 1)
  let P := embeddedNegativeInverse rows cols B
  let z : Fin (N + 1) → CohField := Pi.single 0 1
  let g := creationColumn P H z
  let f : I → CohField := fun i => H (rows i) 0
  let x : I → CohField := g ∘ cols
  let Inc := (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).submatrix id cols
  have hv : H.submatrix rows id *ᵥ z = f := by
    change H.submatrix rows id *ᵥ Pi.single 0 1 = f
    rw [Matrix.mulVec_single_one]
    rfl
  have hp : P * H = Inc * (-B) * H.submatrix rows id := by
    simpa only [Matrix.one_mul, Inc, P] using slice_gauge_multiply rows cols B 1 H
  have hinc (v : I → CohField) (i : I) : (Inc *ᵥ v) (cols i) = v i := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · change (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField) (cols i) (cols i) * v i = v i
      rw [Matrix.one_apply_eq, one_mul]
    · intro j _ hj
      have hn : cols i ≠ cols j := fun e => hj (cols.injective e.symm)
      change (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField) (cols i) (cols j) * v j = 0
      rw [Matrix.one_apply_ne hn, zero_mul]
    · simp
  have hX : x = (-B) *ᵥ f := by
    funext i
    change z (cols i) + (P *ᵥ (H *ᵥ z)) (cols i) = _
    rw [Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hinc]
    simp only [z, Pi.single_eq_of_ne (hnz i), zero_add]
  let r := fun i => (rows i).val
  let c := fun i => (cols i).val
  let raw := letterOf physicalLetters
  have hM : cutRawMatrix raw r c = H.submatrix rows cols := by
    apply Matrix.ext
    intro i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hu : IsUnit (cutRawMatrix raw r c) := by
    rw [hM]
    exact ⟨⟨H.submatrix rows cols, B, hAB, hBA⟩, rfl⟩
  have hsolve : cutRawMatrix raw r c *ᵥ x = -f := by
    rw [hM, hX, Matrix.mulVec_mulVec, Matrix.mul_neg, hAB, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hread := central_actual_flag_band_solve raw (fun _ hs => letterOf_of_neg _ hs)
    r c a b ha hb hu x f hsolve
  dsimp only at hread ⊢
  rw [hM] at hread
  simp only [physical_raw_matrix_apply]
  exact hread

omit [DecidableEq I] in
private theorem creation_at_unselected {N : ℕ}
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField) (i : Fin (N + 1))
    (hi : i ∉ Set.range cols) :
    creationColumn (embeddedNegativeInverse rows cols B) (physicalRawMatrix (N + 1))
      (Pi.single 0 1) i = (Pi.single 0 (1 : CohField) : Fin (N + 1) → CohField) i := by
  change (Pi.single 0 1 : Fin (N + 1) → CohField) i + _ = _
  rw [Matrix.mulVec, dotProduct]
  have hs :
      (∑ j : Fin (N + 1), embeddedNegativeInverse rows cols B i j *
        (physicalRawMatrix (N + 1) *ᵥ Pi.single 0 1) j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [embedded_entry_zero rows cols B i j (Or.inl hi), zero_mul]
  rw [hs, add_zero]

omit [DecidableEq I] in
/-- The right-hand side of the actual high-cell or vacant-band creation solve
is exactly the convolution with the initial cap. Vacant coordinates are zero,
while the unit at the exterior column is included once. -/
theorem central_physical_band_incoming {N p : ℕ}
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField) (r : Fin (N + 1))
    (hp : 0 < p) (hr : p ≤ r.val) (hzero : ∀ j, cols j ≠ 0)
    (hcut : HasSquareCutBefore (fun j => (rows j).val) (fun j => (cols j).val) p) :
    let H := physicalRawMatrix (N + 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    H r 0 + (∑ j : BeforeCut (fun j => (rows j).val) p,
      H r (cols j.val) * g (cols j.val)) =
      ∑ k ∈ Finset.range p, columnCoefficients g k * physicalLetters (r.val - k) := by
  classical
  let H := physicalRawMatrix (N + 1)
  let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
  let J := BeforeCut (fun j => (rows j).val) p
  let e : J ↪ Fin p := ⟨fun j => ⟨(cols j.val).val, (hcut j.val).mp j.property⟩, by
    intro i j hij
    apply Subtype.ext
    apply cols.injective
    exact Fin.ext (congrArg (fun k : Fin p => k.val) hij)⟩
  let z : Fin p := ⟨0, hp⟩
  let atFin (k : Fin p) : Fin (N + 1) := ⟨k.val, (k.isLt.trans_le hr).trans r.isLt⟩
  let f (k : Fin p) : CohField := g (atFin k) * physicalLetters (r.val - k.val)
  have hz : z ∉ (Finset.univ : Finset J).map e := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    have hv := congrArg Fin.val hj
    change (cols j.val).val = 0 at hv
    exact hzero j.val (Fin.ext hv)
  have hsum : (∑ k : Fin p, f k) = f z + ∑ j : J, f (e j) := by
    have hs : (∑ k : Fin p, f k) =
        ∑ k ∈ insert z ((Finset.univ : Finset J).map e), f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hn
      have hkz : k ≠ z := fun eq => hn (Finset.mem_insert.mpr (Or.inl eq))
      have hnc : atFin k ∉ Set.range cols := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        change (cols j).val = k.val at hv
        have hsmall : (cols j).val < p := by rw [hv]; exact k.isLt
        let i : J := ⟨j, (hcut j).mpr hsmall⟩
        exact hn (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Fin.ext hv⟩)))
      have hk0 : atFin k ≠ 0 := fun eq =>
        hkz (Fin.ext (congrArg (fun j : Fin (N + 1) => j.val) eq))
      change g (atFin k) * physicalLetters (r.val - k.val) = 0
      rw [show g (atFin k) = _ from creation_at_unselected rows cols B _ hnc]
      simp only [Pi.single_eq_of_ne hk0, zero_mul]
    rw [hs, Finset.sum_insert hz, Finset.sum_map]
  have hg0 : g 0 = 1 := by
    have hn : (0 : Fin (N + 1)) ∉ Set.range cols := fun ⟨j, hj⟩ => hzero j hj
    exact (creation_at_unselected rows cols B 0 hn).trans (Pi.single_eq_same _ _)
  have hf0 : f z = H r 0 := by
    have he : atFin z = 0 := Fin.ext rfl
    change g (atFin z) * physicalLetters r.val = physicalRawMatrix (N + 1) r 0
    rw [he, hg0, one_mul, physicalRawMatrix, Shields.toeplitzLower_apply]
    simp
  have hfe (j : J) : f (e j) = H r (cols j.val) * g (cols j.val) := by
    have he : atFin (e j) = cols j.val := Fin.ext rfl
    have hj : (cols j.val).val ≤ r.val := ((hcut j.val).mp j.property).le.trans hr
    change g (atFin (e j)) * physicalLetters (r.val - (cols j.val).val) =
      physicalRawMatrix (N + 1) r (cols j.val) * g (cols j.val)
    rw [he, physicalRawMatrix, Shields.toeplitzLower_apply, ite_eq_left hj, mul_comm]
  change H r 0 + (∑ j : J, H r (cols j.val) * g (cols j.val)) =
    ∑ k ∈ Finset.range p, columnCoefficients g k * physicalLetters (r.val - k)
  rw [Finset.sum_range]
  change _ = ∑ k : Fin p, columnCoefficients g k.val * physicalLetters (r.val - k.val)
  have hmain : (∑ k : Fin p, f k) =
      ∑ k : Fin p, columnCoefficients g k.val * physicalLetters (r.val - k.val) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < N + 1 := (atFin k).isLt
    have hc : columnCoefficients g k.val = g (atFin k) := dite_eq_left hk
    exact congrArg (fun y => y * physicalLetters (r.val - k.val)) hc.symm
  rw [← hmain, hsum, hf0]
  simp only [hfe]

end FlagBands

section OriginalWhole

open SkewGluing (Diagram cellProfile)

variable {N : ℕ}
local notation "Top" => ((N + 1 : ℕ) : ℤ)
local notation "Mat" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

private theorem whole_aligned_cut {D : Diagram} (h : (cellProfile D).2.xi 0 = Top)
    (a : ℕ) (ha : HasPhysicalSquareCutBefore D a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 h i).val)
      (fun i => (wholeProperCols (cellProfile D).2 h i).val) a := by
  intro i
  change (wholeProperRows (cellProfile D).2 h i).val < a ↔
    (wholeProperCols (cellProfile D).2 h i).val < a
  rw [grid_row_coordinates, grid_col_coordinates]
  exact ha i

private theorem original_gauge_is_lower (C : PhysicalCoframeCap N) :
    (C.gauge : Mat).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower C.coefficients (N + 1) i j = 0
  have hin : i.val < j.val := hij
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt hin)]

/-- At the two exterior cuts and the internal square cut, the actual original
whole column is the selected two-block expression. The left inverse and right
gauge come from the same original directed read. -/
theorem whole_central_consecutive_column {D : Diagram} {a d L : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (h : a + (d + 1) ≤ N + 1)
    (ha : HasPhysicalSquareCutBefore D a)
    (hb : HasPhysicalSquareCutBefore D (a + (d + 1))) (hm : HasPhysicalSquareCutBefore D (a + L))
    (u i : Fin (d + 1)) :
    let P := (cellProfile D).2
    let C := wholePhysicalCoframeCap P hTop
    let G' := regularWindowGauge h C.gauge (original_gauge_is_lower C)
    let legs := centralBandEmbeddings (wholeProperRows P hTop) (wholeProperCols P hTop)
      (whole_aligned_cut hTop a ha) (whole_aligned_cut hTop (a + (d + 1)) hb)
    C.normalized (strideWindow h i) (strideWindow h u) =
      centralTwoBlockColumn legs.1 legs.2 L
        (↑G'⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField) ↑G' u i := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  have hG := original_gauge_is_lower C
  change normalizedInverse C.gauge C.negativeInverse (strideWindow h i) (strideWindow h u) = _
  rw [grid_whole_inverse_eq]
  exact central_actual_consecutive_column h (wholeProperRows P hTop) (wholeProperCols P hTop)
    (wholeProperInverse P) (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2
    (whole_aligned_cut hTop _ ha) (whole_aligned_cut hTop _ hb) (whole_aligned_cut hTop _ hm)
    C.gauge hG u i

/-- The genuine first later band solves using the initial coframe prefix,
without imposing a new normalization at the band's left end. The actual
right cut can be `2p` or the end of the entire high child, as applicable. -/
theorem whole_central_first_band_equation {D : Diagram} {p b : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (hp : 0 < p)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D b) :
    let P := (cellProfile D).2
    let C := wholePhysicalCoframeCap P hTop
    let rows := wholeProperRows P hTop
    let cols := wholeProperCols P hTop
    let J := CentralBandFlags (fun i => (rows i).val) p b
    let E : J → Fin (cellProfile D).1 := fun i => i.val.val
    let A := (physicalRawMatrix (N + 1)).submatrix (rows ∘ E) (cols ∘ E)
    let v : J → CohField := fun i =>
      ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters ((rows (E i)).val - k)
    (fun i : J => C.coefficients (cols (E i)).val) = -(A⁻¹ *ᵥ v) := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let V := wholeProperInverse P
  let H := physicalRawMatrix (N + 1)
  let g := creationColumn (embeddedNegativeInverse rows cols V) H (Pi.single 0 1)
  let J := CentralBandFlags (fun i => (rows i).val) p b
  let E : J → Fin (cellProfile D).1 := fun i => i.val.val
  have hcol (k : ℕ) : C.coefficients k = columnCoefficients g k := by
    change columnCoefficients (creationColumn C.negativeInverse H (Pi.single 0 1)) k = _
    rw [grid_whole_inverse_eq]
  have hcuts := whole_aligned_cut hTop p ha
  have hsol := central_physical_band_creation rows cols V (whole_proper_cols_ne_zero P hTop)
    (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2
    hcuts (whole_aligned_cut hTop b hb)
  let v₀ : J → CohField := fun i => H (rows (E i)) 0 +
    ∑ j : BeforeCut (fun j => (rows j).val) p, H (rows (E i)) (cols j.val) * g (cols j.val)
  have hv : v₀ = fun i => ∑ k ∈ Finset.range p,
      C.coefficients k * physicalLetters ((rows (E i)).val - k) := by
    funext i
    have hr : p ≤ (rows (E i)).val := Nat.le_of_not_gt i.val.property
    simpa only [hcol] using central_physical_band_incoming rows cols V (rows (E i)) hp hr
      (whole_proper_cols_ne_zero P hTop) hcuts
  change _ = -(((physicalRawMatrix (N + 1)).submatrix (rows ∘ E) (cols ∘ E))⁻¹ *ᵥ _) at hsol
  dsimp only
  rw [← hv, ← hsol]
  funext i
  rw [hcol, columnCoefficients, dite_eq_left (cols (E i)).isLt]
  rfl

/-- A physical raw entry at a difference below the ceiling belongs to the low field. -/
theorem raw_short_mem {n p : ℕ} (i j : Fin n) (h : i.val - j.val < p) :
    physicalRawMatrix n i j ∈ letterField p := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  split_ifs
  · rw [physicalLetters]
    split_ifs
    · exact (letterField p).one_mem
    · exact cohLetters_mem_letterField h
  · exact (letterField p).zero_mem

/-- The nonsingular inverse of a raw matrix with entries in a subfield has entries there. -/
theorem subfield_inverse_entries {I : Type*} [Fintype I] [DecidableEq I]
    (L : Subfield CohField) (A : Matrix I I CohField) (hA : ∀ i j, A i j ∈ L) :
    ∀ i j, A⁻¹ i j ∈ L := by
  let A₀ : Matrix I I L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let e : L →+* CohField := L.subtype
  have he : e.mapMatrix A₀ = A := by
    apply Matrix.ext
    intro i j
    rfl
  intro i j
  rw [← he, Matrix.inv_def, Ring.inverse_eq_inv, ← RingHom.map_det, ← RingHom.map_adjugate]
  change (e A₀.det)⁻¹ * e (A₀.adjugate i j) ∈ L
  exact L.mul_mem (L.inv_mem A₀.det.property) (A₀.adjugate i j).property

/-- Everything below the first genuine cut is low in the original complete
coframe. This is a consequence of its actual initial flag square, not of
stationarity or an assumed low derivative. -/
theorem whole_central_initial_coefficients_low {D : Diagram} {p : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (hcut : HasPhysicalSquareCutBefore D p) :
    ∀ k < p, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k ∈ letterField p := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let V := wholeProperInverse P
  let H := physicalRawMatrix (N + 1)
  let g := creationColumn (embeddedNegativeInverse rows cols V) H (Pi.single 0 1)
  let J := CentralBandFlags (fun i => (rows i).val) 0 p
  let E : J → Fin (cellProfile D).1 := fun i => i.val.val
  let A := H.submatrix (rows ∘ E) (cols ∘ E)
  let v : J → CohField := fun i => H (rows (E i)) 0
  let F := letterField p
  have hz : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) 0 := by
    intro i
    simp
  have hb := whole_aligned_cut hTop p hcut
  have hG : C.coefficients = columnCoefficients g := by
    change columnCoefficients (creationColumn C.negativeInverse H (Pi.single 0 1)) = _
    rw [grid_whole_inverse_eq]
  have hs := central_physical_band_creation rows cols V (whole_proper_cols_ne_zero P hTop)
    (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2 hz hb
  have he : g ∘ cols ∘ E = -(A⁻¹ *ᵥ v) := by
    have hempty (i : J) :
        (∑ j : BeforeCut (fun i => (rows i).val) 0,
          H (rows (E i)) (cols j.val) * g (cols j.val)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => (Nat.not_lt_zero _ j.property).elim
    have hv : (fun i => H (rows (E i)) 0 +
        ∑ j : BeforeCut (fun i => (rows i).val) 0,
          H (rows (E i)) (cols j.val) * g (cols j.val)) = v := by
      funext i
      rw [hempty, add_zero]
    dsimp only at hs
    change g ∘ cols ∘ E = -(A⁻¹ *ᵥ _) at hs
    rwa [hv] at hs
  have hA (i j : J) : A i j ∈ F := by
    change physicalRawMatrix (N + 1) (rows (E i)) (cols (E j)) ∈ letterField p
    exact raw_short_mem _ _ ((Nat.sub_le _ _).trans_lt i.property)
  have hv (i : J) : v i ∈ F := by
    change physicalRawMatrix (N + 1) (rows (E i)) 0 ∈ letterField p
    exact raw_short_mem _ _ ((Nat.sub_le _ _).trans_lt i.property)
  have hlow (i : J) : g (cols (E i)) ∈ F := by
    have hh := congrFun he i
    change g (cols (E i)) = -(A⁻¹ *ᵥ v) i at hh
    rw [hh]
    refine F.neg_mem ?_
    rw [Matrix.mulVec, dotProduct]
    exact F.sum_mem fun j _ => F.mul_mem (subfield_inverse_entries F A hA i j) (hv j)
  intro k hk
  change C.coefficients k ∈ F
  rw [hG]
  by_cases ht : k < N + 1
  · let i : Fin (N + 1) := ⟨k, ht⟩
    rw [columnCoefficients, dite_eq_left ht]
    change g i ∈ F
    by_cases hpos : i ∈ Set.range cols
    · obtain ⟨j, hj⟩ := hpos
      have hc : (cols j).val < p := by rw [hj]; exact hk
      let b : J := ⟨⟨j, Nat.not_lt_zero _⟩, (hb j).mpr hc⟩
      rw [← hj]
      exact hlow b
    · rw [show g i = _ from creation_at_unselected rows cols V i hpos]
      by_cases hz : i = 0
      · rw [hz, Pi.single_eq_same]
        exact F.one_mem
      · rw [Pi.single_eq_of_ne hz]
        exact F.zero_mem
  · rw [columnCoefficients, dite_eq_right ht]
    exact F.zero_mem

/-- The exact affine form of the first later band in its physical Schur
coordinate, including the possible reciprocal remainder. -/
abbrev CentralFirstBandAffine (C : PhysicalCoframeCap N) (p S : ℕ) (χ : CohField) : Prop :=
  ∀ k, p ≤ k → k < 2 * p → ∃ a b e : CohField,
    a ∈ centralOtherRaws S ∧ b ∈ letterField p ∧ e ∈ centralOtherRaws S ∧
      C.coefficients k = a + χ * b + χ⁻¹ * e

/-- Once the actual high cell's full border is expressed in its original
flag window, the proper low rows of that border pay the affine first band.
The same theorem applies to a free square with zero pole matrix. -/
theorem whole_central_first_band_affine_of_border {D : Diagram} {p S b : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (hp : 0 < p) (hpS : p ≤ S) (hb' : 2 * p ≤ b)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D b)
    (χ γ : CohField) (hχ : χ = SkewCoframeRigidity.Coframe.cohLetters S + γ)
    (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0) :
    let P := (cellProfile D).2
    let rows := wholeProperRows P hTop
    let cols := wholeProperCols P hTop
    let J := CentralBandFlags (fun i => (rows i).val) p b
    let E : J → Fin (cellProfile D).1 := fun i => i.val.val
    let A := (physicalRawMatrix (N + 1)).submatrix (rows ∘ E) (cols ∘ E)
    ∀ P₀ G : Matrix J J CohField,
    -A⁻¹ = P₀ - χ⁻¹ • G →
    (∀ i j, (cols (E i)).val < 2 * p → P₀ i j ∈ letterField p) →
    (∀ i j, G i j ∈ centralOtherRaws S) →
    CentralFirstBandAffine (wholePhysicalCoframeCap P hTop) p S χ := by
  classical
  dsimp only
  intro P₀ G hborder hP hG
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let J := CentralBandFlags (fun i => (rows i).val) p b
  let E : J → Fin (cellProfile D).1 := fun i => i.val.val
  let H := physicalRawMatrix (N + 1)
  let g := creationColumn (embeddedNegativeInverse rows cols (wholeProperInverse P)) H
    (Pi.single 0 1)
  let A := H.submatrix (rows ∘ E) (cols ∘ E)
  let v : J → CohField := fun i =>
    ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters ((rows (E i)).val - k)
  have hco : C.coefficients = columnCoefficients g := by
    change columnCoefficients (creationColumn C.negativeInverse H (Pi.single 0 1)) = _
    rw [grid_whole_inverse_eq]
  have hf := whole_central_first_band_equation hTop hp ha hb
  change (fun i : J => C.coefficients (cols (E i)).val) = -(A⁻¹ *ᵥ v) at hf
  rw [← Matrix.neg_mulVec, hborder] at hf
  have hlo := whole_central_initial_coefficients_low hTop ha
  have hin (i : J) : ∃ x y : CohField, x ∈ centralOtherRaws S ∧ y ∈ letterField p ∧
      v i = x + χ * y := central_incoming_creation_affine p S (rows (E i)).val
    (hp.trans_le hpS) C.coefficients hlo hpS χ γ hχ hγ
  choose x y hx hy hxy using hin
  have hv : v = x + χ • y := by
    funext i
    exact hxy i
  intro k hk hk'
  change ∃ x y e : CohField, x ∈ centralOtherRaws S ∧ y ∈ letterField p ∧
    e ∈ centralOtherRaws S ∧ C.coefficients k = x + χ * y + χ⁻¹ * e
  have vacant (hv : C.coefficients k = 0) :
      ∃ x y e : CohField, x ∈ centralOtherRaws S ∧ y ∈ letterField p ∧
        e ∈ centralOtherRaws S ∧ C.coefficients k = x + χ * y + χ⁻¹ * e :=
    ⟨0, 0, 0, (centralOtherRaws S).zero_mem, (letterField p).zero_mem,
      (centralOtherRaws S).zero_mem, by simp [hv]⟩
  by_cases hwide : k < N + 1
  · let c : Fin (N + 1) := ⟨k, hwide⟩
    by_cases hseat : c ∈ Set.range cols
    · obtain ⟨j, hj⟩ := hseat
      have hval := congrArg Fin.val hj
      change (cols j).val = k at hval
      have hp' : p ≤ (cols j).val := by rwa [hval]
      have hb'' : (cols j).val < b := by rw [hval]; exact hk'.trans_le hb'
      let i : J := ⟨⟨j, not_lt.mpr ((row_col_from_cut_iff (whole_aligned_cut hTop p ha) j).mpr
        hp')⟩, (whole_aligned_cut hTop b hb j).mpr hb''⟩
      have hrow : (cols (E i)).val = k := hval
      have hkRow : (cols (E i)).val < 2 * p := by rw [hrow]; exact hk'
      have hi := central_creation_after_full_solve p S hpS χ hχ0 P₀ G v x y i hv hx hy
        (fun j => hP i j hkRow) (hG i)
      have hc := congrFun hf i
      change C.coefficients (cols (E i)).val = ((P₀ - χ⁻¹ • G) *ᵥ v) i at hc
      rw [hrow] at hc
      rw [hc]
      exact hi
    · apply vacant
      rw [hco, columnCoefficients, dite_eq_left hwide]
      change g c = 0
      have hc : c ≠ 0 := by
        intro he
        have hh := congrArg Fin.val he
        change k = 0 at hh
        omega
      rw [show g c = _ from creation_at_unselected rows cols (wholeProperInverse P) c hseat,
        Pi.single_eq_of_ne hc]
  · apply vacant
    rw [hco, columnCoefficients, dite_eq_right hwide]

/-- At a free first grid, the right cut is really at `2p`. The raw interval
has width `p`, so the proper low row gate uses no extra assumptions. -/
theorem whole_central_first_band_affine_free {D : Diagram} {p S : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (hp : 0 < p) (hpS : p ≤ S)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D (2 * p))
    (χ γ : CohField) (hχ : χ = SkewCoframeRigidity.Coframe.cohLetters S + γ)
    (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0) :
    CentralFirstBandAffine (wholePhysicalCoframeCap (cellProfile D).2 hTop) p S χ := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let J := CentralBandFlags (fun i => (rows i).val) p (2 * p)
  let E : J → Fin (cellProfile D).1 := fun i => i.val.val
  let A := (physicalRawMatrix (N + 1)).submatrix (rows ∘ E) (cols ∘ E)
  have hlow (i j : J) : A i j ∈ letterField p := by
    have hi : (rows (E i)).val < 2 * p := i.property
    have hj : p ≤ (cols (E j)).val := (row_col_from_cut_iff (whole_aligned_cut hTop p ha) _).mp
      (Nat.le_of_not_gt j.val.property)
    exact raw_short_mem (rows (E i)) (cols (E j)) (by omega)
  exact whole_central_first_band_affine_of_border hTop hp hpS le_rfl ha hb χ γ hχ hγ hχ0
    (-A⁻¹) 0 (by
      change -A⁻¹ = -A⁻¹ - χ⁻¹ • (0 : Matrix J J CohField)
      rw [smul_zero, sub_zero]) (fun i j _ =>
      (letterField p).neg_mem (subfield_inverse_entries (letterField p) A hlow i j))
    (fun _ _ => (centralOtherRaws S).zero_mem)

/-- Read the actual bordered cell in the first later band on its complete
selected flags. Its physical window identity, including the last input,
produces the needed border equation on the typed raw square. -/
theorem whole_central_first_band_affine_occupied {D : Diagram} {p S : ℕ}
    (hTop : (cellProfile D).2.xi 0 = Top) (hp : 0 < p) (hpS : p ≤ S)
    (h : p + (S + 1) ≤ N + 1)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D (p + (S + 1)))
    (χ γ : CohField) (hχ : χ = SkewCoframeRigidity.Coframe.cohLetters S + γ)
    (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0)
    (R L : PowerSeries CohField)
    (cell : CellBorderWindow (l := p) h
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).negativeInverse R L χ)
    (hproper : ∀ i j, i.val < p → cell.proper i j ∈ letterField p)
    (hnum : ∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S) :
    CentralFirstBandAffine (wholePhysicalCoframeCap (cellProfile D).2 hTop) p S χ := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let h₀ := whole_aligned_cut hTop p ha
  let h₁ := whole_aligned_cut hTop (p + (S + 1)) hb
  let r : Fin (cellProfile D).1 → ℕ := fun i => (rows i).val
  let J := CentralBandFlags r p (p + (S + 1))
  let E := bandFlagInclusion r p (p + (S + 1))
  let legs := centralBandEmbeddings rows cols h₀ h₁
  let A := (physicalRawMatrix (N + 1)).submatrix (rows ∘ E) (cols ∘ E)
  let B := (physicalRawMatrix (S + 1)).submatrix legs.1 legs.2
  let P₀ := cell.proper.submatrix legs.2 legs.1
  let G := (coframeTensor S R L).submatrix legs.2 legs.1
  have hu (i : J) : strideWindow h (legs.1 i) = rows (E i) :=
    band_embedding_place rows E h (fun j => Nat.le_of_not_gt j.val.property)
      (fun j => j.property) i
  have hv (i : J) : strideWindow h (legs.2 i) = cols (E i) :=
    band_embedding_place cols E h
      (fun j => (row_col_from_cut_iff h₀ _).mp (Nat.le_of_not_gt j.val.property))
      (fun j => (h₁ _).mp j.property) i
  have hA : A = B := by
    apply Matrix.ext
    intro i j
    have hrow := congrArg Fin.val (hu i)
    have hcol := congrArg Fin.val (hv j)
    change p + (legs.1 i).val = (rows (E i)).val at hrow
    change p + (legs.2 j).val = (cols (E j)).val at hcol
    change physicalRawMatrix (N + 1) (rows (E i)) (cols (E j)) =
      physicalRawMatrix (S + 1) (legs.1 i) (legs.2 j)
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply, ← hrow, ← hcol]
    congr 1
    push_cast
    omega
  have hFull : C.negativeInverse.submatrix (strideWindow h) (strideWindow h) =
      embeddedNegativeInverse legs.1 legs.2 B⁻¹ := by
    change (wholePhysicalCoframeCap P hTop).negativeInverse.submatrix _ _ = _
    rw [grid_whole_inverse_eq]
    exact central_band_embedded_inverse h rows cols (wholeProperInverse P)
      (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2 h₀ h₁
  have hBorder : -A⁻¹ = P₀ - χ⁻¹ • G := by
    rw [hA]
    apply Matrix.ext
    intro i j
    have hEntry := congrArg (fun M : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField =>
      M (legs.2 i) (legs.1 j)) (hFull.symm.trans cell.border)
    rw [embedded_entry_at_flags] at hEntry
    exact hEntry
  have hP (i j : J) (hi : (cols (E i)).val < 2 * p) : P₀ i j ∈ letterField p := by
    have hcol := congrArg Fin.val (hv i)
    change p + (legs.2 i).val = (cols (E i)).val at hcol
    exact hproper _ _ (by omega)
  exact whole_central_first_band_affine_of_border hTop hp hpS (by omega) ha hb χ γ hχ hγ hχ0
    P₀ G hBorder hP (fun i j => hnum (legs.2 i) (legs.1 j))

end OriginalWhole

end

end SkewRestorationBash
