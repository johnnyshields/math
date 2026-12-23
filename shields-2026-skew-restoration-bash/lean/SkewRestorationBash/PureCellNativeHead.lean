/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellTerminalHeads
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Complete native head flags and contact tensors

Local coordinate zero is a possible genuine flag of a free head. Its weak
board therefore uses its complete flag sets, not the exterior-cap convention
that excludes zero. Terminal and initial contact corrections stay distinct.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
open SkewGluing (Diagram cellProfile)

noncomputable section

private def nativeHeadFlagEquiv {I : Type*} [Fintype I] {w : ℕ} (e : I ↪ Fin (w + 1)) :
    I ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩)

private theorem native_head_equiv_symm_value {I : Type*} [Fintype I] {w : ℕ}
    (e : I ↪ Fin (w + 1)) (j : ↥(Finset.univ.map e)) :
    e ((nativeHeadFlagEquiv e).symm j) = j.val :=
  congrArg Subtype.val ((nativeHeadFlagEquiv e).apply_symm_apply j)

/-- Reindex the original head's actual two flag embeddings as one complete
weak board. No coordinate is forbidden; in particular zero can be a unit. -/
theorem weak_head_board_of_embeddings {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field K] {w : ℕ}
    (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (rows : I ↪ Fin (w + 1)) (cols : J ↪ Fin (w + 1)) (B : Matrix J I K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1) :
    ∃ D : OrdinaryGapBoard H, D.rows = Finset.univ.map rows ∧ D.cols = Finset.univ.map cols ∧
      D.physicalInverse = embeddedNegativeInverse rows cols B := by
  let R := Finset.univ.map rows
  let C := Finset.univ.map cols
  let r : I ≃ ↥R := nativeHeadFlagEquiv rows
  let c : J ≃ ↥C := nativeHeadFlagEquiv cols
  let A := H.submatrix rows cols
  have hA : H.submatrix (Subtype.val : ↥R → Fin (w + 1))
      (Subtype.val : ↥C → Fin (w + 1)) = A.submatrix r.symm c.symm := by
    apply Matrix.ext
    intro i j
    change H i.val j.val = H (rows (r.symm i)) (cols (c.symm j))
    rw [native_head_equiv_symm_value rows i, native_head_equiv_symm_value cols j]
  let T := B.submatrix c.symm r.symm
  have hT₀ : H.submatrix (Subtype.val : ↥R → Fin (w + 1))
      (Subtype.val : ↥C → Fin (w + 1)) * T = 1 := by
    rw [show T = B.submatrix c.symm r.symm from rfl, hA,
      Matrix.submatrix_mul_equiv A B r.symm c.symm r.symm,
      show A * B = 1 from hAB, Matrix.submatrix_one_equiv]
  have hT₁ : T * H.submatrix (Subtype.val : ↥R → Fin (w + 1))
      (Subtype.val : ↥C → Fin (w + 1)) = 1 := by
    rw [show T = B.submatrix c.symm r.symm from rfl, hA,
      Matrix.submatrix_mul_equiv B A c.symm r.symm c.symm,
      show B * A = 1 from hBA, Matrix.submatrix_one_equiv]
  let D : OrdinaryGapBoard H := ⟨R, C, T, hT₀, hT₁⟩
  refine ⟨D, rfl, rfl, ?_⟩
  let er : ↥R ↪ Fin (w + 1) := Function.Embedding.subtype _
  let ec : ↥C ↪ Fin (w + 1) := Function.Embedding.subtype _
  have hr : Set.range er = Set.range rows := by
    ext j
    change (∃ i : ↥R, i.val = j) ↔ j ∈ Set.range rows
    have he : (∃ i : ↥R, i.val = j) ↔ j ∈ R := by
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
    rw [he]
    simp only [R, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  have hc : Set.range ec = Set.range cols := by
    ext j
    change (∃ i : ↥C, i.val = j) ↔ j ∈ Set.range cols
    have he : (∃ i : ↥C, i.val = j) ↔ j ∈ C := by
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
    rw [he]
    simp only [C, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  change embeddedNegativeInverse er ec T = embeddedNegativeInverse rows cols B
  exact embedded_inverse_eq_of_flag_ranges er ec rows cols H T B hT₁ hAB hr hc

private theorem native_head_coordinate_cut_units {I : Type*} [Fintype I] [DecidableEq I]
    {N : ℕ} (r c : I ↪ Fin N) (s : ℕ)
    (hcut : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) s)
    (hu : IsUnit ((physicalRawMatrix N).submatrix r c)) :
    let A := (physicalRawMatrix N).submatrix r c
    IsUnit (A.toSquareBlockProp fun i => (r i).val < s) ∧
      IsUnit (A.toSquareBlockProp fun i => ¬ (r i).val < s) := by
  let A := (physicalRawMatrix N).submatrix r c
  let p := fun i => (r i).val < s
  let e := cutFlagEquiv (fun i => (r i).val) s
  have ht : A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp p) 0 (A.toBlock (fun i => ¬p i) p)
        (A.toSquareBlockProp (fun i => ¬p i)) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · change physicalRawMatrix N (r i.val) (c j.val) = 0
      have hi : (r i.val).val < s := i.property
      have hc : ¬ (c j.val).val < s := fun h => j.property ((hcut j.val).mpr h)
      rw [physicalRawMatrix, Shields.toeplitzLower_apply, ite_eq_right (by omega)]
    · rfl
    · rfl
  have h := (Matrix.isUnit_submatrix_equiv e e).mpr hu
  rw [ht] at h
  exact Matrix.isUnit_fromBlocks_zero₁₂.mp h

private theorem native_head_band_raw_unit {I : Type*} [Fintype I] [DecidableEq I]
    {N q w : ℕ} (r c : I ↪ Fin N)
    (h₀ : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) q)
    (h₁ : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (q + (w + 1)))
    (hu : IsUnit ((physicalRawMatrix N).submatrix r c)) :
    let legs := centralBandEmbeddings r c h₀ h₁
    IsUnit ((physicalRawMatrix (w + 1)).submatrix legs.1 legs.2) := by
  let e : FromCut (fun i => (r i).val) q ↪ I := Function.Embedding.subtype _
  let R := e.trans r
  let C := e.trans c
  let J := CentralBandFlags (fun i => (r i).val) q (q + (w + 1))
  let legs := centralBandEmbeddings r c h₀ h₁
  have huv : IsUnit ((physicalRawMatrix N).submatrix R C) :=
    (native_head_coordinate_cut_units r c q h₀ hu).2
  have hcut : HasSquareCutBefore (fun i => (R i).val) (fun i => (C i).val) (q + (w + 1)) :=
    fun i => h₁ i.val
  have hloc := (native_head_coordinate_cut_units R C (q + (w + 1)) hcut huv).1
  change IsUnit (((physicalRawMatrix N).submatrix R C).toSquareBlockProp
    (fun i => (R i).val < q + (w + 1))) at hloc
  have hA : ((physicalRawMatrix N).submatrix R C).toSquareBlockProp
        (fun i => (R i).val < q + (w + 1)) =
      (physicalRawMatrix (w + 1)).submatrix legs.1 legs.2 := by
    apply Matrix.ext
    intro i j
    have hi : q ≤ (r i.val.val).val := Nat.le_of_not_gt i.val.property
    have hj : q ≤ (c j.val.val).val := by
      apply Nat.le_of_not_gt
      exact fun h => j.val.property ((h₀ j.val.val).mpr h)
    change physicalRawMatrix N (r i.val.val) (c j.val.val) =
      physicalRawMatrix (w + 1) (legs.1 i) (legs.2 j)
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    have hri : (legs.1 i).val = (r i.val.val).val - q := rfl
    have hcj : (legs.2 j).val = (c j.val.val).val - q := rfl
    rw [hri, hcj]
    congr 1
    push_cast
    omega
  change IsUnit ((physicalRawMatrix (w + 1)).submatrix legs.1 legs.2)
  exact hA ▸ hloc

/-- A genuine free original grid head, as a complete weak board in the
physical raw field and in the original parent gauge. Both finite sets are
exactly the translated flags at the two independently earned square cuts. -/
theorem original_free_head_weak_board {D : Diagram} {n a p S w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : a + p + (w + 1) ≤ n + 1)
    (hf : IsFreeGridHead D a p S) (h₁ : GridBoundaryReturn D a S p)
    (h₂ : GridBoundaryReturn D (a + p) S (w + 1)) :
    let P := (cellProfile D).2
    let C := wholePhysicalCoframeCap P hTop
    let r := wholeProperRows P hTop
    let c := wholeProperCols P hTop
    ∃ (ha : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (a + p))
      (hb : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (a + p + (w + 1)))
      (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
      (U : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ),
      let legs := centralBandEmbeddings r c ha hb
      W.rows = Finset.univ.map legs.1 ∧ W.cols = Finset.univ.map legs.2 ∧
      (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
        (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
          (strideWindow hw) (strideWindow hw) ∧
      C.normalized.submatrix (strideWindow hw) (strideWindow hw) =
        normalizedInverse U W.physicalInverse := by
  let P := (cellProfile D).2
  let r := wholeProperRows P hTop
  let c := wholeProperCols P hTop
  obtain ⟨ha, hb, hmat⟩ := actual_free_head_projection hTop hw hf h₁ h₂
  let legs := centralBandEmbeddings r c ha hb
  let A := (physicalRawMatrix (n + 1)).submatrix r c
  let B := (physicalRawMatrix (w + 1)).submatrix legs.1 legs.2
  have h := whole_proper_inverse_laws P hTop
  have hu : IsUnit A := ⟨⟨A, wholeProperInverse P, h.1, h.2⟩, rfl⟩
  have hB : IsUnit B := native_head_band_raw_unit r c ha hb hu
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hB
  obtain ⟨W, hr, hc, hW⟩ := weak_head_board_of_embeddings (physicalRawMatrix (w + 1))
    legs.1 legs.2 B⁻¹ (Matrix.mul_nonsing_inv _ hd) (Matrix.nonsing_inv_mul _ hd)
  change _ = normalizedInverse _ (embeddedNegativeInverse legs.1 legs.2 B⁻¹) at hmat
  rw [← hW] at hmat
  exact ⟨ha, hb, W, _, hr, hc, rfl, hmat⟩

section Contact

variable {w : ℕ} {K : Type*} [Field K]
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "Vec" => Seat → K
local notation "e₀" => (Pi.single (0 : Seat) (1 : K) : Vec)
local notation "e𝑤" => (Pi.single (Fin.last w) (1 : K) : Vec)

/-- A native head, compared to its true initial proper board, has a difference
in the first output row in the actual initial gauge. The contact gate uses
all physical flags rather than a common row count. -/
theorem initial_native_head_row_zero {H : Mat} (I N : OrdinaryGapBoard H)
    (g : (PowerSeries K)ˣ)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn I.physicalInverse H e₀)
    (hzero : 0 ∉ I.cols) (hr : I.rows ⊆ N.rows) (hc : N.cols ⊆ insert 0 I.cols) :
    ∃ r : Vec, normalizedInverse (capSeriesGauge w g) N.physicalInverse =
      normalizedInverse (capSeriesGauge w g) I.physicalInverse + Matrix.vecMulVec e₀ r := by
  obtain ⟨r, h⟩ := ordinary_normalized_gap_first_row I N I g hg hzero hr
    (fun _ hk => hk) hc (fun _ hk => Finset.mem_insert_of_mem hk)
  have he := sub_eq_iff_eq_add.mp h
  exact ⟨r, he.trans (add_comm _ _)⟩

/-- Reflection carries the *complete* terminal residual into the actual
initial creation column. The equality checks the terminal input as well. -/
theorem native_terminal_residual_of_reflection (H P : Mat) (hH : ordinaryCapTurn H = H) :
    terminalResidual H P (Fin.last w) =
      (creationColumn (ordinaryCapTurn P) H e₀) ∘ Fin.rev := by
  funext j
  have hδ : (1 : Mat) (Fin.last w) j = e₀ j.rev := by
    by_cases hj : j = Fin.last w
    · subst j
      rw [Matrix.one_apply_eq, Fin.rev_last, Pi.single_eq_same]
    · have hne : j.rev ≠ 0 := fun hz => hj (Fin.rev_injective (hz.trans (Fin.rev_last _).symm))
      rw [Matrix.one_apply_ne (Ne.symm hj), Pi.single_eq_of_ne hne]
  have hr (k : Seat) : H k 0 = H (Fin.last w) k.rev := by
    have h := congrArg (fun T : Mat => T k 0) hH
    change H (0 : Seat).rev k.rev = H k 0 at h
    rw [Fin.rev_zero] at h
    exact h.symm
  change (1 : Mat) (Fin.last w) j + (H * P) (Fin.last w) j =
    e₀ j.rev + ((ordinaryCapTurn P) *ᵥ (H *ᵥ e₀)) j.rev
  rw [hδ, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm Seat) _ _ fun k => ?_
  simp only [ordinaryCapTurn, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply,
    Fin.rev_rev, Matrix.col_apply]
  change H (Fin.last w) k * P k j = P k j * H k.rev 0
  rw [hr, Fin.rev_rev, mul_comm]

/-- Contact transfer on the terminal head in its own moving gauge. Unlike
an initial correction the terminal tensor is free to have every output row. -/
theorem ending_native_head_rank_one {H : Mat} (T N : OrdinaryGapBoard H) (G : Matˣ)
    (hG : (G : Mat) *ᵥ e𝑤 = e𝑤)
    (hr : N.rows ⊆ insert (Fin.last w) T.rows) (hc : T.cols ⊆ N.cols) :
    normalizedInverse G N.physicalInverse = normalizedInverse G T.physicalInverse +
      Matrix.vecMulVec ((normalizedInverse G N.physicalInverse).col (Fin.last w))
        (terminalResidual H T.physicalInverse (Fin.last w) ᵥ* (G : Mat)) := by
  have h := terminal_native_rank_one_of_flag_edit H T.inverse N.inverse (Fin.last w) hr hc
    T.raw_mul_inverse N.inverse_mul_raw
  have he : N.physicalInverse = T.physicalInverse + Matrix.vecMulVec
      (N.physicalInverse.col (Fin.last w)) (terminalResidual H T.physicalInverse (Fin.last w)) := h
  have hcol : (↑G⁻¹ : Mat) *ᵥ N.physicalInverse.col (Fin.last w) =
      (normalizedInverse G N.physicalInverse).col (Fin.last w) := by
    have hh : ∀ A : Mat, A *ᵥ e𝑤 = A.col (Fin.last w) := fun A => Matrix.mulVec_single_one A _
    rw [← hh, ← hh, normalizedInverse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG]
  have hnorm := congrArg (normalizedInverse G) he
  simp only [normalizedInverse, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul] at hnorm
  change normalizedInverse G N.physicalInverse = normalizedInverse G T.physicalInverse +
    Matrix.vecMulVec ((↑G⁻¹ : Mat) *ᵥ N.physicalInverse.col (Fin.last w))
      (terminalResidual H T.physicalInverse (Fin.last w) ᵥ* (G : Mat)) at hnorm
  rw [hcol] at hnorm
  exact hnorm

end Contact

end

end SkewRestorationBash
