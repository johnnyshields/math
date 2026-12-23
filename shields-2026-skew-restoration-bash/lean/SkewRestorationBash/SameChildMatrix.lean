/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCornerDescent.Matrix.OriginalComponentSelection
import SkewCornerDescent.Matrix.OriginalWindowBlockMatrices
import SkewCornerDescent.Matrix.SelectedCoreLiteralTransport
import SkewRestorationBash.LivePoleInventory
import SkewRestorationBash.ResidueCoarsePivots
import SkewRestorationBash.SameChildOriginalProfile

/-!
# The same full original matrix in the auxiliary

The literal translation of the child produces a common normalized profile
and an equivalence of its complete original matrix labels. The selected
residue therefore sees the actual same block, including its two ends. True
square cuts give the corresponding ambient zeros in that residue.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix

/-- The literal child in the actual and auxiliary profiles has the same
complete normalized profile and therefore the same two extreme flags. -/
theorem auxiliary_reuses_entire_original_child_profile {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : Fin n) (hb : P.zeta b.castSucc < P.xi b.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P b) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells) :
    ∃ (d : Fin m) (hd : Q.zeta d.castSucc < Q.xi d.succ),
      CornerGluing.translate (v - u) (interiorBlockCells P b) = interiorBlockCells Q d ∧
      (⟨interiorBlockLength P b, interiorBlockProfile P b hb⟩ : Σ k, CornerGluing.Profile k) =
        ⟨interiorBlockLength Q d, interiorBlockProfile Q d hd⟩ ∧
      Q.zeta (interiorBlockLast Q d).castSucc = ω.period ∧
      Q.xi (interiorBlockFirst Q d).succ = ω.period + (span (ω.compose D) : ℤ) := by
  obtain ⟨d, hd, he, hl, hr⟩ := native_auxiliary_original_child_block hω ha hp hD Q u hQ
  have hTrans : CornerGluing.translate (v - u) (interiorBlockCells P b) =
      interiorBlockCells Q d := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u) = v by abel, hP, he]
  have hh := interiorBlockProfile_sigma_of_translate P Q b d hb hd (v - u) hTrans
  exact ⟨d, hd, hTrans, hh, hl, hr⟩

/-- The full original Jacobi--Trudi block assembled from all rows in the
literal component interval. The greatest row and least column are included. -/
noncomputable def originalWholeChildMatrix {n : ℕ} (P : CornerGluing.Profile n)
    (b : OriginalBlocks P) : Matrix (Fin (interiorBlockLength P b.val + 1))
      (Fin (interiorBlockLength P b.val + 1)) CornerGluing.Lambda :=
  CornerGluing.jtMatrix (fun j => P.xi (originalBlockIndex P ⟨b, j⟩).succ)
    (fun j => P.zeta (originalBlockIndex P ⟨b, j⟩).castSucc)

/-- The actual auxiliary's full raw block is exactly the original full child
block under the literal occurrence map, after any evaluation and in
particular in the selected residue. -/
theorem auxiliary_reuses_entire_original_child_matrix {K : Type*} [CommRing K]
    (φ : CornerGluing.Lambda →+* K) {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : OriginalBlocks P) (hb : P.zeta b.val.castSucc < P.xi b.val.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P b.val) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells) :
    ∃ d : OriginalBlocks Q,
      CornerGluing.translate u (interiorBlockCells Q d.val) = ω.compose D ∧
      ∃ e : Fin (interiorBlockLength P b.val + 1) ≃ Fin (interiorBlockLength Q d.val + 1),
        ((originalWholeChildMatrix Q d).submatrix e e).map φ =
          (originalWholeChildMatrix P b).map φ := by
  obtain ⟨i, hi, hiY, _, _⟩ := native_auxiliary_original_child_block hω ha hp hD Q u hQ
  let d : OriginalBlocks Q := ⟨interiorBlockFirst Q i, interiorBlockFirst_idem Q i⟩
  have hLabel : interiorBlock Q d.val = interiorBlock Q i :=
    (mem_interiorBlockFiber Q i _).mp (interiorBlockFirst_mem Q i)
  have hd : Q.zeta d.val.castSucc < Q.xi d.val.succ := interior_block_row_nonempty Q hi hLabel
  have hCells : interiorBlockCells Q d.val = interiorBlockCells Q i :=
    interiorBlockCells_eq_of_label_eq Q hLabel
  have hY : CornerGluing.translate u (interiorBlockCells Q d.val) = ω.compose D :=
    (congrArg (CornerGluing.translate u) hCells).trans hiY
  have hTrans : CornerGluing.translate (v - u) (interiorBlockCells P b.val) =
      interiorBlockCells Q d.val := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u) = v by abel, hP, hY]
  let e := originalTranslatedBlockIndexEquiv P Q b d hb hd (v - u) hTrans
  have hM : (originalWholeChildMatrix Q d).submatrix e e = originalWholeChildMatrix P b :=
    originalTranslatedBlock_matrix P Q b d hb hd (v - u) hTrans
  exact ⟨d, hY, e, congrArg (fun A => A.map φ) hM⟩

private theorem ambient_embedded_entry_zero {K I J : Type*} [CommRing K]
    [Fintype I] [Fintype J] {N : ℕ} (r : I ↪ Fin N) (s : J ↪ Fin N) (B : Matrix J I K)
    (i j : Fin N) (h : i ∉ Set.range s ∨ j ∉ Set.range r) :
    embeddedNegativeInverse r s B i j = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N => exact embedded_entry_zero r s B i j h

private theorem ambient_embedded_entry_at_flags {K I J : Type*} [Field K]
    [Fintype I] [Fintype J] {N : ℕ} (r : I ↪ Fin N) (s : J ↪ Fin N) (B : Matrix J I K)
    (i : J) (j : I) :
    embeddedNegativeInverse r s B (s i) (r j) = -B i j := by
  cases N with
  | zero => exact Fin.elim0 (s i)
  | succ N => exact embedded_entry_at_flags r s B i j

/-- At a genuine square flag cut, the complete actual residue inverse has
zero output from later input columns. The opposite crossing is preserved. -/
theorem residue_embedded_inverse_has_cut
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (r s : I ↪ Fin N)
    (B : Matrix I I (OtherField c.top)) (L : ℕ)
    (hcut : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) L)
    (hAB : (residuePhysicalRawMatrix c N).submatrix r s * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix r s = 1) :
    HasPhysicalInverseCut (embeddedNegativeInverse r s B) L := by
  let raw (z : ℤ) := c.residueMap (CornerGluing.hh z)
  let A := cutRawMatrix raw (fun i => (r i).val) (fun i => (s i).val)
  have hA : A = (residuePhysicalRawMatrix c N).submatrix r s := by
    apply Matrix.ext
    intro i j
    exact (residuePhysicalRawMatrix_apply c (r i) (s j)).symm
  have hn (z : ℤ) (hz : z < 0) : raw z = 0 := by
    dsimp only [raw]
    rw [CornerGluing.hh_of_neg hz, map_zero]
  have hu : IsUnit A := by
    rw [hA]
    exact ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have hB : A⁻¹ = B := by rw [hA]; exact Matrix.inv_eq_right_inv hAB
  have he := full_inverse_reindexed_at_cut raw hn
    (fun i => (r i).val) (fun i => (s i).val) L hcut hu
  have hz (i j : I) (hi : (s i).val < L) (hj : L ≤ (r j).val) : B i j = 0 := by
    let x : BeforeCut (fun i => (r i).val) L := ⟨i, (hcut i).mpr hi⟩
    let y : FromCut (fun i => (r i).val) L := ⟨j, not_lt.mpr hj⟩
    have hh := congrArg (fun M => M (Sum.inl x) (Sum.inr y)) he
    change A⁻¹ i j = 0 at hh
    rwa [hB] at hh
  intro i j hi hj
  by_cases hi' : i ∈ Set.range s
  · by_cases hj' : j ∈ Set.range r
    · obtain ⟨i', rfl⟩ := hi'
      obtain ⟨j', rfl⟩ := hj'
      rw [ambient_embedded_entry_at_flags, hz i' j' hi hj, neg_zero]
    · exact ambient_embedded_entry_zero r s B i j (Or.inr hj')
  · exact ambient_embedded_entry_zero r s B i j (Or.inl hi')

private theorem square_mul_on_covered_summands {K I J : Type*} [CommRing K]
    [Fintype I] [Fintype J] (e : J ↪ I) (A B : Matrix I I K)
    (hz : ∀ i j : J, ∀ k ∉ Set.range e, A (e i) k * B k (e j) = 0) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  classical
  apply Matrix.ext
  intro i j
  change (∑ k : I, A (e i) k * B k (e j)) = ∑ k : J, A (e i) (e k) * B (e k) (e j)
  symm
  calc
    _ = ∑ k ∈ (Finset.univ : Finset J).image e, A (e i) k * B k (e j) :=
      (Finset.sum_image e.injective.injOn).symm
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      apply hz i j k
      rintro ⟨l, rfl⟩
      exact hk (Finset.mem_image_of_mem e (Finset.mem_univ _))

/-- On a genuinely doubly cut residue window the embedded submatrix is the
inverse of the entire actual embedded child block. Its inverse is obtained
by restriction of the complete ambient inverse, retaining both extreme
child flags and every entry inside the window. -/
theorem residue_actual_full_child_inverse_window
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N a d : ℕ} (hw : a + d ≤ N)
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (r s : I ↪ Fin N) (r' s' : J ↪ Fin d) (e : J ↪ I)
    (B : Matrix I I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix r s * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix r s = 1)
    (hLeft : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) a)
    (hRight : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) (a + d))
    (hwindow : ∀ i, (a ≤ (r i).val ∧ (r i).val < a + d) ↔ i ∈ Set.range e)
    (hr : ∀ j, strideWindow hw (r' j) = r (e j))
    (hs : ∀ j, strideWindow hw (s' j) = s (e j)) :
    let Achild := (residuePhysicalRawMatrix c d).submatrix r' s'
    let Bchild := B.submatrix e e
    Achild * Bchild = 1 ∧ Bchild * Achild = 1 ∧
      (embeddedNegativeInverse r s B).submatrix (strideWindow hw) (strideWindow hw) =
        embeddedNegativeInverse r' s' Bchild := by
  let A := (residuePhysicalRawMatrix c N).submatrix r s
  let Achild := (residuePhysicalRawMatrix c d).submatrix r' s'
  let Bchild := B.submatrix e e
  let P := embeddedNegativeInverse r s B
  let w := strideWindow hw
  have hA : A.submatrix e e = Achild := by
    apply Matrix.ext
    intro i j
    change residuePhysicalRawMatrix c N (r (e i)) (s (e j)) =
      residuePhysicalRawMatrix c d (r' i) (s' j)
    rw [← hr, ← hs, residuePhysicalRawMatrix_apply, residuePhysicalRawMatrix_apply]
    congr 2
    change ((a + (r' i).val : ℕ) : ℤ) - (a + (s' j).val : ℕ) =
      ((r' i).val : ℤ) - (s' j).val
    push_cast
    ring
  have hBcut (L : ℕ)
      (hcut : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) L)
      (i j : I) (hi : (s i).val < L) (hj : L ≤ (r j).val) : B i j = 0 := by
    have h := residue_embedded_inverse_has_cut c r s B L hcut hAB hBA (s i) (r j) hi hj
    rw [ambient_embedded_entry_at_flags] at h
    exact neg_eq_zero.mp h
  have hAcut (i j : I) (h : (r i).val < (s j).val) : A i j = 0 := by
    change Shields.toeplitzLower (residuePhysicalLetters c) N (r i) (s j) = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr h)]
  have hins (i : J) : a ≤ (r (e i)).val ∧ (r (e i)).val < a + d :=
    (hwindow _).mpr ⟨i, rfl⟩
  have hcins (i : J) : a ≤ (s (e i)).val ∧ (s (e i)).val < a + d :=
    ⟨(row_col_from_cut_iff hLeft _).mp (hins i).1, (hRight _).mp (hins i).2⟩
  have hout (k : I) (hk : k ∉ Set.range e) : (r k).val < a ∨ a + d ≤ (r k).val := by
    by_cases h : (r k).val < a
    · exact Or.inl h
    · refine Or.inr (le_of_not_gt ?_)
      intro hh
      exact hk ((hwindow k).mp ⟨le_of_not_gt h, hh⟩)
  have hAB' : Achild * Bchild = 1 := by
    rw [← hA]
    change A.submatrix e e * B.submatrix e e = _
    rw [← square_mul_on_covered_summands e A B]
    · rw [hAB]
      exact Matrix.submatrix_one e e.injective
    · intro i j k hk
      rcases hout k hk with h | h
      · rw [hBcut a hLeft k (e j) ((hLeft k).mp h) (hins j).1, mul_zero]
      · have hcol : a + d ≤ (s k).val := (row_col_from_cut_iff hRight k).mp h
        rw [hAcut (e i) k ((hins i).2.trans_le hcol), zero_mul]
  have hBA' : Bchild * Achild = 1 := by
    rw [← hA]
    change B.submatrix e e * A.submatrix e e = _
    rw [← square_mul_on_covered_summands e B A]
    · rw [hBA]
      exact Matrix.submatrix_one e e.injective
    · intro i j k hk
      rcases hout k hk with h | h
      · rw [hAcut k (e j) (h.trans_le (hcins j).1), mul_zero]
      · rw [hBcut (a + d) hRight (e i) k (hcins i).2 h, zero_mul]
  refine ⟨hAB', hBA', ?_⟩
  have hwBounds (i : Fin d) : a ≤ (w i).val ∧ (w i).val < a + d := by
    have hi := i.isLt
    change a ≤ a + i.val ∧ a + i.val < a + d
    omega
  have hwInj : Function.Injective w := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change a + i.val = a + j.val at he
    omega
  have hR (i : Fin d) : w i ∈ Set.range r ↔ i ∈ Set.range r' := by
    constructor
    · rintro ⟨k, hk⟩
      have h := hwBounds i
      rw [← hk] at h
      obtain ⟨j, rfl⟩ := (hwindow k).mp h
      exact ⟨j, hwInj ((hr j).trans hk)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (hr j).symm⟩
  have hS (i : Fin d) : w i ∈ Set.range s ↔ i ∈ Set.range s' := by
    constructor
    · rintro ⟨k, hk⟩
      have h := hwBounds i
      rw [← hk] at h
      have h' : a ≤ (r k).val ∧ (r k).val < a + d :=
        ⟨(row_col_from_cut_iff hLeft k).mpr h.1, (hRight k).mpr h.2⟩
      obtain ⟨j, rfl⟩ := (hwindow k).mp h'
      exact ⟨j, hwInj ((hs j).trans hk)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (hs j).symm⟩
  apply Matrix.ext
  intro i j
  change P (w i) (w j) = embeddedNegativeInverse r' s' Bchild i j
  by_cases hi : i ∈ Set.range s'
  · by_cases hj : j ∈ Set.range r'
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨l, rfl⟩ := hj
      change embeddedNegativeInverse r s B (strideWindow hw (s' k)) (strideWindow hw (r' l)) =
        embeddedNegativeInverse r' s' Bchild (s' k) (r' l)
      rw [hs, hr, ambient_embedded_entry_at_flags, ambient_embedded_entry_at_flags]
      rfl
    · exact (ambient_embedded_entry_zero r s B _ _ (Or.inr (fun h => hj ((hR j).mp h)))).trans
        (ambient_embedded_entry_zero r' s' Bchild i j (Or.inr hj)).symm
  · exact (ambient_embedded_entry_zero r s B _ _ (Or.inl (fun h => hi ((hS i).mp h)))).trans
      (ambient_embedded_entry_zero r' s' Bchild i j (Or.inl hi)).symm

end SkewRestorationBash
