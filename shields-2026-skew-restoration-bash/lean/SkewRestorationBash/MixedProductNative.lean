/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductActualOrder

/-!
# Native directed coframes at every selected least column

The chronological retained solve and the physical pole bound use different indices for
one original component. This identifies their complete occurrence lists and evaluates
both exact birth and product order on the original complete coframe.
-/

open scoped BigOperators Matrix MonomialOrder

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe

attribute [local instance] Classical.propDecidable

private def birthNativeBeta {n : ℕ} (P : Profile n) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

private theorem birth_native_col_cast {n : ℕ} (P : Profile n) (i : Fin n) :
    (colPos (birthNativeBeta P) i : ℤ) = P.zeta i.castSucc := by
  rw [colPos_cast]
  change P.zeta i.castSucc - P.zeta (Fin.last n) = P.zeta i.castSucc
  rw [P.zeta_last, sub_zero]

variable {D : Diagram} {hD : IsConnectedSkew D}

private noncomputable def nativeSelectedStart {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hD) P)) : ℤ :=
  P.zeta (interiorBlockLast P (originalSelectedEnumeration (hD := hD) P i.rev).val.val).castSucc

private theorem native_selected_start_pos {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hD) P)) : 0 < nativeSelectedStart (hD := hD) P i := by
  unfold nativeSelectedStart
  rw [← P.zeta_last]
  exact P.zeta_strictAnti (Fin.castSucc_lt_last _)

private theorem birth_native_last_label {n : ℕ} (P : Profile n) (i : Fin n) :
    interiorBlock P (interiorBlockLast P i) = interiorBlock P i :=
  (mem_interiorBlockFiber P i _).mp (interiorBlockLast_mem P i)

private theorem native_selected_start_strictMono {n : ℕ} (P : Profile n) :
    StrictMono (nativeSelectedStart (hD := hD) P) := by
  intro i j hij
  have hji : j.rev < i.rev := by
    change j.rev.val < i.rev.val
    have hi := Fin.lt_def.mp hij
    simp only [Fin.val_rev]
    omega
  let a := (originalSelectedEnumeration (hD := hD) P j.rev).val.val
  let b := (originalSelectedEnumeration (hD := hD) P i.rev).val.val
  have hl : interiorBlock P a < interiorBlock P b :=
    originalSelectedEnumeration_label_strictMono P hji
  have hlast : interiorBlockLast P a < interiorBlockLast P b := by
    by_contra! hh
    have hle := interiorBlock_mono P hh
    rw [birth_native_last_label, birth_native_last_label] at hle
    exact (not_le_of_gt hl) hle
  exact P.zeta_strictAnti (show (interiorBlockLast P a).castSucc <
    (interiorBlockLast P b).castSucc from hlast)

private theorem native_birth_label_det_selected {n : ℕ} (P : Profile n) (i : Fin n)
    (a : OriginalBlocks P) (ha : interiorBlock P a.val = interiorBlock P i) :
    selectedBirthBlock (hD := hD) P ((actualBirthPlacement P).block i) ↔
      originalBlockSelected (hD := hD) P a := by
  unfold selectedBirthBlock originalBlockSelected
  rw [actual_birth_block_det, ha]

/-- The complete placed positive-prime inventory in increasing physical start order. -/
noncomputable def selectedNativeBirthStarts {n : ℕ} (P : Profile n) : List ℤ :=
  List.ofFn (nativeSelectedStart (hD := hD) P)

@[simp] theorem selected_native_birth_starts_length {n : ℕ} (P : Profile n) :
    (selectedNativeBirthStarts (hD := hD) P).length = originalSelectedCount (hD := hD) P := by
  simp [selectedNativeBirthStarts]

private theorem native_birth_start_at {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hD) P)) :
    mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (i.val + 1) =
      nativeSelectedStart (hD := hD) P i := by
  change (List.ofFn (nativeSelectedStart (hD := hD) P)).getD i.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp

/-- The true constant precedes every placed birth, including a first component
that starts immediately after the actual creation column. -/
theorem selected_native_birth_starts_strict {n : ℕ} (P : Profile n) :
    MixedBirthStartsStrict (selectedNativeBirthStarts (hD := hD) P) := by
  intro i j hij hj
  rw [selected_native_birth_starts_length] at hj
  cases j with
  | zero => omega
  | succ j =>
    let v : Fin (originalSelectedCount (hD := hD) P) := ⟨j, by omega⟩
    change mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) i <
      mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (v.val + 1)
    rw [native_birth_start_at]
    cases i with
    | zero => exact native_selected_start_pos P v
    | succ i =>
      let u : Fin (originalSelectedCount (hD := hD) P) := ⟨i, by omega⟩
      change mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (u.val + 1) < _
      rw [native_birth_start_at]
      apply native_selected_start_strictMono P
      change i < j
      omega

private theorem native_start_of_original_block {n : ℕ} (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hD) P)) :
    nativeSelectedStart (hD := hD) P i =
      ((actualBirthPlacement P).start ((actualBirthPlacement P).block
        (originalSelectedEnumeration (hD := hD) P i.rev).val.val) : ℤ) := by
  unfold nativeSelectedStart
  let b := (originalSelectedEnumeration (hD := hD) P i.rev).val.val
  change P.zeta (interiorBlockLast P b).castSucc = (colPos (birthNativeBeta P)
    (interiorBlockLast P b).rev.rev : ℤ)
  rw [Fin.rev_rev, birth_native_col_cast]

/-- The chronological native inventory is the original determinant-selected start set.
The two labels have identical complete local blocks, including regular empty fibers. -/
theorem selected_native_birth_starts_eq_sort {n : ℕ} (P : Profile n) :
    selectedNativeBirthStarts (hD := hD) P =
      (coframeBirthStartSet (actualBirthPlacement P) (selectedBirthBlock (hD := hD) P)).sort := by
  classical
  have hs : (selectedNativeBirthStarts (hD := hD) P).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [selectedNativeBirthStarts, List.pairwise_ofFn]
    exact fun _ _ h => native_selected_start_strictMono P h
  apply hs.eq_of_mem_iff (Finset.sortedLT_sort _)
  intro v
  rw [Finset.mem_sort]
  change v ∈ List.ofFn (nativeSelectedStart (hD := hD) P) ↔
    v ∈ (Finset.univ.filter (selectedBirthBlock (hD := hD) P)).image
      (fun b => ((actualBirthPlacement P).start b : ℤ))
  rw [List.mem_ofFn, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    let a := originalSelectedEnumeration (hD := hD) P i.rev
    exact ⟨(actualBirthPlacement P).block a.val.val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (native_birth_label_det_selected P a.val.val a.val rfl).mpr a.property⟩,
      (native_start_of_original_block P i).symm⟩
  · rintro ⟨b, hb, rfl⟩
    have hsel := (Finset.mem_filter.mp hb).2
    have hex : ∃ i : Fin n, (actualBirthPlacement P).block i = b := by
      by_contra! h
      let : IsEmpty {i : Fin n // (actualBirthPlacement P).block i = b} :=
        ⟨fun i => h i.val i.property⟩
      unfold selectedBirthBlock at hsel
      rw [Matrix.det_isEmpty] at hsel
      exact (irreducible_cellSchur hD).not_dvd_one hsel
    obtain ⟨i, rfl⟩ := hex
    let a : OriginalBlocks P := ⟨interiorBlockFirst P i, interiorBlockFirst_idem P i⟩
    have ha : interiorBlock P a.val = interiorBlock P i :=
      (mem_interiorBlockFiber P i _).mp (interiorBlockFirst_mem P i)
    let d : OriginalSelectedBlocks (hD := hD) P := ⟨a,
      (native_birth_label_det_selected P i a ha).mp hsel⟩
    let j := ((originalSelectedEnumeration (hD := hD) P).symm d).rev
    refine ⟨j, ?_⟩
    rw [native_start_of_original_block]
    have henum : originalSelectedEnumeration (hD := hD) P j.rev = d := by
      simp [j]
    rw [henum]
    have hd : interiorBlockLast P a.val = interiorBlockLast P i := by
      apply le_antisymm
      · apply (interiorBlock_label_le_iff_le_last P i (interiorBlockLast P a.val)).mp
        rw [birth_native_last_label, ha]
      · apply (interiorBlock_label_le_iff_le_last P a.val (interiorBlockLast P i)).mp
        rw [birth_native_last_label, ha]
    change (colPos (birthNativeBeta P) (interiorBlockLast P a.val).rev.rev : ℤ) =
      (colPos (birthNativeBeta P) (interiorBlockLast P i).rev.rev : ℤ)
    rw [Fin.rev_rev, Fin.rev_rev, hd]

/-- Complete original creation vector on the full Jacobi--Trudi columns.
The actual column zero has coefficient one. -/
noncomputable def selectedNativeCreation {n : ℕ} (P : Profile n) : Fin (n + 1) → actualField :=
  Fin.snoc (coframeVecOf physicalCoframeLetters (birthNativeBeta P)) 1

private theorem selected_native_creation_solve {n : ℕ} (P : Profile n) (i : Fin n) :
    (((jtMatrix P.xi P.zeta).map originalMap) *ᵥ selectedNativeCreation P) i.succ = 0 := by
  let F := birthNativeBeta P
  have hM : properMatrixOf physicalCoframeLetters F =
      (jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).map originalMap := by
    ext j k
    exact letterOf_physical (P.xi j.succ - P.zeta k.castSucc)
  have hdet : (properMatrixOf physicalCoframeLetters F).det ≠ 0 := by
    rw [hM]
    change (originalMap.mapMatrix (jtMatrix _ _)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  have hsolve := congrFun (properMatrix_mulVec_coframeVecOf physicalCoframeLetters F hdet) i
  have htop : topVecOf physicalCoframeLetters F i = originalMap (hh (P.xi i.succ)) := by
    change letterOf physicalCoframeLetters (P.xi i.succ - P.zeta (Fin.last n)) = _
    rw [P.zeta_last, sub_zero]
    exact letterOf_physical _
  rw [hM, Pi.neg_apply, htop, Matrix.mulVec, dotProduct] at hsolve
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [selectedNativeCreation, Fin.snoc_castSucc, Fin.snoc_last, Matrix.map_apply,
    jtMatrix, Matrix.of_apply, P.zeta_last, sub_zero, mul_one]
  change (∑ j, ((jtMatrix (fun u : Fin n => P.xi u.succ)
    (fun u => P.zeta u.castSucc)).map originalMap) i j * coframeVecOf physicalCoframeLetters F j) +
      originalMap (hh (P.xi i.succ)) = 0
  rw [hsolve, neg_add_cancel]

private theorem native_birth_outputs_at {n : ℕ} (P : Profile n) (g : Fin (n + 1) → actualField)
    {j : ℕ} (hj : j ≤ originalSelectedCount (hD := hD) P) :
    selectedBirthOutputs (hD := hD) P g j =
      g (originalColSplitEquiv (hD := hD) P (.inl (originalHessenbergCols (hD := hD) P
        (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (originalSelectedCount (hD := hD) P + 1)).rev))) := by
  let m := originalSelectedCount (hD := hD) P
  change g (originalColSplitEquiv (hD := hD) P (.inl (originalHessenbergCols (hD := hD) P
    (if h : j ≤ m then (⟨j, Nat.lt_succ_of_le h⟩ : Fin (m + 1)).rev else 0)))) = _
  rw [dite_eq_left hj]

private theorem selected_native_creation_zero {n : ℕ} (P : Profile n) :
    selectedBirthOutputs (hD := hD) P (selectedNativeCreation P) 0 = 1 := by
  rw [native_birth_outputs_at P _ (Nat.zero_le _)]
  rw [show (⟨0, _⟩ : Fin (originalSelectedCount (hD := hD) P + 1)).rev = Fin.last _ by
    apply Fin.ext; simp only [Fin.val_rev, Fin.val_last, Nat.add_sub_cancel]]
  rw [originalHessenbergCols_last, originalColSplitEquiv_corner, selectedNativeCreation,
    Fin.snoc_last]

private theorem selected_native_coeff_of_start {n : ℕ} (P : Profile n)
    (j : ℕ) (hj : j ≤ (selectedNativeBirthStarts (hD := hD) P).length) (d : ℕ)
    (hd : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) j = (d : ℤ)) :
    (physicalCoframe (birthNativeBeta P)).coeff d =
      selectedBirthOutputs (hD := hD) P (selectedNativeCreation P) j := by
  cases j with
  | zero =>
    have he : d = 0 := by
      change (0 : ℤ) = (d : ℤ) at hd
      omega
    rw [he, selected_native_creation_zero]
    change (coframeOf physicalCoframeLetters (birthNativeBeta P)).coeff 0 = 1
    rw [coframeOf_eq_uniPoly]
    exact uniPoly_coeff_zero_of_pos _ _ (colPos_pos _)
  | succ j =>
    let m := originalSelectedCount (hD := hD) P
    have hjm : j + 1 ≤ m := by
      simpa only [selected_native_birth_starts_length] using hj
    let i : Fin m := ⟨j, by omega⟩
    let a := originalSelectedEnumeration (hD := hD) P i.rev
    let b := interiorBlockLast P a.val.val
    change mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (i.val + 1) = _ at hd
    rw [native_birth_start_at P i] at hd
    change P.zeta b.castSucc = _ at hd
    have hdeg : colPos (birthNativeBeta P) b = d := by
      have he := birth_native_col_cast P b
      rw [hd] at he
      exact_mod_cast he
    have hrev : (⟨j + 1, Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)).rev = i.rev.castSucc := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc]
      change m + 1 - (j + 1 + 1) = m - (j + 1)
      omega
    rw [native_birth_outputs_at P _ hjm, hrev, originalHessenbergCols_castSucc,
      originalColSplitEquiv_selected]
    change (coframeOf physicalCoframeLetters (birthNativeBeta P)).coeff d =
      selectedNativeCreation P b.castSucc
    rw [← hdeg, coframeOf_eq_uniPoly,
      uniPoly_coeff_apply _ _ (colPos_injective _) (colPos_pos _)]
    simp only [selectedNativeCreation, Fin.snoc_castSucc]

/-- The fully produced positive-prime receipt in one actual directed native profile.
No start, placement, independent gain, or pole threshold is an extra hypothesis. -/
noncomputable def selected_native_birth_receipt (c : SelectedCoordinate D hD) {n : ℕ}
    (P : Profile n) :
    MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
      MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (coframePoleOrder (selectedCoframeValuation c))
      (physicalCoframe (birthNativeBeta P)) (selectedNativeBirthStarts (hD := hD) P) := by
  apply selected_birth_coframe_receipt c P (selectedNativeCreation P)
    (selected_native_creation_solve P) (selected_native_creation_zero P)
  · exact selected_native_birth_starts_length P
  · exact selected_native_coeff_of_start P
  · rw [selected_native_birth_starts_eq_sort]
    exact selected_physical_coframe_occurrence_cut c P

/-- The exact first positive-prime order of the intact product of two actual
directed coframes. For opposite profiles of one parent this is its original
intrinsic product, with all repeated labels tied in a single field. -/
theorem selected_native_first_product_order (c : SelectedCoordinate D hD) {n m : ℕ}
    (P : Profile n) (Q : Profile m) {k T : ℕ}
    (hT : MixedBirthMinimum (selectedNativeBirthStarts (hD := hD) P)
      (selectedNativeBirthStarts (hD := hD) Q) k T) :
    let C := physicalCoframe (birthNativeBeta P) * physicalCoframe (birthNativeBeta Q)
    (∀ d < T, coframePoleOrder (selectedCoframeValuation c) (C.coeff d) ≤ k - 1) ∧
      coframePoleOrder (selectedCoframeValuation c) (C.coeff T) = k :=
  selected_first_intrinsic_product_order c _ _ (selected_native_birth_starts_strict P)
    (selected_native_birth_starts_strict Q) (selected_native_birth_receipt c P)
    (selected_native_birth_receipt c Q) hT

end SkewRestorationBash
