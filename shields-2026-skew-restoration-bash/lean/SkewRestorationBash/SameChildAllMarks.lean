/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildAllCases
import SkewRestorationBash.SameChildMatrix
import SkewRestorationBash.SameChildWindowReceipt
import SkewRestorationBash.SameChildAlignedAuxiliary

/-!
# The auxiliary in its original matrix coordinates, at every legal mark

The literal child, translated by `childShift ω`, occurs in the auxiliary on the full original block
whose least column is `p` and greatest row is `p + V`, and the full original block is the same matrix
as in the actual reading.  The native word receipt of the auxiliary is taken at the phases of the
mark, not at the two narrow conventions.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix MvPolynomial

theorem content_childShift (ω : MarkedInner) : content (childShift ω) = 0 := by
  unfold childShift
  cases ω.case <;> simp [content, eCell]

/-- **Native word receipt of every literal profile of the auxiliary, at every legal mark.** -/
theorem native_auxiliary_original_receipt_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D X : Diagram} (hD : IsConnectedSkew D)
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    ∃ s t : ℤ, ω.HasPhases s t ∧
      NativeForwardWordReceipt ω P.cells (span (thickenedCoarse D)) s t ∧
      c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  let A := thickenedCoarse D
  let F := ω.compose A
  have hA := thickened_coarse_isConnectedSkew hD
  have hF : CornerGluing.IsConnectedSkew F := hω.isConnectedSkew_compose hA
  have hP' : F = SkewGluing.translate u P.cells := hP
  have hchart : ∃ v, P.cells = SkewGluing.translate v (ω.compose A) := by
    refine ⟨-u, ?_⟩
    change P.cells = SkewGluing.translate (-u) F
    rw [hP', SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have hwords := native_forward_words_of_chart hω hp hph hA hchart
  have hSchur : CornerGluing.cellSchur F hF.1 = P.schur :=
    CornerGluing.cellSchur_eq_profile hF P u hP
  have htop : (P.topVar : ℕ) = CornerGluing.span F := by
    calc
      _ = CornerGluing.span P.cells := P.span_cells_eq_topVar.symm
      _ = CornerGluing.span (CornerGluing.translate u P.cells) :=
        (CornerGluing.span_translate u).symm
      _ = _ := (congrArg CornerGluing.span hP).symm
  refine ⟨s, t, hph, hwords, ?_⟩
  rw [← hSchur, CornerGluing.pderiv_cellSchur_corner hF P.topVar htop,
    map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (native_auxiliary_cofactor_regular hω hD c hhigh hchild)

private theorem allmarks_block_greatest_content {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ) :
    CornerGluing.maxContent (interiorBlockCells P i) =
      P.xi (interiorBlockFirst P i).succ - 1 := by
  let f := interiorBlockFirst P i
  have hf : interiorBlock P f = interiorBlock P i :=
    (mem_interiorBlockFiber P i _).mp (interiorBlockFirst_mem P i)
  have hfpos : P.zeta f.castSucc < P.xi f.succ := interior_block_row_nonempty P hi hf
  apply CornerGluing.maxContent_eq_of
  · have hcell : ((f : ℤ), P.xi f.succ + (f : ℤ) - 1) ∈ interiorBlockCells P i :=
      (mem_interiorBlockCells P i _ _).mpr ⟨f, hf, rfl, by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨_, hcell, by simp only [CornerGluing.content]; ring⟩
  · intro k hk
    obtain ⟨⟨r, s⟩, hx, he⟩ := Finset.mem_image.mp hk
    obtain ⟨j, hj, hr, _, hhi⟩ := (mem_interiorBlockCells P i r s).mp hx
    have hfj : f ≤ j :=
      ((mem_interiorBlockFiber_iff P i j).mp ((mem_interiorBlockFiber P i j).mpr hj)).1
    have hle : f.succ ≤ j.succ := by
      change f.val + 1 ≤ j.val + 1
      exact Nat.succ_le_succ hfj
    have hξ := P.xi_strictAnti.antitone hle
    change s - r = k at he
    change k ≤ P.xi f.succ - 1
    omega

/-- **The literal child component of the actual auxiliary occurs on the full original block whose
least column is exactly `p` and greatest row is exactly `p + V`, at every attachment type**; the block
is the child translated by `childShift ω`. -/
theorem native_auxiliary_original_child_block_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    ∃ i : Fin n, P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) =
        CornerGluing.translate (childShift ω) (ω.compose D) ∧
      P.zeta (interiorBlockLast P i).castSucc = ω.period ∧
      P.xi (interiorBlockFirst P i).succ = ω.period + (span (ω.compose D) : ℤ) := by
  let Y0 := ω.compose D
  let Y := CornerGluing.translate (childShift ω) Y0
  let F := ω.compose (thickenedCoarse D)
  have hC : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F) :=
    native_child_is_auxiliary_component_all hω hD
  have hP' : F = CornerGluing.translate u P.cells := hP
  rw [hP', CornerGluing.interior_translate, CornerGluing.edgeComponents_translate] at hC
  obtain ⟨Z, hZ, hZY⟩ := Finset.mem_image.mp hC
  obtain ⟨i, hi, hZi⟩ := (interior_components_eq_blocks P Z).mp hZ
  have hLit : CornerGluing.translate u (interiorBlockCells P i) = Y := by rwa [hZi] at hZY
  let B := interiorBlockCells P i
  have hB : CornerGluing.IsConnectedSkew B := interiorBlockCells_connected P i hi
  have hminF : CornerGluing.minContent F = CornerGluing.content u := by
    rw [hP', CornerGluing.minContent_translate P.isConnectedSkew_cells.2.1, P.minContent_cells,
      zero_add]
  have hY0 : IsConnectedSkew Y0 := hω.isConnectedSkew_compose hD
  have hminY : CornerGluing.minContent Y = CornerGluing.minContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.minContent hLit).symm.trans
      (CornerGluing.minContent_translate hB.2.1 u)
  have hmaxY : CornerGluing.maxContent Y = CornerGluing.maxContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.maxContent hLit).symm.trans
      (CornerGluing.maxContent_translate hB.2.1 u)
  have hc0 : CornerGluing.content (childShift ω) = 0 := content_childShift ω
  have hminY' : CornerGluing.minContent Y = CornerGluing.minContent Y0 := by
    change CornerGluing.minContent (CornerGluing.translate (childShift ω) Y0) = _
    rw [CornerGluing.minContent_translate hY0.2.1, hc0, add_zero]
  have hmaxY' : CornerGluing.maxContent Y = CornerGluing.maxContent Y0 := by
    change CornerGluing.maxContent (CornerGluing.translate (childShift ω) Y0) = _
    rw [CornerGluing.maxContent_translate hY0.2.1, hc0, add_zero]
  have hs := (native_auxiliary_child_window_all hω hp hD).1
  change CornerGluing.minContent Y0 = CornerGluing.minContent F + ω.period at hs
  have hspan := CornerGluing.span_eq_of_isConnectedSkew hY0
  change (span Y0 : ℤ) = CornerGluing.maxContent Y0 - CornerGluing.minContent Y0 + 1 at hspan
  have hcol : CornerGluing.minContent B = P.zeta (interiorBlockLast P i).castSucc :=
    interiorBlockCells_minContent P i hi
  have hrow : CornerGluing.maxContent B = P.xi (interiorBlockFirst P i).succ - 1 :=
    allmarks_block_greatest_content P i hi
  have hl : CornerGluing.minContent B = ω.period := by
    linarith only [hminY, hminY', hminF, hs]
  have hr : CornerGluing.maxContent B + 1 = ω.period + (span Y0 : ℤ) := by
    linarith only [hmaxY, hmaxY', hminY, hminY', hspan, hl]
  refine ⟨i, hi, hLit, hcol.symm.trans hl, ?_⟩
  change P.xi (interiorBlockFirst P i).succ = ω.period + (span Y0 : ℤ)
  linarith only [hrow, hr]

/-- **The literal child has the same complete normalized profile in the actual and the auxiliary
profiles, at every attachment type**, up to the translation `childShift ω`. -/
theorem auxiliary_reuses_entire_original_child_profile_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : Fin n) (hb : P.zeta b.castSucc < P.xi b.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P b) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells) :
    ∃ (d : Fin m) (hd : Q.zeta d.castSucc < Q.xi d.succ),
      CornerGluing.translate (v - u + childShift ω) (interiorBlockCells P b) =
        interiorBlockCells Q d ∧
      (⟨interiorBlockLength P b, interiorBlockProfile P b hb⟩ : Σ k, CornerGluing.Profile k) =
        ⟨interiorBlockLength Q d, interiorBlockProfile Q d hd⟩ ∧
      Q.zeta (interiorBlockLast Q d).castSucc = ω.period ∧
      Q.xi (interiorBlockFirst Q d).succ = ω.period + (span (ω.compose D) : ℤ) := by
  obtain ⟨d, hd, he, hl, hr⟩ := native_auxiliary_original_child_block_all hω hp hD Q u hQ
  have hTrans : CornerGluing.translate (v - u + childShift ω) (interiorBlockCells P b) =
      interiorBlockCells Q d := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u + childShift ω) = childShift ω + v by abel,
      ← CornerGluing.translate_translate, hP, he]
  have hh := interiorBlockProfile_sigma_of_translate P Q b d hb hd (v - u + childShift ω) hTrans
  exact ⟨d, hd, hTrans, hh, hl, hr⟩

/-- **The auxiliary's full raw block is exactly the original full child block, at every attachment
type**, under the literal occurrence map, after any evaluation and in particular in the selected
residue. -/
theorem auxiliary_reuses_entire_original_child_matrix_all {K : Type*} [CommRing K]
    (φ : CornerGluing.Lambda →+* K) {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : OriginalBlocks P) (hb : P.zeta b.val.castSucc < P.xi b.val.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P b.val) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells) :
    ∃ d : OriginalBlocks Q,
      CornerGluing.translate u (interiorBlockCells Q d.val) =
        CornerGluing.translate (childShift ω) (ω.compose D) ∧
      ∃ e : Fin (interiorBlockLength P b.val + 1) ≃ Fin (interiorBlockLength Q d.val + 1),
        ((originalWholeChildMatrix Q d).submatrix e e).map φ =
          (originalWholeChildMatrix P b).map φ := by
  obtain ⟨i, hi, hiY, _, _⟩ := native_auxiliary_original_child_block_all hω hp hD Q u hQ
  let d : OriginalBlocks Q := ⟨interiorBlockFirst Q i, interiorBlockFirst_idem Q i⟩
  have hLabel : interiorBlock Q d.val = interiorBlock Q i :=
    (mem_interiorBlockFiber Q i _).mp (interiorBlockFirst_mem Q i)
  have hd : Q.zeta d.val.castSucc < Q.xi d.val.succ := interior_block_row_nonempty Q hi hLabel
  have hCells : interiorBlockCells Q d.val = interiorBlockCells Q i :=
    interiorBlockCells_eq_of_label_eq Q hLabel
  have hY : CornerGluing.translate u (interiorBlockCells Q d.val) =
      CornerGluing.translate (childShift ω) (ω.compose D) :=
    (congrArg (CornerGluing.translate u) hCells).trans hiY
  have hTrans : CornerGluing.translate (v - u + childShift ω) (interiorBlockCells P b.val) =
      interiorBlockCells Q d.val := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u + childShift ω) = childShift ω + v by abel,
      ← CornerGluing.translate_translate, hP, hY]
  let e := originalTranslatedBlockIndexEquiv P Q b d hb hd (v - u + childShift ω) hTrans
  have hM : (originalWholeChildMatrix Q d).submatrix e e = originalWholeChildMatrix P b :=
    originalTranslatedBlock_matrix P Q b d hb hd (v - u + childShift ω) hTrans
  exact ⟨d, hY, e, congrArg (fun A => A.map φ) hM⟩

/-- **The literal native auxiliary supplies a certified original residue window at every legal mark.**
Its full proper inverse is produced by residue regularity, and the full child endpoints and both cuts
are read from the actual auxiliary; the child occurs translated by `childShift ω`. -/
theorem native_auxiliary_residue_window_exists_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period)
    {D Y : Diagram} (hD : IsConnectedSkew D) {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    let d := span (ω.compose D)
    let N := (P.topVar : ℕ) + 1
    let r := (Fin.succEmb n).trans (residueProbeRows P)
    let s := Fin.castSuccEmb.trans (residueProbeCols P)
    ∃ (i : Fin n), P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) =
        CornerGluing.translate (childShift ω) (ω.compose D) ∧
      (∃ s t : ℤ, ω.HasPhases s t ∧
        NativeForwardWordReceipt ω P.cells (span (thickenedCoarse D)) s t) ∧
      ∃ (R S : Fin (interiorBlockLength P i + 1) ↪ Fin (d + 1))
        (W : ResidueChildWindow c N (d + 1) (Fin n) (Fin (interiorBlockLength P i + 1)) R S),
        W.start = ω.period.toNat ∧ W.rows = r ∧ W.cols = s ∧
          W.index = originalChildIndex P i := by
  let A := thickenedCoarse D
  let F := ω.compose A
  let p := ω.period.toNat
  let d := span (ω.compose D)
  let N := (P.topVar : ℕ) + 1
  let r : Fin n ↪ Fin N := (Fin.succEmb n).trans (residueProbeRows P)
  let s : Fin n ↪ Fin N := Fin.castSuccEmb.trans (residueProbeCols P)
  have hP' : F = SkewGluing.translate u P.cells := hP
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨s₀, t₀, hph, hwords, hreg⟩ :=
    native_auxiliary_original_receipt_all hω hp hD c hhigh hchild P u hP
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs hreg
  obtain ⟨i, hi, he, hl, hh⟩ := native_auxiliary_original_child_block_all hω hp hD P u hP
  have hcuts := (native_auxiliary_child_window_all hω hp hD).2.2.2
  have h0 := original_profile_flags_at_physical_cut P u hP' p hcuts.1 r s hr hs
  have h1 := original_profile_flags_at_physical_cut P u hP' (p + d + 1) hcuts.2 r s hr hs
  have h1' : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) (p + (d + 1)) := by
    simpa only [Nat.add_assoc] using h1
  have hp' : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hlast : (s (interiorBlockLast P i)).val = p := by
    have h : ((s (interiorBlockLast P i)).val : ℤ) = (p : ℤ) :=
      (hs _).trans (hl.trans hp'.symm)
    exact_mod_cast h
  have hfirst : (r (interiorBlockFirst P i)).val = p + d := by
    have h : ((r (interiorBlockFirst P i)).val : ℤ) = ((p + d : ℕ) : ℤ) := by
      rw [hr, hh, Nat.cast_add, hp']
    exact_mod_cast h
  obtain ⟨R, S, W, hW, hWr, hWs, _, hWindex⟩ :=
    residue_child_window_of_original_block c P i r s B hr hs hAB hBA h0 h1' hfirst hlast
  exact ⟨i, hi, he, ⟨s₀, t₀, hph, hwords⟩, R, S, W, hW, hWr, hWs, hWindex⟩

private theorem allmarks_child_index_same_block {n : ℕ} (P : CornerGluing.Profile n)
    (i : Fin n) (j : Fin (interiorBlockLength P i + 1)) :
    interiorBlock P (originalChildIndex P i j) = interiorBlock P i := by
  have h := interiorBlock_slice_same P i j
  rw [originalBlockInterval_first] at h
  exact h.trans ((mem_interiorBlockFiber P i _).mp (interiorBlockFirst_mem P i))

private theorem allmarks_child_index_last {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    originalChildIndex P i (Fin.last _) = interiorBlockLast P i :=
  originalBlockInterval_last P i

private theorem auxiliary_equal_component_least_column_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {m : ℕ} (Q : CornerGluing.Profile m) (j : Fin m)
    (hj : Q.zeta j.castSucc < Q.xi j.succ) (u : ℤ × ℤ)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells)
    (hLit : CornerGluing.translate u (interiorBlockCells Q j) =
      CornerGluing.translate (childShift ω) (ω.compose D)) :
    Q.zeta (interiorBlockLast Q j).castSucc = ω.period := by
  let F := ω.compose (thickenedCoarse D)
  let Y0 := ω.compose D
  let Y := CornerGluing.translate (childShift ω) Y0
  let E := interiorBlockCells Q j
  have hY0 : IsConnectedSkew Y0 := hω.isConnectedSkew_compose hD
  have hminF : CornerGluing.minContent F = CornerGluing.content u := by
    change CornerGluing.minContent (ω.compose (thickenedCoarse D)) = _
    rw [hQ, CornerGluing.minContent_translate Q.isConnectedSkew_cells.2.1, Q.minContent_cells,
      zero_add]
  have hminY : CornerGluing.minContent Y = CornerGluing.minContent E + CornerGluing.content u :=
    (congrArg CornerGluing.minContent hLit).symm.trans
      (CornerGluing.minContent_translate (interiorBlockCells_connected Q j hj).2.1 u)
  have hc0 : CornerGluing.content (childShift ω) = 0 := content_childShift ω
  have hminY' : CornerGluing.minContent Y = CornerGluing.minContent Y0 := by
    change CornerGluing.minContent (CornerGluing.translate (childShift ω) Y0) = _
    rw [CornerGluing.minContent_translate hY0.2.1, hc0, add_zero]
  have hstart : CornerGluing.minContent Y0 = CornerGluing.minContent F + ω.period :=
    (native_auxiliary_child_window_all hω hp hD).1
  have hcol : CornerGluing.minContent E = Q.zeta (interiorBlockLast Q j).castSucc :=
    interiorBlockCells_minContent Q j hj
  linarith only [hminF, hminY, hminY', hstart, hcol]

/-- The native auxiliary has a certified original residue window on the
same local physical flags as the given actual original occurrence. The
reference is the literal constructed auxiliary and its inverse is not
assumed. All positions in the child, including both extreme flags, use
identical local labels in the two complete readings. -/
theorem native_auxiliary_on_original_child_labels_all
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {D : Diagram} (hD : IsConnectedSkew D) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ))
    {n m N : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (i : Fin n) (hi : P.zeta i.castSucc < P.xi i.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P i) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells)
    {r s : Fin (interiorBlockLength P i + 1) ↪ Fin (span (ω.compose D) + 1)}
    (W : ResidueChildWindow c N (span (ω.compose D) + 1) (Fin n)
      (Fin (interiorBlockLength P i + 1)) r s)
    (hIndex : W.index = originalChildIndex P i)
    (hRows : ∀ k, ((W.rows k).val : ℤ) = P.xi k.succ)
    (hCols : ∀ k, ((W.cols k).val : ℤ) = P.zeta k.castSucc)
    (hLeast : (W.cols (interiorBlockLast P i)).val = W.start) :
    (∃ s t : ℤ, ω.HasPhases s t ∧
        NativeForwardWordReceipt ω Q.cells (span (thickenedCoarse D)) s t) ∧
      ∃ U : ResidueChildWindow c ((Q.topVar : ℕ) + 1) (span (ω.compose D) + 1)
          (Fin m) (Fin (interiorBlockLength P i + 1)) r s,
        U.start = ω.period.toNat ∧
          U.rows = (Fin.succEmb m).trans (residueProbeRows Q) ∧
          U.cols = Fin.castSuccEmb.trans (residueProbeCols Q) := by
  obtain ⟨j, hj, hLit, hWords, R, S, W₀, hStart₀, hRows₀, hCols₀, hIndex₀⟩ :=
    native_auxiliary_residue_window_exists_all hω hp hD c hhigh hchild Q u hQ
  have hTrans : CornerGluing.translate (v - u + childShift ω) (interiorBlockCells P i) = interiorBlockCells Q j := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u + childShift ω) = childShift ω + v by abel,
      ← CornerGluing.translate_translate, hP, hLit]
  have hn := interiorBlockCells_translated_length P Q i j hi hj (v - u + childShift ω) hTrans
  let e := finCongr (congrArg (fun k : ℕ => k + 1) hn)
  have hFirst := (interiorBlockCells_translated_row_extremes P Q i j hi hj (v - u + childShift ω) hTrans).1
  have hEndpoints (k : Fin (interiorBlockLength P i + 1)) :
      Q.xi (originalChildIndex Q j (e k)).succ =
        P.xi (originalChildIndex P i k).succ + CornerGluing.content (v - u + childShift ω) ∧
      Q.zeta (originalChildIndex Q j (e k)).castSucc =
        P.zeta (originalChildIndex P i k).castSucc + CornerGluing.content (v - u + childShift ω) := by
    let x := originalChildIndex P i k
    let y := originalChildIndex Q j (e k)
    have hx : (x.val : ℤ) = ((interiorBlockFirst P i).val : ℤ) + k.val := by
      change (((interiorBlockFirst P i).val + k.val : ℕ) : ℤ) = _
      rw [Nat.cast_add]
    have hy : (y.val : ℤ) = ((interiorBlockFirst Q j).val : ℤ) + k.val := by
      change (((interiorBlockFirst Q j).val + (e k).val : ℕ) : ℤ) = _
      rw [Nat.cast_add, show (e k).val = k.val from rfl]
    have hxy : (y : ℤ) = (x : ℤ) + (v - u + childShift ω).1 := by
      change ((interiorBlockFirst Q j).val : ℤ) =
        ((interiorBlockFirst P i).val : ℤ) + (v - u + childShift ω).1 at hFirst
      change (y.val : ℤ) = (x.val : ℤ) + (v - u + childShift ω).1
      linarith only [hx, hy, hFirst]
    exact interiorBlockCells_translated_row_endpoints P Q i x j y hi hj
      (allmarks_child_index_same_block P i k) (allmarks_child_index_same_block Q j (e k))
      (v - u + childShift ω) hxy hTrans
  have hrows₀ (k : Fin m) : ((W₀.rows k).val : ℤ) = Q.xi k.succ := by
    rw [hRows₀]
    exact Int.toNat_of_nonneg (Q.xi_pos k.succ).le
  have hcols₀ (k : Fin m) : ((W₀.cols k).val : ℤ) = Q.zeta k.castSucc := by
    rw [hCols₀]
    exact Int.toNat_of_nonneg (Q.zeta_nonneg k.castSucc)
  have hr (k : Fin (interiorBlockLength P i + 1)) :
      ((W₀.rows (W₀.index (e k))).val : ℤ) =
        ((W.rows (W.index k)).val : ℤ) + CornerGluing.content (v - u + childShift ω) := by
    rw [hIndex, hIndex₀, hRows, hrows₀]
    exact (hEndpoints k).1
  have hs (k : Fin (interiorBlockLength P i + 1)) :
      ((W₀.cols (W₀.index (e k))).val : ℤ) =
        ((W.cols (W.index k)).val : ℤ) + CornerGluing.content (v - u + childShift ω) := by
    rw [hIndex, hIndex₀, hCols, hcols₀]
    exact (hEndpoints k).2
  let k := Fin.last (interiorBlockLength P i)
  have hk : e k = Fin.last (interiorBlockLength Q j) := Fin.ext hn
  have hLeast₀ : ((W₀.cols (interiorBlockLast Q j)).val : ℤ) = (W₀.start : ℤ) := by
    rw [hcols₀, hStart₀, Int.toNat_of_nonneg hω.period_pos.le]
    exact auxiliary_equal_component_least_column_all hω hp hD Q j hj u hQ hLit
  have hAnchor : ∃ k,
      (W.cols (W.index k)).val = W.start ∧ (W₀.cols (W₀.index (e k))).val = W₀.start := by
    refine ⟨k, ?_, ?_⟩
    · rw [hIndex]
      change (W.cols (originalChildIndex P i (Fin.last _))).val = _
      rw [allmarks_child_index_last, hLeast]
    · rw [hIndex₀, hk, allmarks_child_index_last]
      exact_mod_cast hLeast₀
  obtain ⟨U, hsU, hrU, hcU, _⟩ :=
    translated_original_child_windows_share_labels c W W₀ e (CornerGluing.content (v - u + childShift ω))
      hr hs hAnchor
  exact ⟨hWords, U, hsU.trans hStart₀, hrU.trans hRows₀, hcU.trans hCols₀⟩

/-- The hypotheses of `native_auxiliary_original_child_block_all` are satisfiable at every legal mark
and connected outer: the auxiliary has a normalized profile, and the block exists. -/
theorem native_auxiliary_original_child_block_all_exists {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ (n : ℕ) (P : CornerGluing.Profile n) (u : ℤ × ℤ),
      ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells ∧
      ∃ i : Fin n, P.zeta i.castSucc < P.xi i.succ ∧
        CornerGluing.translate u (interiorBlockCells P i) =
          CornerGluing.translate (childShift ω) (ω.compose D) ∧
        P.zeta (interiorBlockLast P i).castSucc = ω.period ∧
        P.xi (interiorBlockFirst P i).succ = ω.period + (span (ω.compose D) : ℤ) := by
  have hF : CornerGluing.IsConnectedSkew (ω.compose (thickenedCoarse D)) :=
    hω.isConnectedSkew_compose (thickened_coarse_isConnectedSkew hD)
  obtain ⟨n, P, u, hu⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hF
  exact ⟨n, P, u, hu, native_auxiliary_original_child_block_all hω hp hD P u hu⟩

example : True := by
  have h1 := native_auxiliary_original_child_block_all_exists (ω := hookInner) (D := skewOf [2, 2] [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := native_auxiliary_original_child_block_all_exists (ω := gaugeInnerB)
    (D := skewOf [2, 2] []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  trivial

end SkewRestorationBash
