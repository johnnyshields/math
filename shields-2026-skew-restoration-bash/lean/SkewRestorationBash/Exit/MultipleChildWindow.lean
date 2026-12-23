/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/SameChildOriginalProfile.lean
-- (`native_auxiliary_original_child_block`), with the native-auxiliary data replaced by the
-- start offset of an arbitrary component of the interior.
import SkewRestorationBash.SameChildWindowReceipt
import SkewRestorationBash.SameChildOriginalProfile

/-!
# A residue child window for any interior component

For a connected diagram `F = translate u P.cells` with a component `Y` of its interior starting
`a` contents after `minContent F`, the original profile has a block whose least column is `a`
and whose greatest row is `a + span Y - 1 + 1`.  With the two true cuts of `F` at `a` and
`a + span Y + 1` and a regular signed top cofactor at a selected coordinate, the block is a
`ResidueChildWindow`.  Nothing about `Y` is assumed beyond being a component of the interior: in
particular it is not a cell and not native.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

theorem original_block_greatest_content' {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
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

/-- A component of the interior of `translate u P.cells` that starts `a` contents after the
least content is an original block with least column `a` and greatest row `a + span Y - 1`. -/
theorem original_component_block {F Y : Diagram} (hF : IsConnectedSkew F)
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ) (hP : F = CornerGluing.translate u P.cells)
    (hY : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F)) {a : ℕ}
    (hs : CornerGluing.minContent Y = CornerGluing.minContent F + (a : ℤ)) :
    ∃ i : Fin n, P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) = Y ∧
      P.zeta (interiorBlockLast P i).castSucc = (a : ℤ) ∧
      P.xi (interiorBlockFirst P i).succ = (a : ℤ) + (span Y : ℤ) := by
  have hC := hY
  rw [hP, CornerGluing.interior_translate, CornerGluing.edgeComponents_translate] at hC
  obtain ⟨Z, hZ, hZY⟩ := Finset.mem_image.mp hC
  obtain ⟨i, hi, hZi⟩ := (interior_components_eq_blocks P Z).mp hZ
  have hLit : CornerGluing.translate u (interiorBlockCells P i) = Y := by rwa [hZi] at hZY
  let B := interiorBlockCells P i
  have hB : CornerGluing.IsConnectedSkew B := interiorBlockCells_connected P i hi
  have hminF : CornerGluing.minContent F = CornerGluing.content u := by
    rw [hP, CornerGluing.minContent_translate P.isConnectedSkew_cells.2.1, P.minContent_cells,
      zero_add]
  have hminY : CornerGluing.minContent Y = CornerGluing.minContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.minContent hLit).symm.trans
      (CornerGluing.minContent_translate hB.2.1 u)
  have hmaxY : CornerGluing.maxContent Y = CornerGluing.maxContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.maxContent hLit).symm.trans
      (CornerGluing.maxContent_translate hB.2.1 u)
  have hYc : CornerGluing.IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hY
  have hspan := CornerGluing.span_eq_of_isConnectedSkew hYc
  change (span Y : ℤ) = CornerGluing.maxContent Y - CornerGluing.minContent Y + 1 at hspan
  have hcol : CornerGluing.minContent B = P.zeta (interiorBlockLast P i).castSucc :=
    interiorBlockCells_minContent P i hi
  have hrow : CornerGluing.maxContent B = P.xi (interiorBlockFirst P i).succ - 1 :=
    original_block_greatest_content' P i hi
  have hl : CornerGluing.minContent B = (a : ℤ) := by linarith only [hminY, hminF, hs]
  have hr : CornerGluing.maxContent B + 1 = (a : ℤ) + (span Y : ℤ) := by
    linarith only [hmaxY, hminY, hspan, hl]
  refine ⟨i, hi, hLit, hcol.symm.trans hl, ?_⟩
  linarith only [hrow, hr]

/-- The residue window of the interior block `i` of a profile, given its least column and greatest
row and the two true cuts of the diagram. -/
theorem residue_child_window_of_block {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {F : Diagram} {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : F = CornerGluing.translate u P.cells) (i : Fin n) (a d : ℕ)
    (hl : P.zeta (interiorBlockLast P i).castSucc = (a : ℤ))
    (hh : P.xi (interiorBlockFirst P i).succ = (a : ℤ) + (d : ℤ))
    (hbefore : HasPhysicalSquareCutBefore F a)
    (hafter : HasPhysicalSquareCutBefore F (a + (d + 1)))
    (hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0) :
    let N := (P.topVar : ℕ) + 1
    let r := (Fin.succEmb n).trans (residueProbeRows P)
    let s := Fin.castSuccEmb.trans (residueProbeCols P)
    ∃ (R S : Fin (interiorBlockLength P i + 1) ↪ Fin (d + 1))
      (W : ResidueChildWindow c N (d + 1) (Fin n)
        (Fin (interiorBlockLength P i + 1)) R S),
      W.start = a ∧ W.rows = r ∧ W.cols = s ∧ W.index = originalChildIndex P i := by
  intro N r s
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs' (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs' hreg
  have h0 := original_profile_flags_at_physical_cut P u hP a hbefore r s hr hs'
  have h1 := original_profile_flags_at_physical_cut P u hP (a + (d + 1)) hafter r s hr hs'
  have hlast : (s (interiorBlockLast P i)).val = a := by
    have h : ((s (interiorBlockLast P i)).val : ℤ) = (a : ℤ) := (hs' _).trans hl
    exact_mod_cast h
  have hfirst : (r (interiorBlockFirst P i)).val = a + d := by
    have h : ((r (interiorBlockFirst P i)).val : ℤ) = ((a + d : ℕ) : ℤ) := by
      rw [hr, hh, Nat.cast_add]
    exact_mod_cast h
  obtain ⟨R, S, W, hW, hWr, hWs, -, hWindex⟩ :=
    residue_child_window_of_original_block c P i r s B hr hs' hAB hBA h0 h1 hfirst hlast
  exact ⟨R, S, W, hW, hWr, hWs, hWindex⟩

/-- **A residue child window for an interior component of any span.**  The component is placed
by its start offset `a`, the two true cuts of `F` at `a` and `a + span Y + 1` are the hypotheses,
and the signed top cofactor of the profile is regular at the selected coordinate. -/
theorem residue_child_window_of_component {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {F Y : Diagram} (hF : IsConnectedSkew F) {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : F = CornerGluing.translate u P.cells)
    (hY : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F)) {a : ℕ}
    (hs : CornerGluing.minContent Y = CornerGluing.minContent F + (a : ℤ))
    (hbefore : HasPhysicalSquareCutBefore F a)
    (hafter : HasPhysicalSquareCutBefore F (a + (span Y + 1)))
    (hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0) :
    let N := (P.topVar : ℕ) + 1
    let r := (Fin.succEmb n).trans (residueProbeRows P)
    let s := Fin.castSuccEmb.trans (residueProbeCols P)
    ∃ (i : Fin n), P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) = Y ∧
      ∃ (R S : Fin (interiorBlockLength P i + 1) ↪ Fin (span Y + 1))
        (W : ResidueChildWindow c N (span Y + 1) (Fin n)
          (Fin (interiorBlockLength P i + 1)) R S),
        W.start = a ∧ W.rows = r ∧ W.cols = s ∧ W.index = originalChildIndex P i := by
  intro N r s
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs' (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs' hreg
  obtain ⟨i, hi, he, hl, hh⟩ := original_component_block hF P u hP hY hs
  have h0 := original_profile_flags_at_physical_cut P u hP a hbefore r s hr hs'
  have h1 := original_profile_flags_at_physical_cut P u hP (a + (span Y + 1)) hafter r s hr hs'
  have hlast : (s (interiorBlockLast P i)).val = a := by
    have h : ((s (interiorBlockLast P i)).val : ℤ) = (a : ℤ) := (hs' _).trans hl
    exact_mod_cast h
  have hfirst : (r (interiorBlockFirst P i)).val = a + span Y := by
    have h : ((r (interiorBlockFirst P i)).val : ℤ) = ((a + span Y : ℕ) : ℤ) := by
      rw [hr, hh, Nat.cast_add]
    exact_mod_cast h
  obtain ⟨R, S, W, hW, hWr, hWs, _, hWindex⟩ :=
    residue_child_window_of_original_block c P i r s B hr hs' hAB hBA h0 h1 hfirst hlast
  exact ⟨i, hi, he, R, S, W, hW, hWr, hWs, hWindex⟩

/-- Instance check: the native auxiliary of `native_auxiliary_residue_window_exists` is a
component of its interior starting `p` contents after the least content, so the general window
specializes to the one that theorem builds. -/
theorem native_auxiliary_window_of_component {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1)
    {D X : Diagram} (hD : IsConnectedSkew D) {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    ∃ (i : Fin n), CornerGluing.translate u (interiorBlockCells P i) = ω.compose D ∧
      ∃ (R S : Fin (interiorBlockLength P i + 1) ↪ Fin (span (ω.compose D) + 1))
        (W : ResidueChildWindow c ((P.topVar : ℕ) + 1) (span (ω.compose D) + 1) (Fin n)
          (Fin (interiorBlockLength P i + 1)) R S), W.start = ω.period.toNat := by
  have hF : IsConnectedSkew (ω.compose (thickenedCoarse D)) :=
    hω.isConnectedSkew_compose (thickened_coarse_isConnectedSkew hD)
  obtain ⟨-, hreg⟩ := native_auxiliary_original_receipt hω hp hw hD c hhigh hchild P u hP
  have hwin := native_auxiliary_child_window hω ha hp hD
  have hs : CornerGluing.minContent (ω.compose D) =
      CornerGluing.minContent (ω.compose (thickenedCoarse D)) + ((ω.period.toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hω.period_pos.le]; exact hwin.1
  obtain ⟨i, -, he, R, S, W, hW, -⟩ := residue_child_window_of_component c hF P u hP
    (native_child_is_auxiliary_component hω ha hD) hs hwin.2.2.2.1
    (by simpa [Nat.add_assoc] using hwin.2.2.2.2) hreg
  exact ⟨i, he, R, S, W, hW⟩

end SkewRestorationBash
