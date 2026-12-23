/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.ComponentTranslation
import CornerGluing.TransportCoefficient
import SkewCornerDescent.Matrix.OriginalHorizontalSplice
import SkewRestorationBash.SameChildComposition

/-!
# The auxiliary in its original matrix coordinates

An actual normalized profile of the constructed auxiliary supplies its own
native word receipt and a regular proper cofactor. The literal same-child
component is read back as the entire original block, including the least
column and greatest row that bound its true closed physical window.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix MvPolynomial

private theorem auxiliary_small_phases {ω : MarkedInner} (hω : ω.IsLegal)
    (hw : ω.widthZ ≤ 1) : ω.HasPhases ω.widthZ 0 := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hph⟩
  · exact Or.inl ⟨hW, (show ω.IsLegalEmpty from ⟨hω, hW⟩).width_zero, rfl⟩
  · have hs₁ := hph.1
    have hs₂ := hph.2.1
    have ht₁ := hph.2.2.1
    have ht₂ := hph.2.2.2.1
    have hs : s = ω.widthZ := by omega
    have ht : t = 0 := by omega
    rw [hs, ht] at hph
    exact Or.inr ⟨hW, hph⟩

/-- Every literal original profile of the auxiliary has the actual narrow
native words and its proper cofactor survives the selected residue. -/
theorem native_auxiliary_original_receipt {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1) {D X : Diagram} (hD : IsConnectedSkew D)
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    NativeForwardWordReceipt ω P.cells (span (thickenedCoarse D)) ω.widthZ 0 ∧
      c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
  let A := thickenedCoarse D
  let F := ω.compose A
  have hA := thickened_coarse_isConnectedSkew hD
  have hF : CornerGluing.IsConnectedSkew F := hω.isConnectedSkew_compose hA
  have hP' : F = SkewGluing.translate u P.cells := hP
  have hchart : ∃ v, P.cells = SkewGluing.translate v (ω.compose A) := by
    refine ⟨-u, ?_⟩
    change P.cells = SkewGluing.translate (-u) F
    rw [hP', SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have hwords := native_forward_words_of_chart hω hp (auxiliary_small_phases hω hw) hA hchart
  have hSchur : CornerGluing.cellSchur F hF.1 = P.schur :=
    CornerGluing.cellSchur_eq_profile hF P u hP
  have htop : (P.topVar : ℕ) = CornerGluing.span F := by
    calc
      _ = CornerGluing.span P.cells := P.span_cells_eq_topVar.symm
      _ = CornerGluing.span (CornerGluing.translate u P.cells) :=
        (CornerGluing.span_translate u).symm
      _ = _ := (congrArg CornerGluing.span hP).symm
  refine ⟨hwords, ?_⟩
  rw [← hSchur, CornerGluing.pderiv_cellSchur_corner hF P.topVar htop,
    map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (native_auxiliary_cofactor_regular hω hD c hhigh hchild)

private theorem original_block_greatest_content {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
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

/-- The literal child component of the actual auxiliary occurs on the full
original block whose least column is exactly `p` and greatest row is exactly
`p + V`. Neither end flag is replaced by a prefix-mouth flag. -/
theorem native_auxiliary_original_child_block {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    ∃ i : Fin n, P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) = ω.compose D ∧
      P.zeta (interiorBlockLast P i).castSucc = ω.period ∧
      P.xi (interiorBlockFirst P i).succ = ω.period + (span (ω.compose D) : ℤ) := by
  let Y := ω.compose D
  let F := ω.compose (thickenedCoarse D)
  have hC : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F) :=
    native_child_is_auxiliary_component hω ha hD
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
  have hminY : CornerGluing.minContent Y = CornerGluing.minContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.minContent hLit).symm.trans
      (CornerGluing.minContent_translate hB.2.1 u)
  have hmaxY : CornerGluing.maxContent Y = CornerGluing.maxContent B + CornerGluing.content u := by
    exact (congrArg CornerGluing.maxContent hLit).symm.trans
      (CornerGluing.maxContent_translate hB.2.1 u)
  have hs := (native_auxiliary_child_window hω ha hp hD).1
  change CornerGluing.minContent Y = CornerGluing.minContent F + ω.period at hs
  have hY : CornerGluing.IsConnectedSkew Y := hω.isConnectedSkew_compose hD
  have hspan := CornerGluing.span_eq_of_isConnectedSkew hY
  change (span Y : ℤ) = CornerGluing.maxContent Y - CornerGluing.minContent Y + 1 at hspan
  have hcol : CornerGluing.minContent B = P.zeta (interiorBlockLast P i).castSucc :=
    interiorBlockCells_minContent P i hi
  have hrow : CornerGluing.maxContent B = P.xi (interiorBlockFirst P i).succ - 1 :=
    original_block_greatest_content P i hi
  have hl : CornerGluing.minContent B = ω.period := by linarith only [hminY, hminF, hs]
  have hr : CornerGluing.maxContent B + 1 = ω.period + (span Y : ℤ) := by
    linarith only [hmaxY, hminY, hspan, hl]
  refine ⟨i, hi, hLit, hcol.symm.trans hl, ?_⟩
  change P.xi (interiorBlockFirst P i).succ = ω.period + (span Y : ℤ)
  linarith only [hrow, hr]

end SkewRestorationBash
