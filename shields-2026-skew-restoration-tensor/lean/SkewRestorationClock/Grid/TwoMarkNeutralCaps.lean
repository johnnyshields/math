/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkNeutralCaps.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkRunRef
import SkewRestorationClock.Compensation.Comp2NeutralBoard

/-!
# Initial caps of a neutral reference in the actual gauges

The two window inclusions give the two `InitialCap` hypotheses of the two-mark head split.
The second inclusion uses the reflection of the terminal flag window, not a second choice
of neutral flags.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Compensation
  PowerSeries Matrix

private theorem initialCap_of_initial_window {m w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : 0 + (w + 1) ≤ m + 1) (hc : IsCut L (w + 1))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hI : winSel 0 w hw I ⊆ IZ) (hC : CZ ⊆ insert 0 (winSel 0 w hw C)) :
    InitialCap (pB m L 0 w) (projOpOf Z jtSeries (unitU m L jtSeries)) := by
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]
    exact one_ne_zero
  have hlocal := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) hc
  have hpad := isPaddedInverse_blk hL hw (Cell.isCut_zero _) (by simpa only [zero_add] using hc)
  have hnot : (0 : Fin (w + 1)) ∉ winSel 0 w hw C := by
    intro h
    have he : winEmb 0 w hw 0 = (0 : Fin (m + 1)) := Fin.ext (by simp [winEmb])
    have hm : winEmb 0 w hw 0 ∈ C := by
      simpa only [winSel, Finset.mem_filter, Finset.mem_univ, true_and] using h
    exact h0 (he ▸ hm)
  change InitialCap (blk (projOpOf L jtSeries (unitU m L jtSeries)) 0 0 (w + 1)) _
  rw [blk_projOpOf L jtSeries (unitU m L jtSeries) hw (Cell.isCut_zero _)
    (by simpa only [zero_add] using hc)]
  change InitialCap (projOpOf (blk L 0 0 (w + 1)) jtSeries (unitU m L jtSeries)) _
  rw [projOpOf_congr_gauge hU hlocal (blk L 0 0 (w + 1)), projOpOf_congr_gauge hU hlocal Z]
  exact initialCap_of_include hpad hZ hI hC hnot

/-- The cap nesting of a neutral window supplies both initial rows for a two-mark split. -/
theorem paired_initial_caps_of_neutral_flags {r p w M : ℕ} (PH : Profile (r + 1))
    (hsp : M * p + w = Prof.span PH) (hpos : 0 < M * p)
    (cP : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cM : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hflags : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p w 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p w M) (IZ.image Fin.val, CZ.image Fin.val)) :
    let m := Prof.span PH
    let L := Prof.properPaddedInverse PH
    let A := projOpOf Z jtSeries (unitU m L jtSeries)
    InitialCap (pB m L 0 w) A ∧ InitialCap (pB m (antiT L) 0 w) (adj (gram w (bW m L)) A) := by
  intro m L A
  have hw0 : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hL := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0 := Prof.properPadded_zero_notMem PH
  obtain ⟨hT, hT0, _⟩ := board_antiT hL h0 (Prof.properPadded_last_notMem PH)
  have hi := headLists_zero_flags PH (p := p) hw0 (by omega)
  obtain ⟨ht1, ht2, _⟩ := headLists_last_flags PH hwM hsp hpos
  obtain ⟨⟨hIp, hCp⟩, hIm, hCm⟩ := nesting_of_between hi ht1 ht2 hflags
  have hfilter (F : Finset (Fin (w + 1))) :
      (Finset.univ.filter fun x : Fin (w + 1) => (x : ℕ) ∈ F.image Fin.val) = F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨y, hy, e⟩ => Fin.ext e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  dsimp only at hIp hCp hIm hCm
  rw [hfilter] at hIp hCp hIm hCm
  have e (S : Finset (Fin (Prof.span PH + 1))) :
      winSel 0 w hw0 (S.map Fin.revPerm.toEmbedding) =
      (winSel (M * p) w hwM S).map Fin.revPerm.toEmbedding := by
    ext x
    rw [Strip.mem_winSel_rev' (by omega : M * p + (w + 1) + 0 = Prof.span PH + 1) hw0 hwM,
      Finset.mem_map_equiv]
    rfl
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]
    exact one_ne_zero
  have hV : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 hT0)]
    exact one_ne_zero
  refine ⟨initialCap_of_initial_window hL h0 hw0 cP hZ hIp hCp, ?_⟩
  change InitialCap _
    (adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
      (projOpOf Z jtSeries (unitU m L jtSeries)))
  rw [local_projOpOf_adj (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hU hV]
  exact initialCap_of_initial_window hT hT0 hw0 cM (isPaddedInverse_antiT hZ)
    (by rw [e]; exact hIm) (by rw [e]; exact hCm)

private theorem finset_eq_filter_image {w : ℕ} (F : Finset (Fin (w + 1))) :
    Finset.univ.filter (fun x : Fin (w + 1) => (x : ℕ) ∈ F.image Fin.val) = F := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨y, hy, e⟩ => Fin.ext e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Tied local action identifies the action of the full-board block on `R₀` with any neutral
reference for the same end windows. The two cap tables need not name the choices in the same order. -/
theorem neutral_connection_of_tied_action {r p w M j : ℕ} (PH : Profile (r + 1))
    (hsp : M * p + w = Prof.span PH) (hpos : 0 < M * p)
    (c0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hwj : j * p + (w + 1) ≤ Prof.span PH + 1)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    {Z0 Z1 Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C0 I0 C1 I1 CZ IZ : Finset (Fin (w + 1))}
    (hZ0 : IsPaddedInverse (mulMat w jtSeries) Z0 C0 I0)
    (hf0 : (I0.image Fin.val, C0.image Fin.val) = slotHead cs s t R C 0 0)
    (hZ1 : IsPaddedInverse (mulMat w jtSeries) Z1 C1 I1)
    (hf1 : (I1.image Fin.val, C1.image Fin.val) = slotHead cs s t R C 1 1)
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hf : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1)
    (hact : FreeHeadActionTied PH p M j w) :
    ∀ x, rhoRow w (bW (Prof.span PH) (Prof.properPaddedInverse PH)) ⬝ᵥ x = 0 →
      (pB (Prof.span PH) (Prof.properPaddedInverse PH) (j * p) w -
        projOpOf Z jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)) *ᵥ x = 0 := by
  obtain ⟨cs', s', t', R', C', ⟨hb', hI', hT', _, _, _, _⟩, hact'⟩ := hact
  have hs0 := slot_pair_sub (isBase_hst hb') (isBase_hst hb)
    (hI'.symm.trans hI) (hT'.symm.trans hT)
  have hs1 := slot_pair_sub (isBase_hst hb) (isBase_hst hb')
    (hI.symm.trans hI') (hT.symm.trans hT')
  have hZ' : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs' s' t' R' C' 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs' s' t' R' C' 1 1 := by
    rcases hf with h | h
    · rw [h]; exact hs1.1
    · rw [h]; exact hs1.2
  have hpad {D : Finset ℕ × Finset ℕ} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
      {C' I' : Finset (Fin (w + 1))} (hL : IsPaddedInverse (mulMat w jtSeries) L C' I')
      (h : (I'.image Fin.val, C'.image Fin.val) = D) :
      IsPaddedInverse (mulMat w jtSeries) L
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ D.2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ D.1) := by
    rw [← h, finset_eq_filter_image, finset_eq_filter_image]
    exact hL
  rcases hs0.1 with h | h
  · exact twoMark_connection_of_freeAction PH hsp hpos c0 cM c1 c2 hwj hb' hI' hT' hact' Z0
      (hpad hZ0 (hf0.trans h.symm)) hZ hZ'
  · exact twoMark_connection_of_freeAction PH hsp hpos c0 cM c1 c2 hwj hb' hI' hT' hact' Z1
      (hpad hZ1 (hf1.trans h.symm)) hZ hZ'

end SkewRestorationClock.Grid
