/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairBothNeutral.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNativeFinal
import SkewRestorationClock.Compensation.Comp2PairCompanion
import SkewRestorationClock.Grid.FreeHeadNeutralAssembly

/-!
# `lem:native-pair`: the nesting of the neutral heads and their decomposition

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The balanced head has `w+1` occupied seats, hence one of the two
neutral choices" and `lem:include`.

* `neutral_nesting`: a head whose flags are a neutral choice lies between the two caps, in the
  flag form of `Incl` for the plain reading and for the turned reading.
* `neutral_decomp`: such a head is the first window block plus a gauge column times a row, in both
  readings.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

section Nesting

/-- **A neutral head lies between the caps**, in the flag form of `lem:include` in both readings:
the initial cap `(IA, insert 0 CA)` and the turn of the terminal cap, `(IJ, insert 0 CJ)`. -/
theorem neutral_nesting {w : ℕ} {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C) {IA CA IJ CJ : Finset (Fin (w + 1))}
    (hI : slotHead cs s t R C 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R C 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val)))
    {e : ℤ} (he : e = 0 ∨ e = 1) {IX CX : Finset (Fin (w + 1))}
    (hX : (IX.image Fin.val, CX.image Fin.val) = slotHead cs s t R C e e) :
    IA ⊆ IX ∧ CX ⊆ insert 0 CA ∧ IJ ⊆ CX.map Fin.revPerm.toEmbedding ∧
      IX.map Fin.revPerm.toEmbedding ⊆ insert 0 CJ := by
  obtain ⟨hb0, hb1⟩ := neutral_between hbase
  have hB : BetweenCaps (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0)
      (slotHead cs s t R C e e) := by
    rcases he with rfl | rfl
    · exact hb0
    · exact hb1
  rw [hI, hT, ← hX] at hB
  obtain ⟨h1, h2, h3, h4⟩ := hB
  unfold turnFlags at h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i', hi', hv⟩ := Finset.mem_image.mp (h1 (Finset.mem_image_of_mem Fin.val hi))
    rwa [← Fin.ext hv]
  · intro c hc
    have := h4 (Finset.mem_image_of_mem Fin.val hc)
    rcases Finset.mem_insert.mp this with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
    · obtain ⟨c', hc', hv⟩ := Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (by rwa [← Fin.ext hv])
  · intro j hj
    have hmem : w - (j : ℕ) ∈ (IJ.image Fin.val).image (fun x => w - x) :=
      Finset.mem_image.mpr ⟨j, Finset.mem_image_of_mem _ hj, rfl⟩
    obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp (h3 hmem)
    refine Finset.mem_map.mpr ⟨c, hc, Fin.ext ?_⟩
    have := c.2
    have := j.2
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro j hj
    obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp (h2 (Finset.mem_image_of_mem Fin.val hix))
    have hyle : y ≤ w := by
      rcases Finset.mem_insert.mp hy with h | h
      · omega
      · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
        have := c.2; omega
    have hrev : (Fin.revPerm.toEmbedding ix : Fin (w + 1)) = ⟨y, by omega⟩ := by
      apply Fin.ext
      have := ix.2
      simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev]
    rcases Finset.mem_insert.mp hy with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
    · obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (by rwa [show (⟨y, by omega⟩ : Fin (w + 1)) = c from
        Fin.ext hcv.symm])

/-- The first window selection of a board in terms of a `Fin (w + 1)` set. -/
theorem winSel_zero_eq_of_iff {m w : ℕ} (hw0 : 0 + (w + 1) ≤ m + 1) {S : Finset (Fin (w + 1))}
    {C : Finset (Fin (m + 1))} (h : ∀ k : Fin (w + 1), k ∈ S ↔ (⟨k, by omega⟩ : Fin (m + 1)) ∈ C) :
    winSel 0 w hw0 C = S := by
  ext k
  unfold winSel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h k]
  have : winEmb 0 w hw0 k = (⟨k, by omega⟩ : Fin (m + 1)) := Fin.ext (by simp [winEmb])
  rw [this]

end Nesting

section Decomp

/-- **A head between the caps is the first window block plus a gauge column times a row, in both
readings.**  `X` has the flags `(IX, CX)`; the nestings are those of `lem:include` for the plain
board `LH` and for its turn `LT`. -/
theorem neutral_decomp {w m m' : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {LT : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    (BH : BoardPair m LH) (BT : BoardPair m' LT) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hw0' : 0 + (w + 1) ≤ m' + 1) (c1 : IsCut LH (w + 1)) (c1' : IsCut LT (w + 1))
    {X : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CX IX : Finset (Fin (w + 1))}
    (hX : IsPaddedInverse (mulMat w jtSeries) X CX IX)
    (n1 : winSel 0 w hw0 BH.I ⊆ IX) (n2 : CX ⊆ insert 0 (winSel 0 w hw0 BH.C))
    (n3 : winSel 0 w hw0' BT.I ⊆ CX.map Fin.revPerm.toEmbedding)
    (n4 : IX.map Fin.revPerm.toEmbedding ⊆ insert 0 (winSel 0 w hw0' BT.C)) :
    (∃ h : Fin (w + 1) → PhysicalCoframeField,
      X = blk LH 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU m LH jtSeries)) h) ∧
    ∃ h' : Fin (w + 1) → PhysicalCoframeField,
      antiT X = blk LT 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU m' LT jtSeries)) h' := by
  obtain ⟨hA, hzA⟩ := first_window_data BH hw0 c1
  obtain ⟨hA', hzA'⟩ := first_window_data BT hw0' c1'
  refine ⟨⟨X 0, ?_⟩, ⟨antiT X 0, ?_⟩⟩
  · have := padded_diff_of_incl hA hX 0 hzA n1 n2
    rw [coeffVec_unitU_first_window hw0 c1]
    exact this
  · have hXt := hX.antiT
    rw [antiT_mulMat] at hXt
    have := padded_diff_of_incl hA' hXt 0 hzA' n3 n4
    rw [coeffVec_unitU_first_window hw0' c1']
    exact this

end Decomp

end SkewRestorationClock.Compensation
