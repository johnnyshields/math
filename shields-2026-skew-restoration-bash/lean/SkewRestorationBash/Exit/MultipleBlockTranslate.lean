/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkChildWindow

/-!
# The flags of an interior block depend only on the translate class of its cells

If the cell diagrams of two genuine interior blocks (of two profiles) are translates by `w`, then
every flag of the first block corresponds to a flag of the second at row index shifted by `w.1`, with
the column `ζ` and the row `ξ` both shifted by `w.2 - w.1`.  This is the identification that lets two
residue windows of translates of one child share their child labels.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- The flags of an interior block are an invariant of the translate class of its cells. -/
theorem interior_block_flags_of_translate {n n' : ℕ} (P : CornerGluing.Profile n)
    (P' : CornerGluing.Profile n') (i : Fin n) (i' : Fin n')
    (hi : P.zeta i.castSucc < P.xi i.succ) (hi' : P'.zeta i'.castSucc < P'.xi i'.succ)
    (w : ℤ × ℤ)
    (hw : CornerGluing.translate w (interiorBlockCells P i) = interiorBlockCells P' i')
    (j : Fin n) (hj : interiorBlock P j = interiorBlock P i) :
    ∃ j' : Fin n', interiorBlock P' j' = interiorBlock P' i' ∧ (j' : ℤ) = (j : ℤ) + w.1 ∧
      P'.zeta j'.castSucc = P.zeta j.castSucc + (w.2 - w.1) ∧
      P'.xi j'.succ = P.xi j.succ + (w.2 - w.1) := by
  have hjg : P.zeta j.castSucc < P.xi j.succ := interior_block_row_nonempty P hi hj
  -- membership in the translated block
  have key : ∀ x : ℤ × ℤ, x ∈ interiorBlockCells P' i' ↔ x - w ∈ interiorBlockCells P i := by
    intro x
    rw [← hw]
    exact CornerGluing.mem_translate
  -- the cell at the least content of row `j`
  have hc1 : ((j : ℤ), P.zeta j.castSucc + j) ∈ interiorBlockCells P i :=
    (mem_interiorBlockCells P i _ _).mpr ⟨j, hj, rfl, le_refl _, by omega⟩
  have hx1 : (((j : ℤ) + w.1), P.zeta j.castSucc + j + w.2) ∈ interiorBlockCells P' i' := by
    rw [key]
    have : (((j : ℤ) + w.1), P.zeta j.castSucc + j + w.2) - w = ((j : ℤ), P.zeta j.castSucc + j) := by
      ext <;> simp
    rw [this]; exact hc1
  obtain ⟨j', hj', hjr, hlo, hhi⟩ := (mem_interiorBlockCells P' i' _ _).mp hx1
  have hj'g : P'.zeta j'.castSucc < P'.xi j'.succ := interior_block_row_nonempty P' hi' hj'
  -- reverse: least content of row `j'`
  have hc2 : ((j' : ℤ), P'.zeta j'.castSucc + j') ∈ interiorBlockCells P' i' :=
    (mem_interiorBlockCells P' i' _ _).mpr ⟨j', hj', rfl, le_refl _, by omega⟩
  have hc2' : ((j' : ℤ) - w.1, P'.zeta j'.castSucc + j' - w.2) ∈ interiorBlockCells P i :=
    (key _).mp hc2
  obtain ⟨jj, hjj, hjjr, hlo2, hhi2⟩ := (mem_interiorBlockCells P i _ _).mp hc2'
  have hjjj : jj = j := by
    apply Fin.ext
    have : (jj : ℤ) = (j : ℤ) := by omega
    exact_mod_cast this
  subst hjjj
  -- upper ends
  have hc3 : ((jj : ℤ), P.xi jj.succ + jj - 1) ∈ interiorBlockCells P i :=
    (mem_interiorBlockCells P i _ _).mpr ⟨jj, hj, rfl, by omega, by omega⟩
  have hx3 : (((jj : ℤ) + w.1), P.xi jj.succ + jj - 1 + w.2) ∈ interiorBlockCells P' i' := by
    rw [key]
    have : (((jj : ℤ) + w.1), P.xi jj.succ + jj - 1 + w.2) - w = ((jj : ℤ), P.xi jj.succ + jj - 1) := by
      ext <;> simp
    rw [this]; exact hc3
  obtain ⟨j3, hj3, hj3r, hlo3, hhi3⟩ := (mem_interiorBlockCells P' i' _ _).mp hx3
  have hj3j : j3 = j' := by
    apply Fin.ext
    have : (j3 : ℤ) = (j' : ℤ) := by omega
    exact_mod_cast this
  subst hj3j
  have hc4 : ((j3 : ℤ), P'.xi j3.succ + j3 - 1) ∈ interiorBlockCells P' i' :=
    (mem_interiorBlockCells P' i' _ _).mpr ⟨j3, hj', rfl, by omega, by omega⟩
  have hc4' : ((j3 : ℤ) - w.1, P'.xi j3.succ + j3 - 1 - w.2) ∈ interiorBlockCells P i :=
    (key _).mp hc4
  obtain ⟨j4, hj4, hj4r, hlo4, hhi4⟩ := (mem_interiorBlockCells P i _ _).mp hc4'
  have hj4j : j4 = jj := by
    apply Fin.ext
    have : (j4 : ℤ) = (jj : ℤ) := by omega
    exact_mod_cast this
  subst hj4j
  refine ⟨j3, hj', by omega, by omega, by omega⟩

/-- The first and last flags of two blocks with translate cells correspond. -/
theorem interior_block_first_last_of_translate {n n' : ℕ} (P : CornerGluing.Profile n)
    (P' : CornerGluing.Profile n') (i : Fin n) (i' : Fin n')
    (hi : P.zeta i.castSucc < P.xi i.succ) (hi' : P'.zeta i'.castSucc < P'.xi i'.succ)
    (w : ℤ × ℤ)
    (hw : CornerGluing.translate w (interiorBlockCells P i) = interiorBlockCells P' i') :
    ((interiorBlockFirst P' i' : Fin n') : ℤ) = (interiorBlockFirst P i : Fin n) + w.1 ∧
      ((interiorBlockLast P' i' : Fin n') : ℤ) = (interiorBlockLast P i : Fin n) + w.1 := by
  have hw' : CornerGluing.translate (-w) (interiorBlockCells P' i') = interiorBlockCells P i := by
    rw [← hw, CornerGluing.translate_translate]
    have : -w + w = 0 := by ext <;> simp
    rw [this, CornerGluing.translate_zero]
  have fwd := fun j hj => interior_block_flags_of_translate P P' i i' hi hi' w hw j hj
  have bwd := fun j' hj' => interior_block_flags_of_translate P' P i' i hi' hi (-w) hw' j' hj'
  have f1 := interiorBlockFirst_mem P i
  have l1 := interiorBlockLast_mem P i
  have f2 := interiorBlockFirst_mem P' i'
  have l2 := interiorBlockLast_mem P' i'
  rw [mem_interiorBlockFiber] at f1 l1 f2 l2
  obtain ⟨a, ha, har, -⟩ := fwd _ f1
  obtain ⟨b, hb, hbr, -⟩ := fwd _ l1
  obtain ⟨c, hc, hcr, -⟩ := bwd _ f2
  obtain ⟨d, hd, hdr, -⟩ := bwd _ l2
  have ha' := (mem_interiorBlockFiber_iff P' i' a).mp ((mem_interiorBlockFiber P' i' a).mpr ha)
  have hb' := (mem_interiorBlockFiber_iff P' i' b).mp ((mem_interiorBlockFiber P' i' b).mpr hb)
  have hc' := (mem_interiorBlockFiber_iff P i c).mp ((mem_interiorBlockFiber P i c).mpr hc)
  have hd' := (mem_interiorBlockFiber_iff P i d).mp ((mem_interiorBlockFiber P i d).mpr hd)
  have ha1 := Fin.le_def.mp ha'.1
  have hb2 := Fin.le_def.mp hb'.2
  have hc1 := Fin.le_def.mp hc'.1
  have hd2 := Fin.le_def.mp hd'.2
  have e1 := Fin.le_def.mp (interiorBlockFirst_le_last P i)
  have e2 := Fin.le_def.mp (interiorBlockFirst_le_last P' i')
  simp only [Prod.fst_neg] at hcr hdr
  constructor <;> omega

end SkewRestorationBash
