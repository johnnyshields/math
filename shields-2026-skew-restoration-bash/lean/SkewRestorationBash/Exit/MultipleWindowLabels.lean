/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBlockTranslate
import SkewRestorationBash.SameChildWindowRelabel

/-!
# Two residue windows of translates of one child share their child labels

Given two residue windows built from original blocks (rows and columns the residue probe flags,
child index the original block indices), the child flags of the two blocks having equal length and
equal `ξ`, `ζ` up to one constant shift, the second window can be relabelled by the child flags of
the first (`translated_original_child_windows_share_labels`).  This is the hypothesis
`same_child_protected_stencil` needs of its two windows.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

theorem probe_rows_val {k : ℕ} (Pz : CornerGluing.Profile k) (j : Fin (k + 1)) :
    ((residueProbeRows Pz j).val : ℤ) = Pz.xi j := Int.toNat_of_nonneg (Pz.xi_pos j).le

theorem probe_cols_val {k : ℕ} (Pz : CornerGluing.Profile k) (j : Fin (k + 1)) :
    ((residueProbeCols Pz j).val : ℤ) = Pz.zeta j := Int.toNat_of_nonneg (Pz.zeta_nonneg j)

/-- The reference window relabelled by the child flags of the actual window. -/
theorem windows_share_child_labels {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {na nb d d' : ℕ} (Pa : CornerGluing.Profile na) (Pb : CornerGluing.Profile nb)
    (ia : Fin na) (ib : Fin nb)
    {Ra Sa : Fin (interiorBlockLength Pa ia + 1) ↪ Fin d}
    {Rb Sb : Fin (interiorBlockLength Pb ib + 1) ↪ Fin d'}
    (Wa : ResidueChildWindow c ((Pa.topVar : ℕ) + 1) d (Fin na) (Fin (interiorBlockLength Pa ia + 1)) Ra Sa)
    (Wb : ResidueChildWindow c ((Pb.topVar : ℕ) + 1) d' (Fin nb) (Fin (interiorBlockLength Pb ib + 1)) Rb Sb)
    (hWar : Wa.rows = (Fin.succEmb na).trans (residueProbeRows Pa))
    (hWac : Wa.cols = Fin.castSuccEmb.trans (residueProbeCols Pa))
    (hWai : Wa.index = originalChildIndex Pa ia)
    (hWbr : Wb.rows = (Fin.succEmb nb).trans (residueProbeRows Pb))
    (hWbc : Wb.cols = Fin.castSuccEmb.trans (residueProbeCols Pb))
    (hWbi : Wb.index = originalChildIndex Pb ib)
    (hdd : d' = d) (hlen : interiorBlockLength Pb ib = interiorBlockLength Pa ia) (v : ℤ)
    (hflags : ∀ k : ℕ, k ≤ interiorBlockLength Pa ia →
      ∀ (ha : (interiorBlockFirst Pa ia).val + k < na)
        (hb : (interiorBlockFirst Pb ib).val + k < nb),
      Pb.xi (⟨(interiorBlockFirst Pb ib).val + k, hb⟩ : Fin nb).succ =
          Pa.xi (⟨(interiorBlockFirst Pa ia).val + k, ha⟩ : Fin na).succ + v ∧
        Pb.zeta (⟨(interiorBlockFirst Pb ib).val + k, hb⟩ : Fin nb).castSucc =
          Pa.zeta (⟨(interiorBlockFirst Pa ia).val + k, ha⟩ : Fin na).castSucc + v)
    (hstA : (Pa.zeta (interiorBlockLast Pa ia).castSucc) = (Wa.start : ℤ))
    (hstB : (Pb.zeta (interiorBlockLast Pb ib).castSucc) = (Wb.start : ℤ)) :
    ∃ U : ResidueChildWindow c ((Pb.topVar : ℕ) + 1) d (Fin nb) (Fin (interiorBlockLength Pa ia + 1)) Ra Sa,
      U.start = Wb.start ∧ U.rows = Wb.rows ∧ U.cols = Wb.cols ∧ U.inverse = Wb.inverse := by
  subst hdd
  let e : Fin (interiorBlockLength Pa ia + 1) ≃ Fin (interiorBlockLength Pb ib + 1) :=
    finCongr (by rw [hlen])
  have hidx (j : Fin (interiorBlockLength Pa ia + 1)) :
      (interiorBlockFirst Pa ia).val + j.val < na ∧ (interiorBlockFirst Pb ib).val + j.val < nb := by
    have := j.isLt
    have h1 := interiorBlock_interval_bound Pa ia
    have h2 := interiorBlock_interval_bound Pb ib
    omega
  have eidx (j : Fin (interiorBlockLength Pa ia + 1)) :
      originalChildIndex Pb ib (e j) = ⟨(interiorBlockFirst Pb ib).val + j.val, (hidx j).2⟩ :=
    Fin.ext rfl
  have aidx (j : Fin (interiorBlockLength Pa ia + 1)) :
      originalChildIndex Pa ia j = ⟨(interiorBlockFirst Pa ia).val + j.val, (hidx j).1⟩ :=
    Fin.ext rfl
  refine translated_original_child_windows_share_labels c Wa Wb e v ?_ ?_ ?_
  · intro j
    have h := (hflags j.val (by have := j.isLt; omega) (hidx j).1 (hidx j).2).1
    rw [hWai, hWar, hWbi, hWbr]
    change ((residueProbeRows Pb ((originalChildIndex Pb ib (e j)).succ)).val : ℤ) =
      ((residueProbeRows Pa ((originalChildIndex Pa ia j).succ)).val : ℤ) + v
    rw [probe_rows_val, probe_rows_val, eidx, aidx]
    exact h
  · intro j
    have h := (hflags j.val (by have := j.isLt; omega) (hidx j).1 (hidx j).2).2
    rw [hWai, hWac, hWbi, hWbc]
    change ((residueProbeCols Pb ((originalChildIndex Pb ib (e j)).castSucc)).val : ℤ) =
      ((residueProbeCols Pa ((originalChildIndex Pa ia j).castSucc)).val : ℤ) + v
    rw [probe_cols_val, probe_cols_val, eidx, aidx]
    exact h
  · have hlastA : originalChildIndex Pa ia (Fin.last _) = interiorBlockLast Pa ia := by
      apply Fin.ext
      have := Fin.le_def.mp (interiorBlockFirst_le_last Pa ia)
      change (interiorBlockFirst Pa ia).val + interiorBlockLength Pa ia = _
      unfold interiorBlockLength; omega
    have hlastB : originalChildIndex Pb ib (e (Fin.last _)) = interiorBlockLast Pb ib := by
      apply Fin.ext
      have := Fin.le_def.mp (interiorBlockFirst_le_last Pb ib)
      change (interiorBlockFirst Pb ib).val + (e (Fin.last _)).val = _
      have he : (e (Fin.last (interiorBlockLength Pa ia))).val = interiorBlockLength Pa ia := rfl
      rw [he]
      unfold interiorBlockLength at hlen ⊢
      omega
    refine ⟨Fin.last _, ?_, ?_⟩
    · rw [hWai, hWac]
      change (residueProbeCols Pa ((originalChildIndex Pa ia (Fin.last _)).castSucc)).val = Wa.start
      rw [hlastA]
      have h := probe_cols_val Pa (interiorBlockLast Pa ia).castSucc
      omega
    · rw [hWbi, hWbc]
      change (residueProbeCols Pb ((originalChildIndex Pb ib (e (Fin.last _))).castSucc)).val = Wb.start
      rw [hlastB]
      have h := probe_cols_val Pb (interiorBlockLast Pb ib).castSucc
      omega

end SkewRestorationBash
