/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCapFlags

/-!
# Actual cap labels of the calibrated zero choice

The closed endpoint omissions determine all four proper label lists in
the two real readings. The turned coordinate is converted back before the
quadratic no-spanning test (`subsec:asymmetric-bit-allocations-e11`).
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_rotate mem_betaY_rotate)
open SkewRibbonPeriod.Response (mem_flagI mem_flagC)

private abbrev slotLabel {w : ℕ} (i : Fin (w + 1)) : ℤ := i.val

private theorem slot_label_injective {w : ℕ} : Function.Injective (slotLabel (w := w)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

private noncomputable def capImageEquiv {w : ℕ} {A : Finset (Fin (w + 1))} {B : Finset ℤ}
    (f : Fin (w + 1) → ℤ) (hf : Function.Injective f) (h : A.image f = B) : ↥A ≃ ↥B :=
  Equiv.ofBijective (fun i => ⟨f i.val, h ▸ Finset.mem_image_of_mem f i.property⟩) ⟨
    fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e)),
    fun j => by
      have hj : j.val ∈ A.image f := h.symm ▸ j.property
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩⟩

private theorem capImageEquiv_apply {w : ℕ} {A : Finset (Fin (w + 1))} {B : Finset ℤ}
    (f : Fin (w + 1) → ℤ) (hf : Function.Injective f) (h : A.image f = B) (i : ↥A) :
    (capImageEquiv f hf h i).val = f i.val := rfl

private theorem slot_image_erase {w : ℕ} (A : Finset (Fin (w + 1))) (a : Fin (w + 1)) :
    (A.erase a).image slotLabel = (A.image slotLabel).erase (slotLabel a) := by
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h, hi⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => h (slot_label_injective e), Finset.mem_image_of_mem _ hi⟩
  · intro hk
    obtain ⟨h, hB⟩ := Finset.mem_erase.mp hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun e => h (congrArg slotLabel e), hi⟩)

private theorem slot_turn_membership {w : ℕ} (A : Finset (Fin (w + 1))) (k : ℤ) :
    k ∈ A.image (fun i => (w : ℤ) - slotLabel i) ↔ (w : ℤ) - k ∈ A.image slotLabel := by
  constructor
  · intro hk
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨i, hi, by omega⟩
  · intro hk
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨i, hi, by omega⟩

private theorem slot_full_rows {U : Diagram} (hU : IsConnectedSkew U) :
    betaX U = ordinaryFullRows U := by
  ext i
  simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hU, ordinaryFullRows,
    Finset.mem_insert, mem_flagI]

private theorem slot_full_cols {U : Diagram} (hU : IsConnectedSkew U) :
    betaY U = ordinaryFullCols U := by
  ext i
  simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hU, ordinaryFullCols,
    Finset.mem_insert, mem_flagC]

/-- Recover the actual four cap enumerations from the two calibrated omissions.
In particular this uses the actual terminal input flags, not the reflection
of the forward cap with its own deletion. -/
noncomputable def ordinary_one_tail_actual_labels_of_omits {H U : Diagram}
    (hU : IsConnectedSkew U) (A : OneTailActualCap H (span U))
    (B : OneTailActualCap (rotate H) (span U))
    (X : OneTailClosedFlags U (span U)) (Y : OneTailClosedFlags (rotate U) (span U))
    (a b : Fin (span U + 1)) (ha : X.OmitsRow A.physicalBoard a) (hb : Y.OmitsRow B.physicalBoard b) :
    OrdinarySourceCapLabels H U (a.val : ℤ) ((span U : ℤ) - b.val) := by
  let w := span U
  let reflect (i : Fin (w + 1)) : ℤ := (w : ℤ) - slotLabel i
  have hReflect : Function.Injective reflect := by
    intro i j h
    exact slot_label_injective (show slotLabel i = slotLabel j by
      change (w : ℤ) - slotLabel i = (w : ℤ) - slotLabel j at h
      omega)
  have hXA : X.rows.image slotLabel = betaX U := X.row_labels
  have hYA : X.cols.image slotLabel = betaY U := X.col_labels
  have hXB : Y.rows.image slotLabel = betaX (rotate U) := Y.row_labels
  have hYB : Y.cols.image slotLabel = betaY (rotate U) := Y.col_labels
  have hlowR : A.rows.image slotLabel = (ordinaryFullRows U).erase (a.val : ℤ) := by
    rw [show A.rows = X.rows.erase a from ha.2.1, slot_image_erase, hXA, slot_full_rows hU]
  have hlowC : A.cols.image slotLabel = (ordinaryFullCols U).erase 0 := by
    rw [show A.cols = X.cols.erase 0 from ha.2.2, slot_image_erase, hYA, slot_full_cols hU]
    simp [slotLabel]
  have hhighR : B.rows.image reflect =
      (ordinaryFullCols U).erase ((span U : ℤ) - b.val) := by
    ext k
    change k ∈ B.rows.image (fun i => (w : ℤ) - slotLabel i) ↔ _
    rw [slot_turn_membership, show B.rows = Y.rows.erase b from hb.2.1,
      slot_image_erase, hXB, Finset.mem_erase, mem_betaX_rotate hU, slot_full_cols hU,
      Finset.mem_erase]
    rw [show (span U : ℤ) - ((w : ℤ) - k) = k by dsimp only [w]; ring]
    exact and_congr (by dsimp only [w, slotLabel]; omega) Iff.rfl
  have hhighC : B.cols.image reflect = (ordinaryFullRows U).erase (span U : ℤ) := by
    ext k
    change k ∈ B.cols.image (fun i => (w : ℤ) - slotLabel i) ↔ _
    rw [slot_turn_membership, show B.cols = Y.cols.erase 0 from hb.2.2,
      slot_image_erase, hYB, Finset.mem_erase, mem_betaY_rotate hU, slot_full_rows hU,
      Finset.mem_erase, show slotLabel (0 : Fin (w + 1)) = 0 from by simp [slotLabel]]
    rw [show (span U : ℤ) - ((w : ℤ) - k) = k by dsimp only [w]; ring]
    exact and_congr (by omega) Iff.rfl
  refine ⟨A.rowEquiv.trans (capImageEquiv slotLabel slot_label_injective hlowR),
    A.colEquiv.trans (capImageEquiv slotLabel slot_label_injective hlowC),
    B.rowEquiv.trans (capImageEquiv reflect hReflect hhighR),
    B.colEquiv.trans (capImageEquiv reflect hReflect hhighC), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Equiv.trans_apply, capImageEquiv_apply]
    exact_mod_cast (A.row_position i).symm
  · intro i
    rw [Equiv.trans_apply, capImageEquiv_apply]
    exact_mod_cast (A.col_position i).symm
  · intro i
    rw [Equiv.trans_apply, capImageEquiv_apply]
    change _ = (w : ℤ) - ((w : ℤ) - slotLabel (B.rowEquiv i).val)
    rw [sub_sub_cancel]
    exact_mod_cast (B.row_position i).symm
  · intro i
    rw [Equiv.trans_apply, capImageEquiv_apply]
    change _ = (w : ℤ) - ((w : ℤ) - slotLabel (B.colEquiv i).val)
    rw [sub_sub_cancel]
    exact_mod_cast (B.col_position i).symm

end SkewRestorationBash
