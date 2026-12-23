/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CutTruncation
import SkewRestorationBash.SlotResidual

/-!
# The slot-row residual of a long probe, from the flags of the long and the short probe

The core `slot_row_residual_fixed` with the truncation of the long probe at its square cut after `S`
built from the left inverse law of the long probe.  The hypotheses are position statements about the
flags: the rows of the long probe below `S` are rows of the short probe, the columns of the short
probe are columns of the long probe, the short probe retains the slot row `n`, and the long probe
retains the row `S`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

namespace Rational

open PeriodicModule

/-- **The slot-row residual of the long probe, from flag position statements.** -/
theorem slot_hterm_of_flags {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ)
    {d : ℕ} {J K0 : Type*} [Fintype J] [DecidableEq J] [Fintype K0] [DecidableEq K0]
    (rowsY colsY : J ↪ Fin (d + 1)) (BY : Matrix J J (OtherField c.top))
    (hABY : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsY colsY * BY = 1)
    (rowsQ colsQ : K0 ↪ Fin (d + 1)) (BQ : Matrix K0 K0 (OtherField c.top))
    (hABQ : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsQ colsQ * BQ = 1)
    (S n : Fin (d + 1)) {a : ℕ} (haS : a ≤ S.val) (han : a ≤ n.val) (hnS : n.val ≤ S.val)
    (hQY : ∀ i, (rowsQ i).val < S.val → ∃ j, rowsY j = rowsQ i)
    (hYQ : ∀ j, ∃ i, colsQ i = colsY j) (hYlt : ∀ j, (colsY j).val < S.val)
    (hn : n ∈ Set.range rowsY) (hSQ : ∃ i, rowsQ i = S)
    (hL : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) a)
    (hR : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) (S.val + 1))
    (hraw : ∀ k, k < S.val + 1 - a → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsY colsY BY) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) S.val) = 0) :
    δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) n.val) = 0 := by
  classical
  obtain ⟨hAW, hBW⟩ := cut_truncation (residuePhysicalLetters c) rowsQ colsQ BQ hABQ hR
  let Jc := {i : K0 // (rowsQ i).val < S.val + 1}
  let e : Jc ↪ K0 := ⟨Subtype.val, Subtype.val_injective⟩
  refine slot_row_residual_fixed c hδ (e.trans rowsQ) (e.trans colsQ) (BQ.submatrix e e) hAW hBW
    rowsY colsY BY hABY rowsQ colsQ BQ hABQ S n haS han hnS ?_ ?_ ?_ hn ?_ ?_ hraw hχ ?_ ?_ ?_
  · -- rows of the truncation are rows of the short probe or the pivot
    rintro _ ⟨i, rfl⟩
    by_cases hlt : (rowsQ i.val).val < S.val
    · obtain ⟨j, hj⟩ := hQY i.val hlt
      exact Or.inr ⟨j, hj⟩
    · have : (rowsQ i.val).val = S.val := by have := i.property; omega
      exact Or.inl (Fin.ext this)
  · -- columns of the short probe are columns of the truncation
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hYQ j
    have hc : (colsQ i).val < S.val + 1 := by rw [hi]; have := hYlt j; omega
    exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩
  · obtain ⟨i, hi⟩ := hSQ
    exact ⟨⟨i, by rw [hi]; omega⟩, hi⟩
  · intro i
    change (rowsQ i.val).val < a ↔ (colsQ i.val).val < a
    exact hL i.val
  · intro i
    constructor
    · intro _; exact (hR i.val).mp i.property
    · intro _; exact i.property
  · rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
  · intro i; exact Nat.lt_succ_iff.mp i.property
  · intro k hk
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
    · rintro ⟨i, hi⟩
      have hc : (colsQ i).val < S.val + 1 := by rw [hi]; omega
      exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩

end Rational

end SkewRestorationBash
