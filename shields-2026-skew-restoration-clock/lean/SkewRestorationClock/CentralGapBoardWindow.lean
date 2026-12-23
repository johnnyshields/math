/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralBandSupport
import SkewRestorationClock.CentralSelfTrace

/-!
# The literal weak board of a physically cut central window

Every selected coordinate belongs to the original row or column range.
The board carries all common flags and its full negative inverse, before
any comparison of actual central diagonals or trace energies.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField)

/-- A physical square selected by two true cuts keeps the two complete
flag ranges after translation. Its original inverse window is exactly the
embedded negative inverse of the resulting actual weak board. -/
theorem central_gap_board_of_physical_cuts {I : Type*} [Fintype I] [DecidableEq I]
    {N a d : ℕ} (h : a + (d + 1) ≤ N + 1)
    (rows cols : I ↪ Fin (N + 1)) (V : Matrix I I CohField)
    (hAV : (physicalRawMatrix (N + 1)).submatrix rows cols * V = 1)
    (hVA : V * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (d + 1))) :
    ∃ B : OrdinaryGapBoard (physicalRawMatrix (d + 1)),
      B.physicalInverse = (embeddedNegativeInverse rows cols V).submatrix
        (strideWindow h) (strideWindow h) ∧
      (∀ j : Fin (d + 1), j ∈ B.rows ↔ strideWindow h j ∈ Set.range rows) ∧
      (∀ j : Fin (d + 1), j ∈ B.cols ↔ strideWindow h j ∈ Set.range cols) := by
  classical
  let J := CentralBandFlags (fun i => (rows i).val) a (a + (d + 1))
  let L := centralBandEmbeddings rows cols ha hb
  let A := (physicalRawMatrix (d + 1)).submatrix L.1 L.2
  have hu : IsUnit A := central_band_raw_unit h rows cols ha hb
    ⟨⟨_, V, hAV, hVA⟩, rfl⟩
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hu
  let B := centralGapBoardOfFlags L.1 L.2 A⁻¹ (Matrix.mul_nonsing_inv _ hd)
    (Matrix.nonsing_inv_mul _ hd)
  have hrow (i : J) : strideWindow h (L.1 i) = rows i.val.val := by
    apply Fin.ext
    change a + ((rows i.val.val).val - a) = (rows i.val.val).val
    exact Nat.add_sub_of_le (Nat.le_of_not_gt i.val.property)
  have hcol (i : J) : strideWindow h (L.2 i) = cols i.val.val := by
    apply Fin.ext
    change a + ((cols i.val.val).val - a) = (cols i.val.val).val
    exact Nat.add_sub_of_le ((row_col_from_cut_iff ha _).mp (Nat.le_of_not_gt i.val.property))
  have hiff (j : Fin (d + 1)) (i : I) :
      strideWindow h j = rows i → a ≤ (rows i).val ∧ (rows i).val < a + (d + 1) := by
    intro he
    have hut := congrArg Fin.val he
    change a + j.val = (rows i).val at hut
    have hj := j.isLt
    omega
  have hiff' (j : Fin (d + 1)) (i : I) :
      strideWindow h j = cols i → a ≤ (cols i).val ∧ (cols i).val < a + (d + 1) := by
    intro he
    have hut := congrArg Fin.val he
    change a + j.val = (cols i).val at hut
    have hj := j.isLt
    omega
  have hinj : Function.Injective (strideWindow h) := by
    intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    change a + i.val = a + j.val at hh
    exact Nat.add_left_cancel hh
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [central_band_embedded_inverse h rows cols V hAV hVA ha hb]
    exact central_gap_board_of_flags_inverse L.1 L.2 A⁻¹ _ _
  · intro j
    change j ∈ Finset.univ.map L.1 ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i.val.val, (hrow i).symm⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hl, hh⟩ := hiff j i hi.symm
      let u : J := ⟨⟨i, not_lt.mpr hl⟩, hh⟩
      exact ⟨u, Finset.mem_univ _, hinj ((hrow u).trans hi)⟩
  · intro j
    change j ∈ Finset.univ.map L.2 ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i.val.val, (hcol i).symm⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hl, hh⟩ := hiff' j i hi.symm
      let u : J := ⟨⟨i, not_lt.mpr ((row_col_from_cut_iff ha _).mpr hl)⟩, (hb _).mpr hh⟩
      exact ⟨u, Finset.mem_univ _, hinj ((hcol u).trans hi)⟩

end SkewRestorationClock
