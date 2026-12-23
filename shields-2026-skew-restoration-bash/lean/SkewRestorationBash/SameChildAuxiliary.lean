/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.OlsonHarris.Plan.MarkFacts.Band
import SkewGluing.OlsonHarris.Plan.EdgeCase.Pieces
import SkewGluing.Local.ComposeOrd
import SkewGluing.Local.EmptyMark
import SkewGluing.Decoder.Heights
import CornerGluing.InteriorBounds

/-!
# Actual auxiliary realization of the whole native child

The coarse preimage thickens every diagonal of the child's outer by one
southeast cell and adds the two singleton end diagonals. It has the child
outer as its literal southeast interior, and does not prescribe any internal
cut of that child.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private def thickLo (D : Diagram) (k : ℤ) : ℤ :=
  if k = minContent D - 1 then diagLo D (minContent D) + 1
  else if k = maxContent D + 1 then diagLo D (maxContent D)
  else diagLo D k

private def thickHi (D : Diagram) (k : ℤ) : ℤ :=
  if k = minContent D - 1 then diagLo D (minContent D) + 1
  else if k = maxContent D + 1 then diagLo D (maxContent D)
  else diagHi D k + 1

/-- Add one southeast row to each occupied content interval and one singleton
at each exterior content. This is a literal diagram in the original frame. -/
def thickenedCoarse (D : Diagram) : Diagram :=
  (Finset.Icc (minContent D - 1) (maxContent D + 1)).biUnion fun k =>
    (Finset.Icc (thickLo D k) (thickHi D k)).image fun r => (r, r + k)

private theorem mem_thickenedCoarse_diag (D : Diagram) (k r : ℤ) :
    (r, r + k) ∈ thickenedCoarse D ↔
      (minContent D - 1 ≤ k ∧ k ≤ maxContent D + 1) ∧
        thickLo D k ≤ r ∧ r ≤ thickHi D k := by
  simp only [thickenedCoarse, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, he⟩
    have e : a = k := by omega
    subst a
    exact ⟨ha, hb⟩
  · rintro ⟨hk, hr⟩
    exact ⟨k, hk, r, hr, rfl, rfl⟩

private theorem coarse_extrema_order {D : Diagram} (hD : IsConnectedSkew D) :
    minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)

private theorem thickLo_inside {D : Diagram} {k : ℤ}
    (h : minContent D ≤ k ∧ k ≤ maxContent D) : thickLo D k = diagLo D k := by
  simp only [thickLo, ite_eq_right (by omega : k ≠ minContent D - 1),
    ite_eq_right (by omega : k ≠ maxContent D + 1)]

private theorem thickHi_inside {D : Diagram} {k : ℤ}
    (h : minContent D ≤ k ∧ k ≤ maxContent D) : thickHi D k = diagHi D k + 1 := by
  simp only [thickHi, ite_eq_right (by omega : k ≠ minContent D - 1),
    ite_eq_right (by omega : k ≠ maxContent D + 1)]

private theorem thick_left (D : Diagram) :
    thickLo D (minContent D - 1) = diagLo D (minContent D) + 1 ∧
    thickHi D (minContent D - 1) = diagLo D (minContent D) + 1 := by
  simp only [thickLo, thickHi, ite_true, true_and]

private theorem thick_right {D : Diagram} (hD : IsConnectedSkew D) :
    thickLo D (maxContent D + 1) = diagLo D (maxContent D) ∧
    thickHi D (maxContent D + 1) = diagLo D (maxContent D) := by
  have hm := coarse_extrema_order hD
  simp only [thickLo, thickHi, ite_eq_right (by omega : maxContent D + 1 ≠ minContent D - 1),
    ite_true, true_and]

private theorem thick_interval_nonempty {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : minContent D - 1 ≤ k ∧ k ≤ maxContent D + 1) : thickLo D k ≤ thickHi D k := by
  by_cases hl : k = minContent D - 1
  · rw [hl, (thick_left D).1, (thick_left D).2]
  by_cases hr : k = maxContent D + 1
  · rw [hr, (thick_right hD).1, (thick_right hD).2]
  · have h : minContent D ≤ k ∧ k ≤ maxContent D := by omega
    rw [thickLo_inside h, thickHi_inside h]
    have hc := (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr h
    have := diagLo_le_diagHi hc
    omega

private theorem thick_interval_steps {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : minContent D ≤ k ∧ k ≤ maxContent D + 1) :
    (thickLo D (k - 1) - thickLo D k = 0 ∨ thickLo D (k - 1) - thickLo D k = 1) ∧
    (thickHi D (k - 1) - thickHi D k = 0 ∨ thickHi D (k - 1) - thickHi D k = 1) := by
  have hm := coarse_extrema_order hD
  by_cases hl : k = minContent D
  · subst k
    have h : minContent D ≤ minContent D ∧ minContent D ≤ maxContent D := ⟨le_rfl, hm⟩
    rw [(thick_left D).1, (thick_left D).2, thickLo_inside h, thickHi_inside h, (D_ends hD).1]
    constructor <;> omega
  · by_cases hr : k = maxContent D + 1
    · subst k
      have h : minContent D ≤ maxContent D ∧ maxContent D ≤ maxContent D := ⟨hm, le_rfl⟩
      rw [add_sub_cancel_right, (thick_right hD).1, (thick_right hD).2,
        thickLo_inside h, thickHi_inside h, (D_ends hD).2]
      constructor <;> omega
    · have h : minContent D ≤ k ∧ k ≤ maxContent D := by omega
      have h' : minContent D ≤ k - 1 ∧ k - 1 ≤ maxContent D := by omega
      rw [thickLo_inside h, thickLo_inside h', thickHi_inside h, thickHi_inside h',
        add_sub_add_right_eq_sub]
      exact D_bits hD (by omega) h.2

/-- The padded coarse preimage is connected skew, with true singleton caps. -/
theorem thickened_coarse_isConnectedSkew {D : Diagram} (hD : IsConnectedSkew D) :
    IsConnectedSkew (thickenedCoarse D) := by
  apply isConnectedSkew_iff_diagonal.mpr
  let c := minContent D - 1
  have hs := span_eq_of_isConnectedSkew hD
  have hm := coarse_extrema_order hD
  refine Plan.MarkFacts.hasDiagonalShape_of_intervals (c := c) (n := span D + 2)
    (L := fun a => thickLo D (c + a)) (R := fun a => thickHi D (c + a)) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro a r
    rw [mem_thickenedCoarse_diag]
    have he : (minContent D - 1 ≤ c + a ∧ c + a ≤ maxContent D + 1) ↔
        0 ≤ a ∧ a < (span D + 2 : ℕ) := by
      dsimp [c]
      omega
    rw [he, and_assoc]
  · intro a ha hb
    apply thick_interval_nonempty hD
    dsimp [c]
    omega
  · intro a ha hb
    rw [show c + (a - 1) = (c + a) - 1 by ring]
    exact (thick_interval_steps hD (show minContent D ≤ c + a ∧ c + a ≤ maxContent D + 1 by
      dsimp [c]; omega)).1
  · intro a ha hb
    rw [show c + (a - 1) = (c + a) - 1 by ring]
    exact (thick_interval_steps hD (show minContent D ≤ c + a ∧ c + a ≤ maxContent D + 1 by
      dsimp [c]; omega)).2
  · change thickLo D (minContent D - 1 + 0) = _
    rw [add_zero]
    exact (thick_left D).1.trans (thick_left D).2.symm
  · have he : c + ((span D + 2 : ℕ) - 1 : ℤ) = maxContent D + 1 := by
      dsimp [c]
      omega
    rw [he]
    exact (thick_right hD).1.trans (thick_right hD).2.symm

/-- Both exterior coarse contents are literal; no length is inferred from
an equality of Schur functions. -/
theorem thickened_coarse_extrema {D : Diagram} (hD : IsConnectedSkew D) :
    minContent (thickenedCoarse D) = minContent D - 1 ∧
      maxContent (thickenedCoarse D) = maxContent D + 1 := by
  have h {k : ℤ} : k ∈ contents (thickenedCoarse D) ↔
      minContent D - 1 ≤ k ∧ k ≤ maxContent D + 1 := by
    rw [mem_contents_iff]
    constructor
    · rintro ⟨r, hr⟩
      exact ((mem_thickenedCoarse_diag D k r).mp hr).1
    · intro hk
      exact ⟨thickLo D k, (mem_thickenedCoarse_diag D k _).mpr
        ⟨hk, le_rfl, thick_interval_nonempty hD hk⟩⟩
  have hm := coarse_extrema_order hD
  exact ⟨minContent_eq_of (h.mpr ⟨le_rfl, by omega⟩) (fun _ hk => (h.mp hk).1),
    maxContent_eq_of (h.mpr ⟨by omega, le_rfl⟩) (fun _ hk => (h.mp hk).2)⟩

private theorem thickened_coarse_diag {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : minContent D - 1 ≤ k ∧ k ≤ maxContent D + 1) :
    diagLo (thickenedCoarse D) k = thickLo D k ∧
      diagHi (thickenedCoarse D) k = thickHi D k := by
  have hh := thick_interval_nonempty hD hk
  constructor
  · apply diagLo_eq_of
    · exact (mem_thickenedCoarse_diag D k _).mpr ⟨hk, le_rfl, hh⟩
    · intro i hi
      exact ((mem_thickenedCoarse_diag D k _).mp hi).2.1
  · apply diagHi_eq_of
    · exact (mem_thickenedCoarse_diag D k _).mpr ⟨hk, hh, le_rfl⟩
    · intro i hi
      exact ((mem_thickenedCoarse_diag D k _).mp hi).2.2

/-- An occupied coarse diagonal keeps its first row and gains a last row. -/
theorem thickened_coarse_inside_rows {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : minContent D ≤ k ∧ k ≤ maxContent D) :
    diagLo (thickenedCoarse D) k = diagLo D k ∧
      diagHi (thickenedCoarse D) k = diagHi D k + 1 := by
  have h := thickened_coarse_diag hD (k := k) (by omega)
  rwa [thickLo_inside hk, thickHi_inside hk] at h

/-- The added left and right coarse diagonals are the precise singleton rows. -/
theorem thickened_coarse_end_rows {D : Diagram} (hD : IsConnectedSkew D) :
    (diagLo (thickenedCoarse D) (minContent D - 1) = diagLo D (minContent D) + 1 ∧
      diagHi (thickenedCoarse D) (minContent D - 1) = diagLo D (minContent D) + 1) ∧
    (diagLo (thickenedCoarse D) (maxContent D + 1) = diagLo D (maxContent D) ∧
      diagHi (thickenedCoarse D) (maxContent D + 1) = diagLo D (maxContent D)) := by
  have hm := coarse_extrema_order hD
  have hl := thickened_coarse_diag hD (k := minContent D - 1) (by omega)
  have hr := thickened_coarse_diag hD (k := maxContent D + 1) (by omega)
  rw [(thick_left D).1, (thick_left D).2] at hl
  rw [(thick_right hD).1, (thick_right hD).2] at hr
  exact ⟨hl, hr⟩

/-- The coarse erosion is the actual original child outer, cell for cell. -/
theorem thickened_coarse_interior {D : Diagram} (hD : IsConnectedSkew D) :
    CornerGluing.diagramInterior (thickenedCoarse D) = D := by
  ext ⟨r, s⟩
  let k := s - r
  have he : s = r + k := by dsimp [k]; omega
  rw [he]
  unfold CornerGluing.diagramInterior
  rw [Finset.mem_filter]
  have he' : (r, r + k) + CornerGluing.eCell = (r + 1, r + 1 + k) := by
    ext <;> simp [CornerGluing.eCell, add_right_comm]
  rw [he', mem_thickenedCoarse_diag, mem_thickenedCoarse_diag, hD.1.mem_diag_iff,
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff]
  constructor
  · rintro ⟨⟨hk, hr⟩, ⟨_, hr'⟩⟩
    have hk' : minContent D ≤ k ∧ k ≤ maxContent D := by
      by_contra h
      have hh : k = minContent D - 1 ∨ k = maxContent D + 1 := by omega
      rcases hh with hh | hh
      · rw [hh, (thick_left D).1, (thick_left D).2] at hr hr'
        omega
      · rw [hh, (thick_right hD).1, (thick_right hD).2] at hr hr'
        omega
    rw [thickLo_inside hk', thickHi_inside hk'] at hr hr'
    exact ⟨hk', hr.1, by omega⟩
  · rintro ⟨hk, h₁, h₂⟩
    have hh : minContent D - 1 ≤ k ∧ k ≤ maxContent D + 1 := by omega
    rw [thickLo_inside hk, thickHi_inside hk]
    exact ⟨⟨hh, by omega, by omega⟩, ⟨hh, by omega, by omega⟩⟩

end SkewRestorationBash
