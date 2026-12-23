/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadRowsCols
import SkewRestorationBash.OrdinaryNoTailsPanels

/-!
# The ones of the coarse words count the rows

For a connected skew diagram `D` of span `M`, the number of ones among `X_D(1), …, X_D(M-1)`
equals the number of rows minus one, and the same holds for `Y_D`.  Both words telescope to the
change of the last, respectively first, row of the diagonals between the two extreme contents,
which are those of the southwest and northeast corners.
-/

namespace SkewRestorationBash

/-- The southwest corner is alone on the least content, and the northeast corner on the
greatest. -/
private theorem hi_lo_extremes {D : Finset (ℤ × ℤ)} (hD : CornerGluing.IsConnectedSkew D) :
    ∃ r0 r1 : ℤ, ((D.image Prod.fst).card : ℤ) = r1 - r0 + 1 ∧
      CornerGluing.diagHi D (CornerGluing.minContent D) = r1 ∧
      CornerGluing.diagLo D (CornerGluing.minContent D) = r1 ∧
      CornerGluing.diagHi D (CornerGluing.maxContent D) = r0 ∧
      CornerGluing.diagLo D (CornerGluing.maxContent D) = r0 := by
  open CornerGluing in
  obtain ⟨r0, r1, c0, c1, hR, -, hsw, hne, hb, hspan⟩ := connected_skew_corners hD
  have hCne : (contents D).Nonempty := hD.2.1.image _
  have hmin : minContent D = c0 - r1 := by
    unfold minContent
    rw [dite_eq_left hCne]
    apply le_antisymm
    · exact (contents D).min'_le _ (content_mem_contents hsw)
    · apply Finset.le_min'
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have := hb x hx
      simp only [content]
      omega
  have hmax : maxContent D = c1 - r0 := by
    unfold maxContent
    rw [dite_eq_left hCne]
    apply le_antisymm
    · apply Finset.max'_le
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have := hb x hx
      simp only [content]
      omega
    · exact (contents D).le_max' _ (content_mem_contents hne)
  have hlow : ∀ i, (i, i + (c0 - r1)) ∈ D → i = r1 := by
    intro i hi
    have := hb _ hi
    have := hb _ hsw
    simp only at *
    omega
  have hhigh : ∀ i, (i, i + (c1 - r0)) ∈ D → i = r0 := by
    intro i hi
    have := hb _ hi
    simp only at *
    omega
  refine ⟨r0, r1, hR, ?_, ?_, ?_, ?_⟩
  · rw [hmin]
    exact diagHi_eq_of (by simpa using hsw) fun i hi => (hlow i hi).le
  · rw [hmin]
    exact diagLo_eq_of (by simpa using hsw) fun i hi => (hlow i hi).ge
  · rw [hmax]
    exact diagHi_eq_of (by simpa using hne) fun i hi => (hhigh i hi).le
  · rw [hmax]
    exact diagLo_eq_of (by simpa using hne) fun i hi => (hhigh i hi).ge

/-- The ones of `X_D` count the rows: `Σ_{j=1}^{M-1} X_D(j) = R - 1`. -/
theorem sum_Xw_eq_rows_sub_one {D : Finset (ℤ × ℤ)} (hD : CornerGluing.IsConnectedSkew D) :
    ∑ j ∈ Finset.range (CornerGluing.span D - 1), SkewGluing.Xw D ((j : ℤ) + 1) =
      ((D.image Prod.fst).card : ℤ) - 1 := by
  obtain ⟨r0, r1, hR, hlo, -, hhi, -⟩ := hi_lo_extremes (D := D) hD
  have hsp : (CornerGluing.span D : ℤ) = CornerGluing.maxContent D - CornerGluing.minContent D + 1 :=
    CornerGluing.span_eq_of_isConnectedSkew hD
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  have hpos : 1 ≤ CornerGluing.span D := by
    have := SkewGluing.span_pos hD
    omega
  have hstep : ∀ j ∈ Finset.range (CornerGluing.span D - 1), SkewGluing.Xw D ((j : ℤ) + 1) =
      CornerGluing.diagHi D (CornerGluing.minContent D + j) -
        CornerGluing.diagHi D (CornerGluing.minContent D + (j + 1 : ℕ)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [SkewGluing.Xw_of_mem (by omega) (by omega)]
    change CornerGluing.diagHi D (CornerGluing.minContent D + ((j : ℤ) + 1) - 1) -
      CornerGluing.diagHi D (CornerGluing.minContent D + ((j : ℤ) + 1)) = _
    push_cast
    rw [show CornerGluing.minContent D + ((j : ℤ) + 1) - 1 = CornerGluing.minContent D + j by ring]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub'
    (fun i : ℕ => CornerGluing.diagHi D (CornerGluing.minContent D + i))]
  have hm : CornerGluing.minContent D + ((CornerGluing.span D - 1 : ℕ) : ℤ) = CornerGluing.maxContent D := by
    push_cast [Nat.cast_sub hpos]
    omega
  simp only [Nat.cast_zero, add_zero]
  rw [hm, hlo, hhi, hR]
  ring

/-- The ones of `Y_D` also count the rows: `Σ_{j=1}^{M-1} Y_D(j) = R - 1`. -/
theorem sum_Yw_eq_rows_sub_one {D : Finset (ℤ × ℤ)} (hD : CornerGluing.IsConnectedSkew D) :
    ∑ j ∈ Finset.range (CornerGluing.span D - 1), SkewGluing.Yw D ((j : ℤ) + 1) =
      ((D.image Prod.fst).card : ℤ) - 1 := by
  obtain ⟨r0, r1, hR, -, hlo, -, hhi⟩ := hi_lo_extremes (D := D) hD
  have hsp : (CornerGluing.span D : ℤ) = CornerGluing.maxContent D - CornerGluing.minContent D + 1 :=
    CornerGluing.span_eq_of_isConnectedSkew hD
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  have hpos : 1 ≤ CornerGluing.span D := by
    have := SkewGluing.span_pos hD
    omega
  have hstep : ∀ j ∈ Finset.range (CornerGluing.span D - 1), SkewGluing.Yw D ((j : ℤ) + 1) =
      CornerGluing.diagLo D (CornerGluing.minContent D + j) -
        CornerGluing.diagLo D (CornerGluing.minContent D + (j + 1 : ℕ)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [SkewGluing.Yw_of_mem (by omega) (by omega)]
    change CornerGluing.diagLo D (CornerGluing.minContent D + ((j : ℤ) + 1) - 1) -
      CornerGluing.diagLo D (CornerGluing.minContent D + ((j : ℤ) + 1)) = _
    push_cast
    rw [show CornerGluing.minContent D + ((j : ℤ) + 1) - 1 = CornerGluing.minContent D + j by ring]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub'
    (fun i : ℕ => CornerGluing.diagLo D (CornerGluing.minContent D + i))]
  have hm : CornerGluing.minContent D + ((CornerGluing.span D - 1 : ℕ) : ℤ) =
      CornerGluing.maxContent D := by
    push_cast [Nat.cast_sub hpos]
    omega
  simp only [Nat.cast_zero, add_zero]
  rw [hm, hlo, hhi, hR]
  ring
