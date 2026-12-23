/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompUnitCellRead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompUnitLink
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Cell.CopyBlocks

/-!
# A `CellRead` of a component from the flags of the first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "The first-window equality gives the indicated quotient" (tex l. 621).

A component `[g, y]`, `y = g + p + w`, `w < p`, of a padded inverse `L` of the Toeplitz square of
`jtSeries` is a `CellRead` of both reads when

* the board and the turned board have the cut at `p`, no selected column `0` and no selected row
  `m`;
* the flags of the positions `1, …, p - 1` of the board are those of `g + 1, …, g + p - 1`
  (columns, `0` excluded; rows, `0` included), and the flags of the positions `m - c` are those of
  `y - c` with the roles of rows and columns exchanged.

`cellRead_of_flags`: the field `fw` is `compU_low_eq` and the field `fw'` is `compU_low_eq` for the
turned component `[rev y, rev g]` (`compData_rev`); the series `W` of `CellRead` is the product of
the gauges of the two reads.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows Matrix PowerSeries Finset

theorem mem_posSet_iff {m : ℕ} {S : Finset (Fin (m + 1))} {c : ℕ} (hc : c < m + 1) :
    c ∈ posSet S ↔ (⟨c, hc⟩ : Fin (m + 1)) ∈ S := by
  unfold posSet
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc, h⟩⟩

theorem mem_posSet_map_rev {m : ℕ} {S : Finset (Fin (m + 1))} {c : ℕ} (hc : c < m + 1) :
    c ∈ posSet (S.map Fin.revPerm.toEmbedding) ↔ m - c ∈ posSet S := by
  rw [mem_posSet_iff hc, mem_posSet_iff (by omega), Finset.mem_map_equiv]
  have : (Fin.revPerm.symm (⟨c, hc⟩ : Fin (m + 1)) : Fin (m + 1)) =
      ⟨m - c, by omega⟩ := Fin.ext (by simp [Fin.revPerm_symm])
  rw [this]

/-- **`fw`, with the flags as position predicates.** -/
theorem compU_low_eq_pos {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S p : ℕ}
    (hS : (y : ℕ) = g + S) (hp1 : 1 ≤ p) (hpS : p ≤ S) (hcut : IsCut L p)
    (h0C : (0 : Fin (m + 1)) ∉ C)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) :
    ∀ k, k < p → coeff k (compU jtSeries L g y) = coeff k (uSer jtSeries L) := by
  have hy := y.2
  refine compU_low_eq h hS hp1 hpS hcut h0C (fun c hc h1 => ?_) (fun c hc => ?_)
  · have := hC c h1 hc
    rwa [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at this
  · have := hI c hc
    rwa [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at this

/-- **`fw'`: the turned read.**  The flags of the turned read at the positions `c` and `rev y + c`
are those of the board at `m - c` and `y - c`, rows and columns exchanged. -/
theorem compU_turn_low_eq {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S p : ℕ}
    (hS : (y : ℕ) = g + S) (hp1 : 1 ≤ p) (hpS : p ≤ S) (hcut : IsCut (antiT L) p)
    (hlast : Fin.rev (0 : Fin (m + 1)) ∉ I)
    (hC : ∀ c, 1 ≤ c → c < p → (m - c ∈ posSet I ↔ (y : ℕ) - c ∈ posSet I))
    (hI : ∀ c, c < p → (m - c ∈ posSet C ↔ (y : ℕ) - c ∈ posSet C)) :
    ∀ k, k < p →
      coeff k (compU jtSeries (antiT L) y.rev g.rev) = coeff k (uSer jtSeries (antiT L)) := by
  have hy := y.2
  have hg := g.2
  refine compU_low_eq_pos (compData_rev h) (S := S) (by simp only [Fin.val_rev]; omega) hp1 hpS
    hcut ?_ (fun c h1 hc => ?_) (fun c hc => ?_)
  · rw [Finset.mem_map_equiv]; simpa using hlast
  · simp only [Fin.val_rev]
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega)]
    have e : m - (m + 1 - (y + 1) + c) = y - c := by omega
    rw [e]; exact hC c h1 hc
  · simp only [Fin.val_rev]
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega)]
    have e : m - (m + 1 - (y + 1) + c) = y - c := by omega
    rw [e]; exact hI c hc

/-- **A `CellRead` of a component of a board, from the cuts and the flags of the first window.**
`W` is the product of the gauges of the two reads. -/
theorem cellRead_of_flags {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {p w : ℕ}
    (hy : (y : ℕ) = g + (p + w)) (hwp : w < p)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.rev (0 : Fin (m + 1)) ∉ I)
    (hcut : IsCut L p) (hcutT : IsCut (antiT L) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hCT : ∀ c, 1 ≤ c → c < p → (m - c ∈ posSet I ↔ (y : ℕ) - c ∈ posSet I))
    (hIT : ∀ c, c < p → (m - c ∈ posSet C ↔ (y : ℕ) - c ∈ posSet C)) :
    CellRead jtSeries L C I g y p w
      (jtSeries * uSer jtSeries L * uSer jtSeries (antiT L)) where
  inv := h.inv
  zero_not_col := h0C
  last_not_row := hlast
  H0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  comp := h
  hy := hy
  hwp := hwp
  fw := by
    intro k hk1 hk2
    have hU : constantCoeff (uSer jtSeries L) ≠ 0 := by
      rw [constantCoeff_uSer h.inv h0C]; exact one_ne_zero
    exact fw_of_agree (compU_low_eq_pos h hy (by omega) (by omega) hcut h0C hC hI)
      hk1 hk2 hU
  fw' := by
    intro k hk1 hk2
    have hU : constantCoeff (uSer jtSeries (antiT L)) ≠ 0 := by
      have hinv := h.inv.antiT
      rw [antiT_toep] at hinv
      rw [constantCoeff_uSer hinv (fun hm => hlast (by
        obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
        have : a = Fin.rev 0 := by rw [← hav]; simp [Fin.revPerm]
        rwa [this] at ha))]
      exact one_ne_zero
    exact fw_of_agree (compU_turn_low_eq h hy (by omega) (by omega) hcutT hlast hCT hIT)
      hk1 hk2 hU
  hW := fun k _ => rfl

section Profile

open SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

theorem mem_posSet_properCol {n : ℕ} (P : Profile n) {c : ℕ} (hc : c ≤ Prof.span P) :
    c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P := by
  rw [mem_posSet_iff (by omega)]
  exact (mem_image_col P _).trans (mem_profCols_iff P _).symm

theorem mem_posSet_properRow {n : ℕ} (P : Profile n) {c : ℕ} (hc : c ≤ Prof.span P) :
    c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P := by
  rw [mem_posSet_iff (by omega)]
  exact (mem_image_row P _).trans (mem_profRows_iff P _).symm

/-- **A `CellRead` of a positive component of the flags of a profile.**  The component `[g, y]`,
`y = g + p + w`, `w < p`, of the proper flags with the cuts of the proper board at `g` and `y + 1`,
the cut of the board and of the turned board at `p`, and the flags of the first `p` positions equal
to those of `g, …, g + p - 1` (columns from `1`) and of the last `p` positions equal to those of
`y, …, y - p + 1` (rows from `1`), rows and columns exchanged. -/
theorem cellRead_of_profile {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (c1 : IsCut (Prof.properPaddedInverse P) g) (c2 : IsCut (Prof.properPaddedInverse P) (y + 1))
    (hyd : y = g + (p + w)) (hwp : w < p)
    (hcut : IsCut (Prof.properPaddedInverse P) p)
    (hcutT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    CellRead jtSeries (Prof.properPaddedInverse P)
      (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      (⟨g, by omega⟩ : Fin (Prof.span P + 1)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)) p w
      (jtSeries * uSer jtSeries (Prof.properPaddedInverse P) *
        uSer jtSeries (antiT (Prof.properPaddedInverse P))) := by
  have h := compData_of_posComp P hgy hy hpc c1 c2
  refine cellRead_of_flags h (by simpa using hyd) hwp (Prof.properPadded_zero_notMem P)
    (by rw [Fin.rev_zero]; exact Prof.properPadded_last_notMem P) hcut hcutT
    (fun c h1 hc => ?_) (fun c hc => ?_) (fun c h1 hc => ?_) (fun c hc => ?_)
  · simp only
    rw [mem_posSet_properCol P (by omega), mem_posSet_properCol P (by omega)]
    exact hC c h1 hc
  · simp only
    rw [mem_posSet_properRow P (by omega), mem_posSet_properRow P (by omega)]
    exact hI c hc
  · simp only
    rw [mem_posSet_properRow P (by omega), mem_posSet_properRow P (by omega)]
    exact hCT c h1 hc
  · simp only
    rw [mem_posSet_properCol P (by omega), mem_posSet_properCol P (by omega)]
    exact hIT c hc

/-- **The proper board has the cut at `d` where the weak height of the proper flags vanishes.** -/
theorem isCut_of_hAt_zero {n : ℕ} (P : Profile n) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P)
    (h : hAt (profRows P, profCols P) d = 0) : IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 hd ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

/-- **`cellRead_of_profile` with the two outside cuts taken from the component.**  A positive
component `[g, y]` of the proper flags has `hAt = 0` at `g` and at `y + 1`, so the proper board has
the cuts there. -/
theorem cellRead_of_posComp {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p)
    (hcut : IsCut (Prof.properPaddedInverse P) p)
    (hcutT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    CellRead jtSeries (Prof.properPaddedInverse P)
      (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      (⟨g, by omega⟩ : Fin (Prof.span P + 1)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)) p w
      (jtSeries * uSer jtSeries (Prof.properPaddedInverse P) *
        uSer jtSeries (antiT (Prof.properPaddedInverse P))) := by
  have hg1 : 1 ≤ g := by
    have := cols_pos _ (posComp_a hpc).1
    omega
  have hc2 : IsCut (Prof.properPaddedInverse P) (y + 1) := by
    by_cases hys : y + 1 ≤ Prof.span P
    · exact isCut_of_hAt_zero P (by omega) hys hpc.2.2.2
    · intro k l hk hl
      unfold Operators.ext
      rw [dite_eq_right_iff]
      intro h
      omega
  exact cellRead_of_profile P hgy hy hpc (isCut_of_hAt_zero P hg1 (by omega) hpc.2.1) hc2 hyd hwp
    hcut hcutT hC hI hCT hIT

end Profile

end SkewRestorationClock.Cell
