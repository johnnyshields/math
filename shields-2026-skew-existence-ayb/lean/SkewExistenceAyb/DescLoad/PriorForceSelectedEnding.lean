/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTwoLevelHead
import SkewExistenceAyb.ClosingColumn.Order

/-! # Terminal pair of the actual consecutive measured chain

A consecutive pair is not automatically the entire force-functional. The later
selected row is at the column only when its actual step divides the column, and
further earlier rows contribute whenever the interval has more than two levels. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn
open PowerSeries (coeff)

/-- Select the terminal two rows of the genuine strict consecutive chain. The
last row equals the physical column exactly at the zero-remainder step. If more
levels are present, an actual earlier nonzero row remains in the force-functional. -/
theorem terminal_pair_of_consecutive_chain (D : ColumnData) (c : ℕ → HField) {j k : ℕ}
    (jk : j < k)
    (rows : activeRows D.c c = (Icc j k).image (fun i => D.site (D.t i)))
    (anti : StrictAntiOn (fun i => D.site (D.t i)) (Set.Icc j k)) :
    let a := D.site (D.t (j + 1))
    let b := D.site (D.t j)
    0 < a ∧ a < b ∧ b ≤ D.c ∧ c a ≠ 0 ∧ c b ≠ 0 ∧
    (b = D.c ↔ D.t j ∣ D.c) ∧
    (∀ y, a < y → y < b → c y = 0) ∧
    (k = j + 1 ∨ ∃ y, 0 < y ∧ y < a ∧ c y ≠ 0) := by
  let f : ℕ → ℕ := fun i => D.site (D.t i)
  have mem (i : ℕ) (hi : i ∈ Icc j k) : f i ∈ activeRows D.c c := by
    rw [rows]
    exact mem_image.2 ⟨i, hi, rfl⟩
  have jmem : j ∈ Icc j k := mem_Icc.2 ⟨le_rfl, by omega⟩
  have j1mem : j + 1 ∈ Icc j k := mem_Icc.2 ⟨by omega, by omega⟩
  have hb := mem_activeRows.1 (mem j jmem)
  have ha := mem_activeRows.1 (mem (j + 1) j1mem)
  have lt : f (j + 1) < f j := anti (by simpa using jmem) (by simpa using j1mem) (by omega)
  change 0 < f (j + 1) ∧ f (j + 1) < f j ∧ f j ≤ D.c ∧
    c (f (j + 1)) ≠ 0 ∧ c (f j) ≠ 0 ∧ _
  refine ⟨ha.1.1, lt, hb.1.2, ha.2, hb.2, ?_, ?_, ?_⟩
  · change D.c - D.c % D.t j = D.c ↔ D.t j ∣ D.c
    have remle := Nat.mod_le D.c (D.t j)
    constructor
    · intro e
      apply Nat.dvd_of_mod_eq_zero
      omega
    · intro dvd
      rw [Nat.mod_eq_zero_of_dvd dvd, Nat.sub_zero]
  · intro y ay yb
    change f (j + 1) < y at ay
    change y < f j at yb
    by_contra nonzero
    have ym : y ∈ activeRows D.c c := mem_activeRows.2 ⟨⟨by omega, by omega⟩, nonzero⟩
    rw [rows] at ym
    obtain ⟨i, hi, eq⟩ := mem_image.1 ym
    have ib := mem_Icc.1 hi
    by_cases ie : i = j
    · subst i
      change f j = y at eq
      omega
    · have ij : j + 1 ≤ i := by omega
      by_cases ie' : i = j + 1
      · subst i
        change f (j + 1) = y at eq
        omega
      · have hanti : f i < f (j + 1) :=
          anti (by simpa using j1mem) (by simpa using hi) (by omega)
        change f i = y at eq
        omega
  · by_cases two : k = j + 1
    · exact Or.inl two
    · have j2mem : j + 2 ∈ Icc j k := mem_Icc.2 ⟨by omega, by omega⟩
      have h := mem_activeRows.1 (mem (j + 2) j2mem)
      have lower : f (j + 2) < f (j + 1) :=
        anti (by simpa using j1mem) (by simpa using j2mem) (by omega)
      exact Or.inr ⟨f (j + 2), h.1.1, lower, h.2⟩

/-- A selected zero-remainder source necessarily has base period dividing the
column; at the base source this condition is also sufficient. -/
theorem terminal_selection_base_obstruction (D : ColumnData) {j : ℕ}
    (hj : j ≤ D.k + 1) :
    (D.t j ∣ D.c → D.d ∣ D.c) ∧ (D.t 0 ∣ D.c ↔ D.d ∣ D.c) := by
  constructor
  · exact fun selected => (D.d_dvd_t hj).trans selected
  · rw [D.t_zero]

/-- In the exactly-two-level branch, a zero remainder selects `b=col`. With the
separately supplied zero row and quiet interval to the first post, this is the full
measured support required by the two-level producer. -/
theorem selected_two_level_physical_support {A : Diagram} {N G C n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (D : ColumnData) (col : Fin (C + 1))
    {j : ℕ} (column : D.c = col.val)
    (rows : activeRows D.c (columnDifference hA hN G C col) =
      (Icc j (j + 1)).image (fun i => D.site (D.t i)))
    (anti : StrictAntiOn (fun i => D.site (D.t i)) (Set.Icc j (j + 1)))
    (selected : D.t j ∣ D.c)
    (zeroAt0 : columnDifference hA hN G C col 0 = 0)
    (quiet : ∀ y, col.val < y → y < col.val + n →
      columnDifference hA hN G C col y = 0) :
    let a := D.site (D.t (j + 1))
    a < col.val ∧
    kernelEntry hA hN (G + a) (G + col.val) ≠ kernelEntry hA hN a col.val ∧
    kernelEntry hA hN (G + col.val) (G + col.val) ≠ kernelEntry hA hN col.val col.val ∧
    (∀ y < col.val + n, y ≠ a → y ≠ col.val →
      columnDifference hA hN G C col y = 0) := by
  let f : ℕ → ℕ := fun i => D.site (D.t i)
  have pair := terminal_pair_of_consecutive_chain D (columnDifference hA hN G C col)
    (j := j) (k := j + 1) (by omega) rows anti
  change 0 < f (j + 1) ∧ f (j + 1) < f j ∧ f j ≤ D.c ∧
    columnDifference hA hN G C col (f (j + 1)) ≠ 0 ∧
    columnDifference hA hN G C col (f j) ≠ 0 ∧
    (f j = D.c ↔ D.t j ∣ D.c) ∧ _ at pair
  have b : f j = col.val := (pair.2.2.2.2.2.1.2 selected).trans column
  have ac : f (j + 1) < col.val := by rw [← b]; exact pair.2.1
  have activeA := pair.2.2.2.1
  have activeC : columnDifference hA hN G C col col.val ≠ 0 := by
    rw [← b]
    exact pair.2.2.2.2.1
  have ka : kernelEntry hA hN (G + f (j + 1)) (G + col.val) ≠
      kernelEntry hA hN (f (j + 1)) col.val := by
    have e := consecutive_fitted_address (G := G) hA hN col (y := f (j + 1)) (by omega)
    rw [e, sub_ne_zero] at activeA
    exact activeA
  have kc : kernelEntry hA hN (G + col.val) (G + col.val) ≠
      kernelEntry hA hN col.val col.val := by
    have e := consecutive_fitted_address (G := G) hA hN col (y := col.val) le_rfl
    rw [e, sub_ne_zero] at activeC
    exact activeC
  change f (j + 1) < col.val ∧ _ ∧ _ ∧ _
  refine ⟨ac, ka, kc, ?_⟩
  intro y hy ya yc
  by_cases y0 : y = 0
  · simpa [y0] using zeroAt0
  by_cases hhigh : col.val < y
  · exact quiet y hhigh hy
  by_contra nz
  have ym : y ∈ activeRows D.c (columnDifference hA hN G C col) :=
    mem_activeRows.2 ⟨⟨by omega, by omega⟩, nz⟩
  rw [rows] at ym
  obtain ⟨i, hi, e⟩ := mem_image.1 ym
  have hi' := mem_Icc.1 hi
  have cases : i = j ∨ i = j + 1 := by omega
  rcases cases with ij | ij
  · rw [ij] at e
    change f j = y at e
    omega
  · rw [ij] at e
    change f (j + 1) = y at e
    exact ya e.symm

/-- The selected physical terminal chain produces the actual two-level ending on the
fitted longer head, after truncation at the real column cut. No older level is discarded:
the active interval is required to have exactly these two levels. -/
theorem terminal_chain_produces_ending {A : Diagram} {N G C n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (D : ColumnData) (col : Fin (C + 1))
    {j : ℕ} (column : D.c = col.val) (n0 : 0 < n)
    (rows : activeRows D.c (columnDifference hA hN G C col) =
      (Icc j (j + 1)).image (fun i => D.site (D.t i)))
    (anti : StrictAntiOn (fun i => D.site (D.t i)) (Set.Icc j (j + 1)))
    (selected : D.t j ∣ D.c)
    (zeroAt0 : columnDifference hA hN G C col 0 = 0)
    (quiet : ∀ y, col.val < y → y < col.val + n →
      columnDifference hA hN G C col y = 0)
    (room : col.val - D.site (D.t (j + 1)) < D.site (D.t (j + 1)))
    (headCap : CutGap A G col.val) (initialCap : IsCut A col.val)
    (visible : ∀ i l : Fin (col.val + 1), i ≤ l → i ≠ 0 → l ≠ Fin.last col.val →
      kernelEntry hA hN (G + i.val) (G + l.val) = kernelEntry hA hN i.val l.val) :
    let R := col.val - D.site (D.t (j + 1))
    Nonempty (Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) := by
  obtain ⟨ac, activeA, _, support⟩ :=
    selected_two_level_physical_support hA hN D col column rows anti selected zeroAt0 quiet
  have active : columnDifference hA hN G C col (D.site (D.t (j + 1))) ≠ 0 := by
    rw [consecutive_fitted_address (G := G) hA hN col (by omega)]
    exact sub_ne_zero.mpr activeA
  exact two_level_ending_of_selected_rows hA hN col ac room headCap initialCap visible active
    (fun y hy => support y (by omega) (by omega) (by omega))
    (fun y _ yc ya yc' => support y (by omega) ya yc')

end SkewExistenceAyb.DescLoad
