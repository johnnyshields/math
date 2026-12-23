/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadRowsUnits

/-!
# Single-cell interior components and the diagonal heights

For a connected skew diagram `D` whose interior components are all single cells, no two interior
cells share an edge, the diagonals have at most two cells, and no two consecutive diagonals have
two cells.  These are the geometric facts behind the coarse-bit pattern of a source whose
interior is a set of cells (`a27geometry:free-grid`).
-/

namespace SkewRestorationBash

open CornerGluing

attribute [local instance 10] Classical.propDecidable

/-- With single-cell interior components, no two interior cells are adjacent. -/
theorem no_adjacent_interior {D : Finset (ℤ × ℤ)}
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) {x y : ℤ × ℤ}
    (hx : x ∈ diagramInterior D) (hy : y ∈ diagramInterior D) (hadj : CellAdj x y) : False := by
  have hC : (diagramInterior D).filter (fun z => DiagReach (diagramInterior D) x z) ∈
      edgeComponents (diagramInterior D) := mem_edgeComponents.mpr ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcells _ hC)
  have hxC : x ∈ (diagramInterior D).filter (fun z => DiagReach (diagramInterior D) x z) :=
    Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
  have hyC : y ∈ (diagramInterior D).filter (fun z => DiagReach (diagramInterior D) x z) :=
    Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.single ⟨hx, hy, hadj⟩⟩
  rw [ha, Finset.mem_singleton] at hxC hyC
  have hxy : x = y := hxC.trans hyC.symm
  subst hxy
  unfold CellAdj at hadj
  simp at hadj

theorem mem_diagramInterior_pair {D : Finset (ℤ × ℤ)} {i j : ℤ} :
    (i, j) ∈ diagramInterior D ↔ (i, j) ∈ D ∧ (i + 1, j + 1) ∈ D := by
  unfold diagramInterior
  rw [Finset.mem_filter]
  rfl

/-- No two interior cells on one diagonal are consecutive. -/
theorem no_consecutive_interior {D : Finset (ℤ × ℤ)} (hs : IsSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) {i j : ℤ}
    (hx : (i, j) ∈ diagramInterior D) (hy : (i + 1, j + 1) ∈ diagramInterior D) : False := by
  obtain ⟨hx1, hx2⟩ := mem_diagramInterior_pair.mp hx
  obtain ⟨hy1, hy2⟩ := mem_diagramInterior_pair.mp hy
  have h1 : (i, j + 1) ∈ D :=
    hs.mem hx1 hx2 (a := i) (b := j) (c := i + 1) (d := j + 1) (by omega) (by omega)
      (le_refl _) (by omega) (by omega) (le_refl _)
  have h2 : (i + 1, j + 2) ∈ D :=
    hs.mem hx2 hy2 (a := i + 1) (b := j + 1) (c := i + 1 + 1) (d := j + 1 + 1) (by omega)
      (by omega) (le_refl _) (by omega) (by omega) (le_refl _) |> fun h => by
        simpa [show j + 1 + 1 = j + 2 by ring] using h
  have h3 : (i, j + 1) ∈ diagramInterior D :=
    mem_diagramInterior_pair.mpr ⟨h1, by simpa [show j + 1 + 1 = j + 2 by ring] using h2⟩
  exact no_adjacent_interior hcells hx h3 (by rw [cellAdj_iff]; left; exact ⟨rfl, Or.inr rfl⟩)

/-- The cells of a diagonal of a connected skew diagram fill the rows between its extremes. -/
theorem diag_full {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D) {k : ℤ} (hk : k ∈ contents D)
    {i : ℤ} (h1 : diagLo D k ≤ i) (h2 : i ≤ diagHi D k) : (i, i + k) ∈ D := by
  have hshape := hasDiagonalShape_of_isConnectedSkew hD
  have a := diagLo_mem hk
  have b := diagHi_mem hk
  have := hshape.2.2.1 _ a _ b (by simp [content]) i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  simpa [content] using this

/-- A diagonal with two distinct extreme rows is nonempty. -/
theorem mem_contents_of_height {D : Finset (ℤ × ℤ)} {k : ℤ} (h : diagHi D k - diagLo D k ≠ 0) :
    k ∈ contents D := by
  by_contra hk
  apply h
  have : diagRows D k = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    exact hk (mem_contents_iff.mpr ⟨i, mem_diagRows.mp hi⟩)
  simp [diagLo, diagHi, this]

/-- Single-cell interior components force diagonals of at most two cells. -/
theorem height_le_two {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) (k : ℤ) :
    diagHi D k - diagLo D k ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hk : k ∈ contents D := mem_contents_of_height (by omega)
  have hl := diagLo_le_diagHi hk
  have e0 : (diagLo D k, diagLo D k + k) ∈ D := diag_full hD hk (le_refl _) (by omega)
  have e1 : (diagLo D k + 1, diagLo D k + 1 + k) ∈ D := diag_full hD hk (by omega) (by omega)
  have e2 : (diagLo D k + 2, diagLo D k + 2 + k) ∈ D := diag_full hD hk (by omega) (by omega)
  have i0 : (diagLo D k, diagLo D k + k) ∈ diagramInterior D :=
    mem_diagramInterior_pair.mpr ⟨e0, by simpa [add_assoc, add_comm, add_left_comm] using e1⟩
  have i1 : (diagLo D k + 1, diagLo D k + 1 + k) ∈ diagramInterior D :=
    mem_diagramInterior_pair.mpr ⟨e1, by
      simpa [add_assoc, add_comm, add_left_comm, one_add_one_eq_two] using e2⟩
  exact no_consecutive_interior hD.1 hcells i0 (by
    simpa [add_assoc, add_comm, add_left_comm] using i1)

/-- Single-cell interior components forbid two consecutive diagonals of two cells. -/
theorem not_two_consecutive {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) (k : ℤ)
    (h0 : diagHi D k - diagLo D k = 1) (h1 : diagHi D (k + 1) - diagLo D (k + 1) = 1) : False := by
  have hk : k ∈ contents D := mem_contents_of_height (by omega)
  have hk1 : k + 1 ∈ contents D := mem_contents_of_height (by omega)
  have hshape := hasDiagonalShape_of_isConnectedSkew hD
  have hbit := (hshape.2.2.2.1 (k + 1) hk1 (by simpa using hk)).1
  simp only [bitA, Finset.mem_insert, Finset.mem_singleton,
    show k + 1 - 1 = k by ring] at hbit
  have x0 : (diagLo D k, diagLo D k + k) ∈ D := diag_full hD hk (le_refl _) (by omega)
  have x1 : (diagLo D k + 1, diagLo D k + 1 + k) ∈ D := diag_full hD hk (by omega) (by omega)
  have ix : (diagLo D k, diagLo D k + k) ∈ diagramInterior D :=
    mem_diagramInterior_pair.mpr ⟨x0, by simpa [add_assoc, add_comm, add_left_comm] using x1⟩
  have z0 : (diagLo D (k + 1), diagLo D (k + 1) + (k + 1)) ∈ D :=
    diag_full hD hk1 (le_refl _) (by omega)
  have z1 : (diagLo D (k + 1) + 1, diagLo D (k + 1) + 1 + (k + 1)) ∈ D :=
    diag_full hD hk1 (by omega) (by omega)
  have iz : (diagLo D (k + 1), diagLo D (k + 1) + (k + 1)) ∈ diagramInterior D :=
    mem_diagramInterior_pair.mpr ⟨z0, by
      simpa [add_assoc, add_comm, add_left_comm] using z1⟩
  rcases hbit with e | e
  · have hlo : diagLo D (k + 1) = diagLo D k := by omega
    apply no_adjacent_interior hcells ix iz
    rw [cellAdj_iff, hlo]
    left
    exact ⟨rfl, Or.inr (by ring)⟩
  · have hlo : diagLo D (k + 1) = diagLo D k - 1 := by omega
    apply no_adjacent_interior hcells ix iz
    rw [cellAdj_iff, hlo]
    right
    refine ⟨by ring, Or.inl (by ring)⟩

/-- The difference of the two coarse words is the drop of the diagonal extent. -/
theorem word_diff_eq_extent_drop {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D) {j : ℤ}
    (h1 : 1 ≤ j) (h2 : j < (CornerGluing.span D : ℤ)) :
    SkewGluing.Xw D j - SkewGluing.Yw D j =
      (diagHi D (minContent D + j - 1) - diagLo D (minContent D + j - 1)) -
        (diagHi D (minContent D + j) - diagLo D (minContent D + j)) := by
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  rw [SkewGluing.Xw_of_mem h1 (by omega), SkewGluing.Yw_of_mem h1 (by omega)]
  change bitB D (minContent D + j) - bitA D (minContent D + j) = _
  simp only [bitA, bitB]
  ring

/-- The extent of a diagonal is `0` or `1` for single-cell interior components, and an extent of
`1` has contents on both sides. -/
theorem extent_facts {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) (k : ℤ) :
    0 ≤ diagHi D k - diagLo D k ∧ diagHi D k - diagLo D k ≤ 1 ∧
      (diagHi D k - diagLo D k = 1 →
        minContent D < k ∧ k < maxContent D) := by
  have hshape := hasDiagonalShape_of_isConnectedSkew hD
  have hle := height_le_two hD hcells k
  by_cases hk : k ∈ contents D
  · have h0 := diagLo_le_diagHi hk
    refine ⟨by omega, hle, fun h => ?_⟩
    by_contra hnot
    have hc := hshape.contents_eq
    have hmem : k ∈ Finset.Icc (minContent D) (maxContent D) := by rw [← hc]; exact hk
    rw [Finset.mem_Icc] at hmem
    have hend : k - 1 ∉ contents D ∨ k + 1 ∉ contents D := by
      rw [hc]
      simp only [Finset.mem_Icc, not_and_or, not_le]
      omega
    have := hshape.2.2.2.2 k hk hend
    omega
  · have : diagHi D k - diagLo D k = 0 := by
      by_contra hne
      exact hk (mem_contents_of_height hne)
    omega

/-- A connected skew source whose interior components are all single cells has the coarse-bit
pattern of cells and free grids. -/
theorem cellBitPattern_of_single_cells {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    CellBitPattern (CornerGluing.span D - 1) (coarseX D) (coarseY D) := by
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  have hsp := span_eq_of_isConnectedSkew hD
  have hpos : 1 ≤ CornerGluing.span D := by
    have := SkewGluing.span_pos hD
    omega
  -- integer-level bits and differences
  have bitX : ∀ j : ℕ, 1 ≤ j → j ≤ CornerGluing.span D - 1 →
      SkewGluing.Xw D (j : ℤ) = 0 ∨ SkewGluing.Xw D (j : ℤ) = 1 := fun j h1 h2 =>
    SkewGluing.Xw_bit hD (by omega) (by omega)
  have bitY : ∀ j : ℕ, 1 ≤ j → j ≤ CornerGluing.span D - 1 →
      SkewGluing.Yw D (j : ℤ) = 0 ∨ SkewGluing.Yw D (j : ℤ) = 1 := fun j h1 h2 =>
    SkewGluing.Yw_bit hD (by omega) (by omega)
  have diff : ∀ j : ℕ, 1 ≤ j → j ≤ CornerGluing.span D - 1 →
      SkewGluing.Xw D (j : ℤ) - SkewGluing.Yw D (j : ℤ) =
        (diagHi D (minContent D + j - 1) - diagLo D (minContent D + j - 1)) -
          (diagHi D (minContent D + j) - diagLo D (minContent D + j)) := fun j h1 h2 =>
    word_diff_eq_extent_drop hD (by omega) (by omega)
  constructor
  · intro j h1 h2
    unfold coarseX coarseY
    rcases bitX j h1 h2 with a | a <;> rcases bitY j h1 h2 with b | b <;> rw [a, b] <;> simp
  · intro j h1 h2
    unfold coarseX coarseY
    have dj := diff j h1 h2
    obtain ⟨a0, a1, a2⟩ := extent_facts hD hcells (minContent D + j - 1)
    obtain ⟨b0, b1, b2⟩ := extent_facts hD hcells (minContent D + j)
    rcases bitX j h1 h2 with a | a <;> rcases bitY j h1 h2 with b | b
    · left; rw [a, b]
    · -- (0, 1): a cell starts
      right; left
      rw [a, b] at dj
      have hk : diagHi D (minContent D + j) - diagLo D (minContent D + j) = 1 := by omega
      have hk' := b2 hk
      have hj1 : j + 1 ≤ CornerGluing.span D - 1 := by omega
      have dj1 := diff (j + 1) (by omega) hj1
      obtain ⟨c0, c1, c2⟩ := extent_facts hD hcells (minContent D + ((j + 1 : ℕ) : ℤ))
      have hnext : diagHi D (minContent D + ((j + 1 : ℕ) : ℤ)) -
          diagLo D (minContent D + ((j + 1 : ℕ) : ℤ)) = 0 := by
        by_contra hne
        have hone : diagHi D (minContent D + ((j + 1 : ℕ) : ℤ)) -
            diagLo D (minContent D + ((j + 1 : ℕ) : ℤ)) = 1 := by omega
        exact not_two_consecutive hD hcells (minContent D + j) hk (by
          have e : minContent D + j + 1 = minContent D + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [e]; exact hone)
      have hcast : minContent D + ((j + 1 : ℕ) : ℤ) - 1 = minContent D + j := by push_cast; ring
      rw [hcast] at dj1
      have key : SkewGluing.Xw D ((j + 1 : ℕ) : ℤ) - SkewGluing.Yw D ((j + 1 : ℕ) : ℤ) = 1 := by
        rw [dj1, hk, hnext]; ring
      have hxy : SkewGluing.Xw D ((j + 1 : ℕ) : ℤ) = 1 ∧ SkewGluing.Yw D ((j + 1 : ℕ) : ℤ) = 0 := by
        rcases bitX (j + 1) (by omega) hj1 with c | c <;>
          rcases bitY (j + 1) (by omega) hj1 with d | d <;> omega
      refine ⟨by rw [a]; rfl, by rw [b]; rfl, hj1, by rw [hxy.1]; rfl, by rw [hxy.2]; rfl⟩
    · -- (1, 0): the second grid of a cell
      right; right
      rw [a, b] at dj
      have hk : diagHi D (minContent D + j - 1) - diagLo D (minContent D + j - 1) = 1 := by omega
      have hk' := a2 hk
      have hj2 : 2 ≤ j := by omega
      have dj0 := diff (j - 1) (by omega) (by omega)
      obtain ⟨c0, c1, c2⟩ := extent_facts hD hcells (minContent D + ((j - 1 : ℕ) : ℤ) - 1)
      have hprev : diagHi D (minContent D + ((j - 1 : ℕ) : ℤ) - 1) -
          diagLo D (minContent D + ((j - 1 : ℕ) : ℤ) - 1) = 0 := by
        by_contra hne
        have hone : diagHi D (minContent D + ((j - 1 : ℕ) : ℤ) - 1) -
            diagLo D (minContent D + ((j - 1 : ℕ) : ℤ) - 1) = 1 := by omega
        have e : minContent D + ((j - 1 : ℕ) : ℤ) - 1 + 1 = minContent D + j - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
        exact not_two_consecutive hD hcells (minContent D + ((j - 1 : ℕ) : ℤ) - 1) hone (by
          rw [e]; exact hk)
      have hcast : minContent D + ((j - 1 : ℕ) : ℤ) = minContent D + j - 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
      rw [hcast] at dj0 hprev
      have key : SkewGluing.Xw D ((j - 1 : ℕ) : ℤ) - SkewGluing.Yw D ((j - 1 : ℕ) : ℤ) = -1 := by
        rw [dj0, hprev, hk]; ring
      have hxy : SkewGluing.Xw D ((j - 1 : ℕ) : ℤ) = 0 ∧ SkewGluing.Yw D ((j - 1 : ℕ) : ℤ) = 1 := by
        rcases bitX (j - 1) (by omega) (by omega) with c | c <;>
          rcases bitY (j - 1) (by omega) (by omega) with d | d <;> omega
      refine ⟨by rw [a]; rfl, by rw [b]; rfl, hj2, by rw [hxy.1]; rfl, by rw [hxy.2]; rfl⟩
    · left; rw [a, b]

/-- The grids with bits `(0, 1)` are exactly the contents `min + j` whose diagonal has two
cells. -/
theorem zero_one_iff_extent {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ CornerGluing.span D - 1) :
    (coarseX D j = 0 ∧ coarseY D j = 1) ↔
      diagHi D (minContent D + j) - diagLo D (minContent D + j) = 1 := by
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  have dj := word_diff_eq_extent_drop hD (j := (j : ℤ)) (by omega) (by omega)
  obtain ⟨a0, a1, a2⟩ := extent_facts hD hcells (minContent D + j - 1)
  obtain ⟨b0, b1, b2⟩ := extent_facts hD hcells (minContent D + j)
  have bx := SkewGluing.Xw_bit hD (k := (j : ℤ)) (by omega) (by omega)
  have by' := SkewGluing.Yw_bit hD (k := (j : ℤ)) (by omega) (by omega)
  unfold coarseX coarseY
  constructor
  · rintro ⟨hx, hy⟩
    omega
  · intro hk
    have hprev : diagHi D (minContent D + j - 1) - diagLo D (minContent D + j - 1) = 0 := by
      by_contra hne
      have hone : diagHi D (minContent D + j - 1) - diagLo D (minContent D + j - 1) = 1 := by
        omega
      exact not_two_consecutive hD hcells (minContent D + j - 1) hone (by
        rw [show minContent D + j - 1 + 1 = minContent D + j by ring]; exact hk)
    omega

/-- The interior cells of a source with single-cell components are in bijection with the grids
carrying the cell bits `(0, 1)`. -/
theorem card_interior_eq_cell_grids {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    (diagramInterior D).card =
      ((Finset.Icc 1 (CornerGluing.span D - 1)).filter
        fun j => coarseX D j = 0 ∧ coarseY D j = 1).card := by
  have hsp := span_eq_of_isConnectedSkew hD
  have cellfacts : ∀ i j : ℤ, (i, j) ∈ diagramInterior D →
      diagLo D (j - i) = i ∧ diagHi D (j - i) = i + 1 := by
    intro i j hx
    obtain ⟨hx1, hx2⟩ := mem_diagramInterior_pair.mp hx
    have h1 := diagLo_le (k := j - i) hx1 rfl
    have h2 := le_diagHi (k := j - i) hx2 (by ring)
    have h3 := height_le_two hD hcells (j - i)
    omega
  apply Finset.card_bij (fun x _ => (content x - minContent D).toNat)
  · intro x hx
    obtain ⟨i, j⟩ := x
    obtain ⟨hlo, hhi⟩ := cellfacts i j hx
    have hk : diagHi D (j - i) - diagLo D (j - i) = 1 := by omega
    obtain ⟨-, -, hbd⟩ := extent_facts hD hcells (j - i)
    obtain ⟨hmin, hmax⟩ := hbd hk
    have hcont : content (i, j) = j - i := rfl
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpos : 1 ≤ ((content (i, j) - minContent D).toNat) := by omega
    have hle : (content (i, j) - minContent D).toNat ≤ CornerGluing.span D - 1 := by omega
    refine ⟨⟨hpos, hle⟩, ?_⟩
    rw [zero_one_iff_extent hD hcells hpos hle]
    have : minContent D + ((content (i, j) - minContent D).toNat : ℤ) = j - i := by
      rw [hcont]; omega
    rw [this]; exact hk
  · intro x hx y hy hxy
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    obtain ⟨hlo, hhi⟩ := cellfacts i j hx
    obtain ⟨hlo', hhi'⟩ := cellfacts i' j' hy
    obtain ⟨-, -, hbd⟩ := extent_facts hD hcells (j - i)
    obtain ⟨hmin, hmax⟩ := hbd (by omega)
    obtain ⟨-, -, hbd'⟩ := extent_facts hD hcells (j' - i')
    obtain ⟨hmin', hmax'⟩ := hbd' (by omega)
    have hc : j - i = j' - i' := by
      simp only [content] at hxy
      omega
    rw [hc] at hlo
    have hi : i = i' := by omega
    have hj : j = j' := by omega
    rw [hi, hj]
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    obtain ⟨⟨h1, h2⟩, hbit⟩ := hg
    have hk := (zero_one_iff_extent hD hcells h1 h2).mp hbit
    have hkm : minContent D + (g : ℤ) ∈ contents D := mem_contents_of_height (by omega)
    have e0 : (diagLo D (minContent D + g), diagLo D (minContent D + g) + (minContent D + g)) ∈ D :=
      diag_full hD hkm (le_refl _) (by omega)
    have e1 : (diagLo D (minContent D + g) + 1,
        diagLo D (minContent D + g) + 1 + (minContent D + g)) ∈ D :=
      diag_full hD hkm (by omega) (by omega)
    have hI : (diagLo D (minContent D + g), diagLo D (minContent D + g) + (minContent D + g)) ∈
        diagramInterior D :=
      mem_diagramInterior_pair.mpr ⟨e0, by simpa [add_assoc, add_comm, add_left_comm] using e1⟩
    refine ⟨_, hI, ?_⟩
    simp only [content]
    omega

/-- `ρ(D) = r + u + 1` with `r` the number of interior components and `u` the number of grids
with both coarse bits one, for a connected skew source whose interior components are all single
cells (`a27geometry:free-grid`). -/
theorem rows_eq_components_add_units {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) :
    ((D.image Prod.fst).card : ℤ) =
      1 + ((edgeComponents (diagramInterior D)).card : ℤ) +
        (((Finset.Icc 1 (CornerGluing.span D - 1)).filter
          fun j => coarseX D j = 1 ∧ coarseY D j = 1).card : ℤ) := by
  have h := rows_eq_cells_add_units hD (cellBitPattern_of_single_cells hD hcells)
  have hcard : (diagramInterior D).card = (edgeComponents (diagramInterior D)).card := by
    rw [card_eq_sum_edgeComponents (D := diagramInterior D)]
    rw [Finset.card_eq_sum_ones (edgeComponents (diagramInterior D))]
    exact Finset.sum_congr rfl hcells
  rw [← card_interior_eq_cell_grids hD hcells, hcard] at h
  exact h
