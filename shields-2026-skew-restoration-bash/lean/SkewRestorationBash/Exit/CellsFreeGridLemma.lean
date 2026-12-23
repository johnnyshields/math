/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCellGeometry
import SkewRestorationBash.Exit.CellsPlacedSource
import SkewRestorationBash.Exit.CellsPlacedChild
import SkewRestorationBash.CentralSourceVacancy
import SkewRestorationBash.Exit.CellsZeroRunExit
import SkewRestorationBash.Exit.CellsSourceBits
import SkewRestorationBash.Exit.CellsFreeHeadWords
import SkewRestorationBash.Exit.OneTailPlacedBlock
import SkewRestorationBash.Exit.PackedInstance

/-!
# The free-grid lemma (`a27geometry:free-grid`)

For the pure-cell setting (a legal mark `η`, an outer `C` of span `M` with discrete nonempty interior
of `r` coarse cells, a connected mate `H` with the source's whole) a grid `j` is free when no high child
starts at the grid `(j - 1) p` or at `j p`.  `free_grid_lemma` proves, in one statement, the five clauses
of the lemma:

* the number of free grids of the source and of the mate is `M - 1 - 2 r`;
* at every free grid of the source the two complete coarse bits agree and are `0` or `1`;
* with `u` the number of free grids with bit one, `ρ(C) = r + u + 1`;
* `e_H(j) + e_H(M - j) = e_F(j) + e_F(M - j)` for `1 ≤ j < M`;
* if the free grids of the source are invariant under `j ↦ M - j`, the free grids of the mate are
  literally the same.

The source's starts are the coarse cells (`source_start_iff_bits01`); the mate's count and the last
clause follow from the mirror count of starts (`gridStart_mirror`) and the reflection of starts under
the half-turn (`gridStart_rotate`).  `pureCellSetting_instance` inhabits the setting with no free grid; `free_grid_instance2` evaluates the
clauses on an outer with free grids `1, 2, 5, 6`, one with bit one and three with bit zero, a source free
set invariant under `j ↦ 7 - j`, and the half-turn as mate.
-/
namespace SkewRestorationBash

section CG

open CornerGluing

attribute [local instance 10] Classical.propDecidable

/-- The grids with coarse bits `(0, 1)` are those whose content carries an interior cell. -/
theorem bits01_iff_cell {D : Finset (ℤ × ℤ)} (hD : IsConnectedSkew D)
    (hcells : ∀ C ∈ edgeComponents (diagramInterior D), C.card = 1) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ CornerGluing.span D - 1) :
    (coarseX D j = 0 ∧ coarseY D j = 1) ↔
      ∃ x ∈ diagramInterior D, content x = minContent D + j := by
  have hsp := span_eq_of_isConnectedSkew hD
  have cellfacts : ∀ i j : ℤ, (i, j) ∈ diagramInterior D →
      diagLo D (j - i) = i ∧ diagHi D (j - i) = i + 1 := by
    intro i j hx
    obtain ⟨hx1, hx2⟩ := mem_diagramInterior_pair.mp hx
    have h1 := diagLo_le (k := j - i) hx1 rfl
    have h2 := le_diagHi (k := j - i) hx2 (by ring)
    have h3 := height_le_two hD hcells (j - i)
    omega
  constructor
  · intro hbit
    have hk := (zero_one_iff_extent hD hcells h1 h2).mp hbit
    have hkm : minContent D + (j : ℤ) ∈ contents D := mem_contents_of_height (by omega)
    have e0 : (diagLo D (minContent D + j), diagLo D (minContent D + j) + (minContent D + j)) ∈ D :=
      diag_full hD hkm (le_refl _) (by omega)
    have e1 : (diagLo D (minContent D + j) + 1,
        diagLo D (minContent D + j) + 1 + (minContent D + j)) ∈ D :=
      diag_full hD hkm (by omega) (by omega)
    have hI : (diagLo D (minContent D + j), diagLo D (minContent D + j) + (minContent D + j)) ∈
        diagramInterior D :=
      mem_diagramInterior_pair.mpr ⟨e0, by simpa [add_assoc, add_comm, add_left_comm] using e1⟩
    refine ⟨_, hI, ?_⟩
    simp only [content]
    omega
  · rintro ⟨⟨i, j'⟩, hx, hc⟩
    obtain ⟨hlo, hhi⟩ := cellfacts i j' hx
    have hcont : content (i, j') = j' - i := rfl
    rw [zero_one_iff_extent hD hcells h1 h2]
    have : minContent D + (j : ℤ) = j' - i := by rw [← hcont]; exact hc.symm
    rw [this]
    omega

end CG

open SkewGluing SkewAreaInduction in
/-- **A placed high child of the source at the grid `k` is a coarse cell there.**  For `1 ≤ k < M`,
the source `η.compose C` has a placed positive component on `[k p, k p + p + w]` exactly when the coarse
bits of `C` at `k` are `(0, 1)`. -/
theorem source_start_iff_bits01 {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ span C - 1) :
    PlacedPositiveComponent (chartBeta (η.compose C)) (k * η.period.toNat)
        (k * η.period.toNat + (η.period.toNat + η.width)) ↔
      (coarseX C k = 0 ∧ coarseY C k = 1) := by
  have hcells : ∀ K ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), K.card = 1 :=
    (hasDiscreteInterior_iff_singleton_components C).mp hd
  have hF := hη.isConnectedSkew_compose hC
  rw [bits01_iff_cell hC hcells h1 h2]
  constructor
  · intro hP
    obtain ⟨Y, hY, hYs, hYm⟩ := cells_placed_component hF hP
    have hhigh : η.period.toNat ≤ span Y := by rw [hYs]; omega
    have hmem : minContent Y ∈
        ((edgeComponents (SkewRibbonPeriod.interior (η.compose C))).filter
          (fun Y => η.period.toNat ≤ span Y)).image minContent :=
      Finset.mem_image.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hhigh⟩, rfl⟩
    rw [pure_cell_source_high_minima_eq_scaled_contents hη hq hC hC₂ hd hne] at hmem
    obtain ⟨k', hk', hk'e⟩ := Finset.mem_image.mp hmem
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hkk : k' = minContent C + k := by
      have : (k' - minContent C) * η.period = (k : ℤ) * η.period := by
        have h := hk'e
        rw [← hpc] at h ⊢
        push_cast at hYm
        linarith
      have := mul_right_cancel₀ hη.period_pos.ne' this
      omega
    rw [hkk] at hk'
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hk'
    exact ⟨x, hx, hxc⟩
  · rintro ⟨x, hx, hxc⟩
    obtain ⟨g, hg1, hgs, hgc, hP, -⟩ := placed_of_interior_cell hη hq hC hd hx
    have hxc' : SkewGluing.content x = SkewGluing.minContent C + k := hxc
    have : g = k := by omega
    subst this
    exact hP

section Counting

open SkewGluing SkewAreaInduction

attribute [local instance 10] Classical.propDecidable

/-- The setting of the free-grid lemma: a legal mark, an outer with discrete nonempty interior, and a
connected mate with the source's whole. -/
structure PureCellSetting (η : MarkedInner) (C H : Diagram) : Prop where
  legal : η.IsLegal
  period : 2 ≤ η.period
  conn : IsConnectedSkew C
  card : 2 ≤ C.card
  disc : HasDiscreteInterior C
  nonempty : (SkewRibbonPeriod.interior C).Nonempty
  mate : IsConnectedSkew H
  whole : cellSchur (η.compose C) = cellSchur H

/-- The indicator that a high child of `D` starts at the grid `k`. -/
noncomputable def gridStart (D : Diagram) (p w k : ℕ) : ℕ :=
  cellStart (chartBeta D) (p + w) (k * p)

/-- The free indicator of the grid `j`: `e_j = 1 - a_{j-1} - a_j`. -/
noncomputable def freeInd (D : Diagram) (p w j : ℕ) : ℤ :=
  1 - (gridStart D p w (j - 1) : ℤ) - (gridStart D p w j : ℤ)

/-- The grid `j` is free: no high child starts at the grid or at the previous one. -/
def GridFree (D : Diagram) (p w j : ℕ) : Prop :=
  ¬ PlacedPositiveComponent (chartBeta D) ((j - 1) * p) ((j - 1) * p + (p + w)) ∧
    ¬ PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w))

theorem gridStart_eq_one_iff {D : Diagram} {p w k : ℕ} :
    gridStart D p w k = 1 ↔ PlacedPositiveComponent (chartBeta D) (k * p) (k * p + (p + w)) := by
  classical
  unfold gridStart cellStart
  by_cases h : PlacedPositiveComponent (chartBeta D) (k * p) (k * p + (p + w))
  · simp [h]
  · simp [h]

theorem gridStart_le_one (D : Diagram) (p w k : ℕ) : gridStart D p w k ≤ 1 := by
  classical
  unfold gridStart cellStart
  split_ifs <;> omega

theorem gridStart_eq_zero_iff {D : Diagram} {p w k : ℕ} :
    gridStart D p w k = 0 ↔ ¬ PlacedPositiveComponent (chartBeta D) (k * p) (k * p + (p + w)) := by
  rw [← gridStart_eq_one_iff]
  have := gridStart_le_one D p w k
  omega

/-- High children starting at consecutive grids cannot coexist: the later one cuts the earlier. -/
theorem gridStart_adjacent {D : Diagram} {p w j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    gridStart D p w (j - 1) = 0 ∨ gridStart D p w j = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hP1 := (gridStart_eq_one_iff (D := D) (p := p) (w := w) (k := j - 1)).mp
    (by have := gridStart_le_one D p w (j - 1); omega)
  have hP2 := (gridStart_eq_one_iff (D := D) (p := p) (w := w) (k := j)).mp
    (by have := gridStart_le_one D p w j; omega)
  obtain ⟨m, E, -, -, -, hcut, -, -⟩ := hP2
  have e : (j - 1) * p + p = j * p := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.succ_mul]
  exact placed_no_inner_cut hP1 (show (j - 1) * p < j * p by omega)
    (show j * p ≤ (j - 1) * p + (p + w) by omega) hcut

theorem freeInd_eq {D : Diagram} {p w j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    freeInd D p w j = if GridFree D p w j then 1 else 0 := by
  classical
  unfold freeInd GridFree
  rw [← gridStart_eq_zero_iff, ← gridStart_eq_zero_iff]
  have a := gridStart_le_one D p w (j - 1)
  have b := gridStart_le_one D p w j
  have c := gridStart_adjacent (D := D) (w := w) hp hj
  split_ifs with h <;> omega

theorem freeInd_zero_or_one {D : Diagram} {p w j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    freeInd D p w j = 0 ∨ freeInd D p w j = 1 := by
  rw [freeInd_eq hp hj]; split_ifs <;> simp

theorem gridStart_zero (D : Diagram) (p w : ℕ) : gridStart D p w 0 = 0 := by
  unfold gridStart
  rw [zero_mul]
  exact cell_start_zero_outside _ (Or.inl rfl)

/-- **The half-turn reflects the starts.**  A high child of the half-turn starts at the grid `k` exactly
when a high child of the diagram starts at the mirrored grid `M - 1 - k`. -/
theorem gridStart_rotate {X : Diagram} (hX : IsConnectedSkew X) {M p w k : ℕ} (hp : 0 < p)
    (hSpan : span X = M * p + w) (hk : k + 1 ≤ M) :
    gridStart (rotate X) p w k = gridStart X p w (M - 1 - k) := by
  obtain ⟨a, ha⟩ : ∃ a, M = k + a + 1 := ⟨M - 1 - k - 0, by omega⟩
  have hMk : M - 1 - k = a := by omega
  rw [hMk]
  have hsp : span X = (k + a + 1) * p + w := by rw [hSpan, ha]
  have hs2 : span X = a * p + (k * p + p + w) := by rw [hsp]; ring
  have hXr := isConnectedSkew_rotate hX
  have key : PlacedPositiveComponent (chartBeta (rotate X)) (k * p) (k * p + (p + w)) ↔
      PlacedPositiveComponent (chartBeta X) (a * p) (a * p + (p + w)) := by
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos k with hk00 | hk0
      · exfalso
        subst hk00
        have := (gridStart_eq_one_iff (D := rotate X) (p := p) (w := w) (k := 0)).mpr h
        rw [gridStart_zero] at this
        exact absurd this (by norm_num)
      · have hq : 1 ≤ k * p := Nat.mul_pos hk0 hp
        have := placed_rotate hXr hq h
        rw [rotate_rotate, span_rotate] at this
        have e1 : span X - (k * p + (p + w)) = a * p := by omega
        have e2 : span X - k * p = a * p + (p + w) := by omega
        rw [e1, e2] at this
        exact this
    · intro h
      rcases Nat.eq_zero_or_pos a with ha00 | ha0
      · exfalso
        have := (gridStart_eq_one_iff (D := X) (p := p) (w := w) (k := a)).mpr h
        rw [ha00, gridStart_zero] at this
        exact absurd this (by norm_num)
      · have hq : 1 ≤ a * p := Nat.mul_pos ha0 hp
        have := placed_rotate hX hq h
        have e1 : span X - (a * p + (p + w)) = k * p := by omega
        have e2 : span X - a * p = k * p + (p + w) := by omega
        rw [e1, e2] at this
        exact this
  have h1 := @gridStart_eq_one_iff (rotate X) p w k
  have h2 := @gridStart_eq_one_iff X p w a
  have h3 := gridStart_le_one (rotate X) p w k
  have h4 := gridStart_le_one X p w a
  have h5 : gridStart (rotate X) p w k = 1 ↔ gridStart X p w a = 1 :=
    h1.trans (key.trans h2.symm)
  omega

/-- **The mirror count of starts.**  The starts of the mate and of the source at the grid `k` and at the
mirrored grid have the same sum. -/
theorem gridStart_mirror {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) {k : ℕ}
    (hk : k + 1 ≤ span C) :
    gridStart H η.period.toNat η.width k + gridStart H η.period.toNat η.width (span C - 1 - k) =
      gridStart (η.compose C) η.period.toNat η.width k +
        gridStart (η.compose C) η.period.toNat η.width (span C - 1 - k) := by
  have hF := h.legal.isConnectedSkew_compose h.conn
  have hp : 0 < η.period.toNat := by have := h.legal.period_pos; omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg h.legal.period_pos.le
    have h' := MarkedInner.span_compose h.conn h.legal
    rw [← hpc] at h'
    exact_mod_cast h'
  have hHSpan : span H = span C * η.period.toNat + η.width := by
    rw [← hFSpan]; exact (span_eq_of_cellSchur_eq hF h.mate h.whole).symm
  have hqF : k * η.period.toNat < span (η.compose C) := by
    have : k * η.period.toNat < span C * η.period.toNat := Nat.mul_lt_mul_of_pos_right hk hp
    rw [hFSpan]; omega
  have hcnt := original_pure_cell_mirror_count h.legal h.conn h.card h.disc hF h.mate rfl h.whole hqF
  have eH := gridStart_rotate h.mate hp hHSpan hk
  have eF := gridStart_rotate hF hp hFSpan hk
  unfold gridStart at eH eF ⊢
  simp only at hcnt
  omega

open Finset in
theorem sum_prev_eq {a : ℕ → ℤ} {n : ℕ} (h0 : a 0 = 0) (hn : a n = 0) :
    ∑ j ∈ Icc 1 n, a (j - 1) = ∑ j ∈ Icc 1 n, a j := by
  have h1 : ∀ m, ∑ j ∈ Icc 1 m, a (j - 1) = ∑ j ∈ range m, a j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]; simp
  have h2 : ∀ m, ∑ j ∈ Icc 1 m, a j + a 0 = ∑ j ∈ range (m + 1), a j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ _ (m + 1), ← ih]; ring
  rw [h1]
  have := h2 n
  rw [Finset.sum_range_succ, hn, h0] at this
  linarith

open Finset in
theorem sum_reflect {f : ℕ → ℤ} (n : ℕ) :
    ∑ j ∈ Icc 1 n, f (n + 1 - j) = ∑ j ∈ Icc 1 n, f j := by
  apply Finset.sum_nbij' (fun j => n + 1 - j) (fun j => n + 1 - j)
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j _; rfl

/-- **The mirror of the free indicators.**  `e_H(j) + e_H(M - j) = e_F(j) + e_F(M - j)` for
`1 ≤ j < M`, where `F` is the source and `H` the mate. -/
theorem freeInd_mirror {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j + 1 ≤ span C) :
    freeInd H η.period.toNat η.width j + freeInd H η.period.toNat η.width (span C - j) =
      freeInd (η.compose C) η.period.toNat η.width j +
        freeInd (η.compose C) η.period.toNat η.width (span C - j) := by
  have m1 := gridStart_mirror h (k := j - 1) (by omega)
  have m2 := gridStart_mirror h (k := j) hjM
  have i1 : span C - 1 - (j - 1) = span C - j := by omega
  have i2 : span C - j - 1 = span C - 1 - j := by omega
  rw [i1] at m1
  unfold freeInd
  rw [i2]
  have := congrArg (fun x : ℕ => (x : ℤ)) m1
  have := congrArg (fun x : ℕ => (x : ℤ)) m2
  push_cast at *
  linarith

/-- **The sum of the free indicators of the mate equals the source's.** -/
theorem freeInd_sum_mate {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    ∑ j ∈ Finset.Icc 1 (span C - 1), freeInd H η.period.toNat η.width j =
      ∑ j ∈ Finset.Icc 1 (span C - 1), freeInd (η.compose C) η.period.toNat η.width j := by
  have hM : 2 ≤ span C := two_le_span_of_two_le_card h.conn h.card
  have hmir : ∀ j ∈ Finset.Icc 1 (span C - 1),
      freeInd H η.period.toNat η.width j + freeInd H η.period.toNat η.width (span C - j) =
      freeInd (η.compose C) η.period.toNat η.width j +
        freeInd (η.compose C) η.period.toNat η.width (span C - j) := fun j hj => by
    simp only [Finset.mem_Icc] at hj
    exact freeInd_mirror h hj.1 (by omega)
  have hs := Finset.sum_congr rfl hmir
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have e1 : span C = (span C - 1) + 1 := by omega
  have r1 := sum_reflect (f := freeInd H η.period.toNat η.width) (span C - 1)
  have r2 := sum_reflect (f := freeInd (η.compose C) η.period.toNat η.width) (span C - 1)
  rw [← e1] at r1 r2
  rw [r1, r2] at hs
  linarith

theorem gridStart_source_last {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    gridStart (η.compose C) η.period.toNat η.width (span C - 1) = 0 := by
  have hF := h.legal.isConnectedSkew_compose h.conn
  have hp : 0 < η.period.toNat := by have := h.legal.period_pos; omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg h.legal.period_pos.le
    have h' := MarkedInner.span_compose h.conn h.legal
    rw [← hpc] at h'
    exact_mod_cast h'
  rw [gridStart_eq_zero_iff]
  intro hP
  have := cells_placed_lt_span hF hP
  have hM : 1 ≤ span C := by have := span_pos h.conn; omega
  obtain ⟨a, ha⟩ : ∃ a, span C = a + 1 := ⟨span C - 1, by omega⟩
  rw [hFSpan, ha] at this
  have e : (a + 1) * η.period.toNat = a * η.period.toNat + η.period.toNat := by ring
  simp only [Nat.add_sub_cancel] at this
  omega

/-- **The free count of the source.**  `Σ_{1 ≤ j < M} e_j = M - 1 - 2r`, with `r` the number of coarse
cells. -/
theorem freeInd_sum_source {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    ∑ j ∈ Finset.Icc 1 (span C - 1), freeInd (η.compose C) η.period.toNat η.width j =
      ((span C : ℤ) - 1) - 2 * ((SkewRibbonPeriod.interior C).card : ℤ) := by
  have hcells : ∀ K ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), K.card = 1 :=
    (hasDiscreteInterior_iff_singleton_components C).mp h.disc
  have hM : 2 ≤ span C := two_le_span_of_two_le_card h.conn h.card
  set a : ℕ → ℤ := fun k => (gridStart (η.compose C) η.period.toNat η.width k : ℤ) with ha
  have h0 : a 0 = 0 := by simp [ha, gridStart_zero]
  have hn : a (span C - 1) = 0 := by simp [ha, gridStart_source_last h]
  have hprev := sum_prev_eq h0 hn
  have hsum : ∑ j ∈ Finset.Icc 1 (span C - 1), freeInd (η.compose C) η.period.toNat η.width j =
      ∑ j ∈ Finset.Icc 1 (span C - 1), (1 - a (j - 1) - a j) := by
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [hsum]
  have hcalc : ∑ j ∈ Finset.Icc 1 (span C - 1), (1 - a (j - 1) - a j) =
      ((span C : ℤ) - 1) - ∑ j ∈ Finset.Icc 1 (span C - 1), a (j - 1) -
        ∑ j ∈ Finset.Icc 1 (span C - 1), a j := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ((Finset.Icc 1 (span C - 1)).card : ℤ) = (span C : ℤ) - 1 := by
      rw [Nat.card_Icc]; omega
    rw [hc]
  rw [hcalc, hprev]
  have hB : ∑ j ∈ Finset.Icc 1 (span C - 1), a j =
      (((Finset.Icc 1 (span C - 1)).filter fun j => coarseX C j = 0 ∧ coarseY C j = 1).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hiff := source_start_iff_bits01 h.legal h.period h.conn h.card h.disc h.nonempty hj.1 hj.2
    have := @gridStart_eq_one_iff (η.compose C) η.period.toNat η.width j
    have hle := gridStart_le_one (η.compose C) η.period.toNat η.width j
    simp only [ha]
    by_cases hb : coarseX C j = 0 ∧ coarseY C j = 1
    · have : gridStart (η.compose C) η.period.toNat η.width j = 1 := by
        rw [gridStart_eq_one_iff]; exact hiff.mpr hb
      simp [hb, this]
    · have : gridStart (η.compose C) η.period.toNat η.width j = 0 := by
        rw [gridStart_eq_zero_iff]; intro hP; exact hb (hiff.mp hP)
      simp [hb, this]
  have hcard : (SkewRibbonPeriod.interior C).card =
      ((Finset.Icc 1 (span C - 1)).filter fun j => coarseX C j = 0 ∧ coarseY C j = 1).card :=
    card_interior_eq_cell_grids h.conn hcells
  rw [hB, hcard]
  ring

theorem gridStart_source_iff {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j ≤ span C - 1) :
    gridStart (η.compose C) η.period.toNat η.width j = 1 ↔
      (coarseX C j = 0 ∧ coarseY C j = 1) := by
  rw [gridStart_eq_one_iff]
  exact source_start_iff_bits01 h.legal h.period h.conn h.card h.disc h.nonempty hj1 hjM

theorem source_bitPattern {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    CellBitPattern (span C - 1) (coarseX C) (coarseY C) :=
  cellBitPattern_of_single_cells h.conn ((hasDiscreteInterior_iff_singleton_components C).mp h.disc)

/-- **At a free grid of the source the two complete coarse bits agree**, and are `0` or `1`. -/
theorem free_bits_agree {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j ≤ span C - 1)
    (hfree : GridFree (η.compose C) η.period.toNat η.width j) :
    Xw C (j : ℤ) = Yw C (j : ℤ) ∧ (Xw C (j : ℤ) = 0 ∨ Xw C (j : ℤ) = 1) := by
  have hpat := source_bitPattern h
  obtain ⟨n1, n2⟩ := hfree
  have z1 : gridStart (η.compose C) η.period.toNat η.width (j - 1) = 0 :=
    gridStart_eq_zero_iff.mpr n1
  have z2 : gridStart (η.compose C) η.period.toNat η.width j = 0 := gridStart_eq_zero_iff.mpr n2
  have hxy : coarseX C j = coarseY C j := by
    rcases hpat.2 j hj1 hjM with e | ⟨a, b, -, -, -⟩ | ⟨-, -, h2, c, d⟩
    · exact e
    · exfalso
      have := (gridStart_source_iff h hj1 hjM).mpr ⟨a, b⟩
      omega
    · exfalso
      have := (gridStart_source_iff h (j := j - 1) (by omega) (by omega)).mpr ⟨c, d⟩
      omega
  have bx := Xw_bit h.conn (k := (j : ℤ)) (by positivity) (by exact_mod_cast (by omega : j ≤ span C))
  have by' := Yw_bit h.conn (k := (j : ℤ)) (by positivity) (by exact_mod_cast (by omega : j ≤ span C))
  unfold coarseX coarseY at hxy
  refine ⟨?_, bx⟩
  rcases bx with a | a <;> rcases by' with b | b <;> rw [a, b] at hxy ⊢ <;> simp_all

/-- **The number of free grids with bit one is `u`, and `ρ(D) = r + u + 1`.** -/
theorem rows_eq_cells_free_units {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    ((C.image Prod.fst).card : ℤ) = 1 + ((SkewRibbonPeriod.interior C).card : ℤ) +
      ((((Finset.Icc 1 (span C - 1)).filter fun j =>
        GridFree (η.compose C) η.period.toNat η.width j ∧ Xw C (j : ℤ) = 1).card : ℕ) : ℤ) := by
  have hcells : ∀ K ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), K.card = 1 :=
    (hasDiscreteInterior_iff_singleton_components C).mp h.disc
  have hrows := rows_eq_components_add_units h.conn hcells
  have hcard : (CornerGluing.diagramInterior C).card =
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card := by
    rw [card_eq_sum_edgeComponents (D := CornerGluing.diagramInterior C)]
    rw [Finset.card_eq_sum_ones (CornerGluing.edgeComponents (CornerGluing.diagramInterior C))]
    exact Finset.sum_congr rfl hcells
  have hint : (SkewRibbonPeriod.interior C).card =
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card := hcard
  rw [← hint] at hrows
  have hpat := source_bitPattern h
  have hset : ((Finset.Icc 1 (span C - 1)).filter fun j => coarseX C j = 1 ∧ coarseY C j = 1) =
      ((Finset.Icc 1 (span C - 1)).filter fun j =>
        GridFree (η.compose C) η.period.toNat η.width j ∧ Xw C (j : ℤ) = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hjM⟩, hx, hy⟩
      refine ⟨⟨hj1, hjM⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [← gridStart_eq_zero_iff]
        by_cases hj : j = 1
        · subst hj; simpa using gridStart_zero (η.compose C) η.period.toNat η.width
        · by_contra hne
          have hle := gridStart_le_one (η.compose C) η.period.toNat η.width (j - 1)
          have := (gridStart_source_iff h (j := j - 1) (by omega) (by omega)).mp (by omega)
          rcases hpat.2 (j - 1) (by omega) (by omega) with e | ⟨a, b, -, c, d⟩ | ⟨a, b, -, c, d⟩
          · omega
          · rw [show j - 1 + 1 = j by omega] at c d
            omega
          · omega
      · rw [← gridStart_eq_zero_iff]
        by_contra hne
        have hle := gridStart_le_one (η.compose C) η.period.toNat η.width j
        have := (gridStart_source_iff h hj1 hjM).mp (by omega)
        omega
      · unfold coarseX at hx
        have bx := Xw_bit h.conn (k := (j : ℤ)) (by positivity)
          (by exact_mod_cast (by omega : j ≤ span C))
        omega
    · rintro ⟨⟨hj1, hjM⟩, hfree, hx⟩
      obtain ⟨hxy, -⟩ := free_bits_agree h hj1 hjM hfree
      refine ⟨⟨hj1, hjM⟩, ?_, ?_⟩
      · unfold coarseX; rw [hx]; rfl
      · unfold coarseY; rw [← hxy, hx]; rfl
  rw [← hset]
  exact hrows

theorem card_free_eq_sum {D : Diagram} {p w n : ℕ} (hp : 0 < p) :
    (((Finset.Icc 1 n).filter fun j => GridFree D p w j).card : ℤ) =
      ∑ j ∈ Finset.Icc 1 n, freeInd D p w j := by
  classical
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  rw [freeInd_eq hp hj.1]

/-- **The actual free grids literally equal the source's when the source set is invariant.** -/
theorem free_set_eq {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H)
    (hinv : ∀ j, 1 ≤ j → j + 1 ≤ span C →
      (GridFree (η.compose C) η.period.toNat η.width j ↔
        GridFree (η.compose C) η.period.toNat η.width (span C - j))) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j + 1 ≤ span C) :
    GridFree H η.period.toNat η.width j ↔ GridFree (η.compose C) η.period.toNat η.width j := by
  have hp : 0 < η.period.toNat := by have := h.legal.period_pos; omega
  have hmir := freeInd_mirror h hj1 hjM
  have hj' : 1 ≤ span C - j := by omega
  have eF1 := freeInd_eq (D := η.compose C) (w := η.width) hp hj1
  have eF2 := freeInd_eq (D := η.compose C) (w := η.width) hp hj'
  have eH1 := freeInd_eq (D := H) (w := η.width) hp hj1
  have eH2 := freeInd_eq (D := H) (w := η.width) hp hj'
  have hi := hinv j hj1 hjM
  by_cases hF : GridFree (η.compose C) η.period.toNat η.width j
  · have hF' := hi.mp hF
    rw [if_pos hF] at eF1
    rw [if_pos hF'] at eF2
    have a := freeInd_zero_or_one (D := H) (w := η.width) hp hj1
    have b := freeInd_zero_or_one (D := H) (w := η.width) hp hj'
    have : freeInd H η.period.toNat η.width j = 1 := by omega
    rw [this] at eH1
    constructor
    · intro _; exact hF
    · intro _; by_contra hH; rw [if_neg hH] at eH1; omega
  · have hF' : ¬ GridFree (η.compose C) η.period.toNat η.width (span C - j) := fun x => hF (hi.mpr x)
    rw [if_neg hF] at eF1
    rw [if_neg hF'] at eF2
    have a := freeInd_zero_or_one (D := H) (w := η.width) hp hj1
    have b := freeInd_zero_or_one (D := H) (w := η.width) hp hj'
    have : freeInd H η.period.toNat η.width j = 0 := by omega
    rw [this] at eH1
    constructor
    · intro hH; rw [if_pos hH] at eH1; omega
    · intro hx; exact absurd hx hF

/-- **The free-grid lemma (`a27geometry:free-grid`).**  In the pure-cell setting with outer `C` of span `M`,
inner of period `p` and width `w`, mate `H` with the source's whole, `r` the number of coarse cells:
* the number of free grids of the source and of the mate is `M - 1 - 2r`;
* at every free grid of the source the two complete coarse bits agree and are `0` or `1`;
* with `u` the number of free grids with bit one, `ρ(C) = r + u + 1`;
* `e_H(j) + e_H(M - j) = e_F(j) + e_F(M - j)` for `1 ≤ j < M`;
* if the free set of the source is invariant under `j ↦ M - j`, the free set of the mate equals it. -/
theorem free_grid_lemma {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) :
    let p := η.period.toNat
    let w := η.width
    let M := span C
    let r := (SkewRibbonPeriod.interior C).card
    (((Finset.Icc 1 (M - 1)).filter fun j => GridFree (η.compose C) p w j).card : ℤ) =
        (M : ℤ) - 1 - 2 * r ∧
      (((Finset.Icc 1 (M - 1)).filter fun j => GridFree H p w j).card : ℤ) = (M : ℤ) - 1 - 2 * r ∧
      (∀ j, 1 ≤ j → j ≤ M - 1 → GridFree (η.compose C) p w j →
        Xw C (j : ℤ) = Yw C (j : ℤ) ∧ (Xw C (j : ℤ) = 0 ∨ Xw C (j : ℤ) = 1)) ∧
      ((C.image Prod.fst).card : ℤ) = 1 + r +
        (((Finset.Icc 1 (M - 1)).filter fun j =>
          GridFree (η.compose C) p w j ∧ Xw C (j : ℤ) = 1).card : ℤ) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ M →
        freeInd H p w j + freeInd H p w (M - j) =
          freeInd (η.compose C) p w j + freeInd (η.compose C) p w (M - j)) ∧
      ((∀ j, 1 ≤ j → j + 1 ≤ M →
          (GridFree (η.compose C) p w j ↔ GridFree (η.compose C) p w (M - j))) →
        ∀ j, 1 ≤ j → j + 1 ≤ M → (GridFree H p w j ↔ GridFree (η.compose C) p w j)) := by
  intro p w M r
  have hp : 0 < p := by have := h.legal.period_pos; omega
  refine ⟨?_, ?_, fun j h1 h2 hf => free_bits_agree h h1 h2 hf, rows_eq_cells_free_units h,
    fun j h1 h2 => freeInd_mirror h h1 h2, fun hinv j h1 h2 => free_set_eq h hinv h1 h2⟩
  · rw [card_free_eq_sum hp]; exact freeInd_sum_source h
  · rw [card_free_eq_sum hp, freeInd_sum_mate h]; exact freeInd_sum_source h

end Counting

section Instance

open SkewGluing SkewAreaInduction

attribute [local instance 10] Classical.propDecidable

/-- The `2 × 2` block: connected, with the single interior cell `(0, 0)`. -/
def squareOuter : Diagram := {(0, 0), (0, 1), (1, 0), (1, 1)}

theorem squareOuter_connected : IsConnectedSkew squareOuter := by decide

theorem squareOuter_card : squareOuter.card = 4 := by decide

theorem squareOuter_discrete : HasDiscreteInterior squareOuter := by
  unfold HasDiscreteInterior squareOuter SkewRibbonPeriod.interior; decide

theorem squareOuter_nonempty : (SkewRibbonPeriod.interior squareOuter).Nonempty := by
  unfold squareOuter SkewRibbonPeriod.interior; decide

/-- **Non-vacuity of the free-grid lemma.**  The setting is inhabited: the legal mark of period `3`,
width `1`, the block outer, and the source itself as the mate. -/
theorem pureCellSetting_instance :
    PureCellSetting packedMark squareOuter (packedMark.compose squareOuter) :=
  ⟨packedMark_legal, by rw [packedMark_period]; norm_num, squareOuter_connected,
    by rw [squareOuter_card]; omega, squareOuter_discrete, squareOuter_nonempty,
    packedMark_legal.isConnectedSkew_compose squareOuter_connected, rfl⟩

/-- The lemma holds in the instance. -/
theorem free_grid_instance :
    (((Finset.Icc 1 (span squareOuter - 1)).filter fun j =>
      GridFree (packedMark.compose squareOuter) packedMark.period.toNat packedMark.width j).card :
        ℤ) = 0 := by
  have h := (free_grid_lemma pureCellSetting_instance).1
  have e1 : span squareOuter = 3 := by decide +kernel
  have e2 : (SkewRibbonPeriod.interior squareOuter).card = 1 := by
    unfold squareOuter SkewRibbonPeriod.interior; decide +kernel
  simp only [e1, e2] at h ⊢
  rw [h]
  norm_num

end Instance

section Instance2

open SkewGluing SkewAreaInduction

attribute [local instance 10] Classical.propDecidable

/-- **The free grids of the source are those with no coarse cell at the grid or the one before.** -/
theorem gridFree_source_iff {η : MarkedInner} {C H : Diagram} (h : PureCellSetting η C H) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j ≤ span C - 1) :
    GridFree (η.compose C) η.period.toNat η.width j ↔
      ((j = 1 ∨ ¬ (coarseX C (j - 1) = 0 ∧ coarseY C (j - 1) = 1)) ∧
        ¬ (coarseX C j = 0 ∧ coarseY C j = 1)) := by
  have hz : ∀ k, ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (k * η.period.toNat)
      (k * η.period.toNat + (η.period.toNat + η.width)) ↔
      gridStart (η.compose C) η.period.toNat η.width k = 0 := fun k => gridStart_eq_zero_iff.symm
  unfold GridFree
  rw [hz, hz]
  have hle := gridStart_le_one (η.compose C) η.period.toNat η.width j
  have e2 := gridStart_source_iff h hj1 hjM
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, fun hb => ?_⟩
    · by_cases hj : j = 1
      · exact Or.inl hj
      · right
        intro hb
        have := (gridStart_source_iff h (j := j - 1) (by omega) (by omega)).mpr hb
        omega
    · have := e2.mpr hb
      omega
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · by_cases hj : j = 1
      · subst hj
        simpa using gridStart_zero (η.compose C) η.period.toNat η.width
      · have a' : ¬ (coarseX C (j - 1) = 0 ∧ coarseY C (j - 1) = 1) := by
          rcases a with rfl | a
          · exact absurd rfl hj
          · exact a
        have hle' := gridStart_le_one (η.compose C) η.period.toNat η.width (j - 1)
        by_contra hne
        exact a' ((gridStart_source_iff h (j := j - 1) (by omega) (by omega)).mp (by omega))
    · by_contra hne
      exact b (e2.mp (by omega))

/-- A second outer: eight cells in three rows, span `7`, one interior cell `(0, 4)`. -/
def stairOuter : Diagram :=
  {(0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (2, 3)}

theorem stairOuter_connected : IsConnectedSkew stairOuter := by decide

theorem stairOuter_card : stairOuter.card = 8 := by decide

theorem stairOuter_discrete : HasDiscreteInterior stairOuter := by
  unfold HasDiscreteInterior stairOuter SkewRibbonPeriod.interior; decide

theorem stairOuter_nonempty : (SkewRibbonPeriod.interior stairOuter).Nonempty := by
  unfold stairOuter SkewRibbonPeriod.interior; decide

theorem stairOuter_span : span stairOuter = 7 := by decide +kernel

theorem stairOuter_interior_card : (SkewRibbonPeriod.interior stairOuter).card = 1 := by
  unfold stairOuter SkewRibbonPeriod.interior; decide +kernel

/-- The mate is the half-turn of the source, which has the source's whole. -/
theorem pureCellSetting_instance2 :
    PureCellSetting packedMark stairOuter (rotate (packedMark.compose stairOuter)) := by
  have hF := packedMark_legal.isConnectedSkew_compose stairOuter_connected
  refine ⟨packedMark_legal, by rw [packedMark_period]; norm_num, stairOuter_connected,
    by rw [stairOuter_card]; omega, stairOuter_discrete, stairOuter_nonempty,
    isConnectedSkew_rotate hF, (cellSchur_rotate _).symm⟩

end Instance2

section Instance2b

open SkewGluing SkewAreaInduction

attribute [local instance 10] Classical.propDecidable

theorem stairOuter_bits :
    (coarseX stairOuter 1 = 1 ∧ coarseY stairOuter 1 = 1) ∧
    (coarseX stairOuter 2 = 0 ∧ coarseY stairOuter 2 = 0) ∧
    (coarseX stairOuter 3 = 0 ∧ coarseY stairOuter 3 = 1) ∧
    (coarseX stairOuter 4 = 1 ∧ coarseY stairOuter 4 = 0) ∧
    (coarseX stairOuter 5 = 0 ∧ coarseY stairOuter 5 = 0) ∧
    (coarseX stairOuter 6 = 0 ∧ coarseY stairOuter 6 = 0) := by
  unfold coarseX coarseY stairOuter
  decide +kernel

theorem stairOuter_rows : (stairOuter.image Prod.fst).card = 3 := by
  unfold stairOuter; decide +kernel

/-- The free grids of the source are exactly `1, 2, 5, 6`. -/
theorem stair_free_iff {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    GridFree (packedMark.compose stairOuter) packedMark.period.toNat packedMark.width j ↔
      (j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) := by
  have hM : span stairOuter - 1 = 6 := by rw [stairOuter_span]
  rw [gridFree_source_iff (h := (pureCellSetting_instance2 : PureCellSetting packedMark stairOuter _))
    hj1 (by omega)]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := stairOuter_bits
  interval_cases j <;> simp_all

/-- **A second instance, with free grids.**  The outer has span `7` and one coarse cell; its free grids
are `1, 2, 5, 6`, with bits `(1,1)` at the grid `1` (so `u = 1`) and `(0,0)` at the others.  The mate
is the half-turn of the source; the source's free set is invariant under `j ↦ 7 - j`, and the mate's
free set is literally the same. -/
theorem free_grid_instance2 :
    let F := packedMark.compose stairOuter
    let p := packedMark.period.toNat
    let w := packedMark.width
    ((Finset.Icc 1 6).filter fun j => GridFree F p w j) = {1, 2, 5, 6} ∧
    ((Finset.Icc 1 6).filter fun j => GridFree (rotate F) p w j) = {1, 2, 5, 6} ∧
    (Xw stairOuter 1 = 1 ∧ Yw stairOuter 1 = 1) ∧
    (Xw stairOuter 2 = 0 ∧ Yw stairOuter 2 = 0) ∧
    (Xw stairOuter 5 = 0 ∧ Yw stairOuter 5 = 0) ∧ (Xw stairOuter 6 = 0 ∧ Yw stairOuter 6 = 0) ∧
    ((Finset.Icc 1 6).filter fun j => GridFree F p w j ∧ Xw stairOuter (j : ℤ) = 1) = {1} ∧
    ((stairOuter.image Prod.fst).card : ℤ) = 1 + 1 + 1 := by
  intro F p w
  have h := pureCellSetting_instance2
  have hfree : ∀ j, 1 ≤ j → j ≤ 6 → (GridFree F p w j ↔ (j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6)) :=
    fun j a b => stair_free_iff a b
  have hinv : ∀ j, 1 ≤ j → j + 1 ≤ span stairOuter →
      (GridFree F p w j ↔ GridFree F p w (span stairOuter - j)) := by
    intro j a b
    rw [stairOuter_span] at b ⊢
    rw [hfree j a (by omega), hfree (7 - j) (by omega) (by omega)]
    omega
  have hmate : ∀ {j : ℕ}, 1 ≤ j → j + 1 ≤ span stairOuter →
      (GridFree (rotate F) p w j ↔ GridFree F p w j) := fun {j} a b => free_set_eq h hinv a b
  have x1 : Xw stairOuter 1 = 1 ∧ Yw stairOuter 1 = 1 := by decide +kernel
  have x2 : Xw stairOuter 2 = 0 ∧ Yw stairOuter 2 = 0 := by decide +kernel
  have x5 : Xw stairOuter 5 = 0 ∧ Yw stairOuter 5 = 0 := by decide +kernel
  have x6 : Xw stairOuter 6 = 0 ∧ Yw stairOuter 6 = 0 := by decide +kernel
  refine ⟨?_, ?_, x1, x2, x5, x6, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact (hfree j a b).mp c
    · intro hj; have a : 1 ≤ j := by omega
      have b : j ≤ 6 := by omega
      exact ⟨⟨a, b⟩, (hfree j a b).mpr hj⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have := (hmate a (by rw [stairOuter_span]; omega)).mp c
      exact (hfree j a b).mp this
    · intro hj; have a : 1 ≤ j := by omega
      have b : j ≤ 6 := by omega
      exact ⟨⟨a, b⟩, (hmate a (by rw [stairOuter_span]; omega)).mpr
        ((hfree j a b).mpr hj)⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      have := (hfree j a b).mp c
      rcases this with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd d (by decide +kernel)
      · exact absurd d (by decide +kernel)
      · exact absurd d (by decide +kernel)
    · rintro rfl
      exact ⟨⟨le_refl _, by norm_num⟩, (hfree 1 le_rfl (by norm_num)).mpr (Or.inl rfl), by
        decide +kernel⟩
  · rw [stairOuter_rows]; norm_num

end Instance2b

end SkewRestorationBash
