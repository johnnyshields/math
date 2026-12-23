/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBand

/-!
# The band of one period inside a long weak forest

A weak forest on global seats is a pair of finite sets of row and column positions.  Its height at
a seat counts columns minus rows up to that seat.  A positive-height run is a component, so a
forest with no component of span `p` has a seat of height at most zero in every window of `p`
seats.  The band of period `j` is the forest restricted to `[j p, (j + 1) p)` with its grid
position removed.  When the forest is balanced at the start of the period, the height of the band
is the height of the forest, so the band satisfies the hypotheses of `PeriodBand.band_spectrum`.
-/

namespace SkewRestorationBash

namespace PeriodBand

/-- No component of span `p`: every window of `p` consecutive seats has a seat of height `≤ 0`. -/
def NoLongComponent (p : ℕ) (R C : Finset ℕ) : Prop :=
  ∀ a : ℕ, ∃ x, a ≤ x ∧ x < a + p ∧ height R C x ≤ 0

/-- The positions of `S` inside period `j`, with the grid position `j p` removed. -/
def bandAt (S : Finset ℕ) (j p : ℕ) : Finset ℕ :=
  (S.filter fun y => j * p ≤ y ∧ y < (j + 1) * p).image fun y => y - j * p

private theorem card_band_filter (S : Finset ℕ) {j p x : ℕ} (hx : x < p) :
    ((bandAt S j p).filter (· ≤ x)).card =
      (S.filter fun y => j * p ≤ y ∧ y ≤ j * p + x).card := by
  have himg : (bandAt S j p).filter (· ≤ x) =
      (S.filter fun y => j * p ≤ y ∧ y ≤ j * p + x).image fun y => y - j * p := by
    ext z
    simp only [bandAt, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩, hz⟩
      exact ⟨y, ⟨hyS, hy1, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩
      refine ⟨⟨y, ⟨hyS, hy1, ?_⟩, rfl⟩, by omega⟩
      have : (j + 1) * p = j * p + p := by ring
      omega
  rw [himg, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  simp only at hab
  omega

private theorem card_split (S : Finset ℕ) (m x : ℕ) :
    (S.filter (· ≤ m + x)).card =
      (S.filter (· < m)).card + (S.filter fun y => m ≤ y ∧ y ≤ m + x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases h : y ∈ S <;> simp [h] <;> omega
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    omega

/-- A balanced start makes the band's height the forest's height. -/
theorem height_bandAt {R C : Finset ℕ} {j p : ℕ}
    (hinc : (R.filter (· < j * p)).card = (C.filter (· < j * p)).card) {x : ℕ} (hx : x < p) :
    height (bandAt R j p) (bandAt C j p) x = height R C (j * p + x) := by
  unfold height
  rw [card_band_filter R hx, card_band_filter C hx, card_split R (j * p) x,
    card_split C (j * p) x, hinc]
  push_cast
  ring

/-- A band of a weakly feasible forest with no component of span `p`, balanced at its start,
is weakly feasible and returns to height zero inside its period. -/
theorem band_of_forest {R C : Finset ℕ} {j p : ℕ}
    (hfeas : ∀ y, 0 ≤ height R C y) (hno : NoLongComponent p R C)
    (hinc : (R.filter (· < j * p)).card = (C.filter (· < j * p)).card) :
    (∀ x < p, 0 ≤ height (bandAt R j p) (bandAt C j p) x) ∧
    ∃ x < p, height (bandAt R j p) (bandAt C j p) x ≤ 0 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [height_bandAt hinc hx]
    exact hfeas _
  · obtain ⟨y, hy1, hy2, hy3⟩ := hno (j * p)
    refine ⟨y - j * p, by omega, ?_⟩
    rw [height_bandAt hinc (by omega)]
    have : j * p + (y - j * p) = y := by omega
    rw [this]
    exact hy3

/-- The band of a long weak forest is the baseline board or one of the `p` boards that change it
by the grid column together with one deleted column or one added row. -/
theorem forest_band_table {p : ℕ} {I C R Cf : Finset ℕ} {j : ℕ}
    (hI : I ⊆ Finset.Icc 1 (p - 1)) (hC : C ⊆ Finset.Icc 1 (p - 1)) (hcard : I.card = C.card)
    (hbase : ∀ x < p, 0 ≤ height I C x)
    (hfeas : ∀ y, 0 ≤ height R Cf y) (hno : NoLongComponent p R Cf)
    (hinc : (R.filter (· < j * p)).card = (Cf.filter (· < j * p)).card)
    (hII' : I ⊆ bandAt R j p) (hI'p : bandAt R j p ⊆ Finset.range p)
    (hC' : bandAt Cf j p ⊆ insert 0 C) :
    (bandAt R j p = I ∧ bandAt Cf j p = C) ∨
    (∃ q ∈ C, bandAt R j p = I ∧ bandAt Cf j p = insert 0 (C.erase q)) ∨
    (∃ q < p, q ∉ I ∧ bandAt R j p = insert q I ∧ bandAt Cf j p = insert 0 C) := by
  obtain ⟨h1, h2⟩ := band_of_forest hfeas hno hinc
  exact band_spectrum hI hC hcard hbase hII' hI'p hC' h1 h2

end PeriodBand

end SkewRestorationBash
