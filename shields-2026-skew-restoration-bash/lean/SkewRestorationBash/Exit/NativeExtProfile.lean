/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeGridSeriesRecurrence
import SkewRestorationBash.Exit.SingleContext
import SkewRestorationBash.Exit.SingleBandAdm

/-!
# The profile of an exterior

The exterior of period `p` with the labels `lab` (band `0` the baseline, band `j ≥ 1` the board
of `lab j`) has the proper rows `⋃_m (m p + rows_m)` and proper columns `⋃_m (m p + cols_m)`.
Its bands are the boards of the band spectrum, so each has equal numbers of rows and columns and
nonnegative height; the union is weakly feasible and is the flag profile `extProfile`, with top
label `k p`.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open BandUnion PeriodBand SkewGluing

/-- The data of a baseline board and the labels of the first `k` bands. -/
structure ExtOK (p : ℕ) (I C : Finset ℕ) (lab : ℕ → Band) (k : ℕ) : Prop where
  hp : 0 < p
  hI : I ⊆ Finset.Icc 1 (p - 1)
  hC : C ⊆ Finset.Icc 1 (p - 1)
  hcard : I.card = C.card
  hbase : ∀ x < p, 0 ≤ height I C x
  hlab : ∀ j, 1 ≤ j → j < k → (lab j).Valid p I C

open Classical in
/-- The rows of the band `m` (empty from the band `k` on), relative to its grid position. -/
noncomputable def rowsB (I : Finset ℕ) (lab : ℕ → Band) (k m : ℕ) : Finset ℕ :=
  if m < k then (bandOf lab m).rows I else ∅

open Classical in
/-- The columns of the band `m` (empty from the band `k` on), relative to its grid position, the
grid column included. -/
noncomputable def colsB (C : Finset ℕ) (lab : ℕ → Band) (k m : ℕ) : Finset ℕ :=
  if m < k then (bandOf lab m).cols C else ∅

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

theorem band_mem_spectrum (h : ExtOK p I C lab k) {m : ℕ} (hm : m < k) :
    (rowsB I lab k m, colsB C lab k m) ∈ bandSpectrum p I C := by
  unfold rowsB colsB
  rw [if_pos hm, if_pos hm]
  unfold bandOf
  by_cases hm0 : m = 0
  · simp only [hm0, if_true, Band.rows, Band.cols]
    exact Or.inl (Or.inl rfl)
  · simp only [hm0, if_false]
    have hv := h.hlab m (Nat.pos_of_ne_zero hm0) hm
    generalize lab m = L at hv ⊢
    cases L with
    | absent => exact Or.inl (Or.inl rfl)
    | del q => exact Or.inl (Or.inr ⟨q, hv, rfl⟩)
    | add q => exact Or.inr ⟨q, hv.1, hv.2, rfl⟩

theorem rowsB_card (h : ExtOK p I C lab k) {m : ℕ} (hm : m < k) :
    (colsB C lab k m).card = (rowsB I lab k m).card :=
  bandSpectrum_card h.hI h.hC h.hcard (band_mem_spectrum h hm)

theorem rowsB_height (h : ExtOK p I C lab k) {m : ℕ} (hm : m < k) {y : ℕ} (hy : y < p) :
    0 ≤ height (rowsB I lab k m) (colsB C lab k m) y :=
  bandSpectrum_height h.hI h.hC h.hcard h.hbase h.hp (band_mem_spectrum h hm) y hy

theorem rowsB_subset (h : ExtOK p I C lab k) (m : ℕ) : rowsB I lab k m ⊆ Finset.range p := by
  classical
  by_cases hm : m < k
  · have := bandSpectrum_rows_subset (p := p) (I := I) (C := C)
      (fun y hy => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp (h.hI hy); omega))
      (band_mem_spectrum h hm)
    exact this
  · unfold rowsB; rw [if_neg hm]; exact Finset.empty_subset _

theorem colsB_subset (h : ExtOK p I C lab k) (m : ℕ) : colsB C lab k m ⊆ Finset.range p := by
  classical
  by_cases hm : m < k
  · intro x hx
    have hsp := band_mem_spectrum h hm
    unfold colsB at hx
    rw [if_pos hm] at hx
    unfold rowsB colsB at hsp
    rw [if_pos hm, if_pos hm] at hsp
    rcases hsp with (hb | ⟨q, hq, hb⟩) | ⟨q, hq, hqI, hb⟩
    · rw [Set.mem_singleton_iff] at hb
      have := congrArg Prod.snd hb
      simp only at this
      rw [this] at hx
      exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp (h.hC hx); omega)
    · have := congrArg Prod.snd hb
      simp only at this
      rw [this] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr h.hp
      · exact Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp (h.hC (Finset.mem_of_mem_erase hx)); omega)
    · have := congrArg Prod.snd hb
      simp only at this
      rw [this] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr h.hp
      · exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp (h.hC hx); omega)
  · unfold colsB; rw [if_neg hm]; exact Finset.empty_subset _


theorem rowsB_pos (h : ExtOK p I C lab k) {x : ℕ} (hx : x ∈ unionAt p k (rowsB I lab k)) :
    0 < x := by
  classical
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_unionAt_iff.mp hx
  have hmk : m < k := hm
  unfold rowsB at hz
  rw [if_pos hmk] at hz
  by_cases hm0 : m = 0
  · subst hm0
    simp only [bandOf, if_true, Band.rows] at hz
    have := Finset.mem_Icc.mp (h.hI hz)
    omega
  · have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
    have := h.hp
    omega

theorem colsB_pos (h : ExtOK p I C lab k) {x : ℕ} (hx : x ∈ unionAt p k (colsB C lab k)) :
    0 < x := by
  classical
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_unionAt_iff.mp hx
  have hmk : m < k := hm
  unfold colsB at hz
  rw [if_pos hmk] at hz
  by_cases hm0 : m = 0
  · subst hm0
    simp only [bandOf, if_true, Band.cols] at hz
    have := Finset.mem_Icc.mp (h.hC hz)
    omega
  · have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
    have := h.hp
    omega

theorem colsB_card_all (h : ExtOK p I C lab k) (m : ℕ) :
    (colsB C lab k m).card = (rowsB I lab k m).card := by
  classical
  by_cases hm : m < k
  · exact rowsB_card h hm
  · simp [colsB, rowsB, hm]

/-- **The profile of an exterior** with `k ≥ 1` bands: its proper rows and columns are the unions of
the rows and columns of the bands, with top label `k p`. -/
noncomputable def extProfile (h : ExtOK p I C lab k) (hk : 0 < k) :
    Profile (unionAt p k (rowsB I lab k)).card :=
  flagProfile (unionAt p k (rowsB I lab k)) (unionAt p k (colsB C lab k)) _ rfl
    (card_unionAt_eq (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k)
    (k * p) (fun x hx => mem_unionAt_lt (rowsB_subset h) hx) (Nat.mul_pos hk h.hp)
    (fun x hx => rowsB_pos h hx) (fun x hx => colsB_pos h hx)
    (union_hh h.hp (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k
      (fun m hm y hy => by
        have := rowsB_height h hm hy
        exact this))

theorem extProfile_xi_zero (h : ExtOK p I C lab k) (hk : 0 < k) :
    (extProfile h hk).xi 0 = ((k * p : ℕ) : ℤ) := by
  unfold extProfile
  rw [flagProfile_xi_zero]

end Recurrence

end SkewRestorationBash
