/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBandAdm
import SkewRestorationBash.Exit.SingleBandUnion
import SkewRestorationBash.Exit.SingleFlagProfile

/-!
# The context `K_j` of the preceding complete bands

For a parent `H` whose bands before the grid `j` are admitted, the actual connected completion `K_j`
at span `j p` of all preceding complete bands has the proper row positions `⋃_{m<j} (m p + rows_m)`
and the proper column positions `⋃_{m<j} (m p + cols_m)`, with top label `j p`, where the blocks are
the baseline lists for the first band and the band flags for the later ones.  It is the profile of
these flags.
-/

namespace SkewRestorationBash

open SkewGluing PeriodBand BandUnion

open Classical in
/-- The row block of the `m`-th band: the baseline for the first, the band flags for the later
bands before the grid `j`, and nothing after. -/
noncomputable def rowsBlock (p : ℕ) (H : Diagram) (j m : ℕ) : Finset ℕ :=
  if m < j then (if m = 0 then (baselineBoard p H).1 else (bandFlags p H m).1) else ∅

open Classical in
/-- The column block of the `m`-th band. -/
noncomputable def colsBlock (p : ℕ) (H : Diagram) (j m : ℕ) : Finset ℕ :=
  if m < j then (if m = 0 then (baselineBoard p H).2 else (bandFlags p H m).2) else ∅

theorem rowsBlock_subset (p : ℕ) (H : Diagram) (j m : ℕ) : rowsBlock p H j m ⊆ Finset.range p := by
  classical
  unfold rowsBlock
  split_ifs
  · exact (baselineBoard_subset p H).1.trans fun x hx => by
      have := Finset.mem_Icc.mp hx; exact Finset.mem_range.mpr (by omega)
  · exact bandFlags_rows_subset p H m
  · exact Finset.empty_subset _

theorem colsBlock_subset (p : ℕ) (H : Diagram) (j m : ℕ) : colsBlock p H j m ⊆ Finset.range p := by
  classical
  unfold colsBlock
  split_ifs
  · exact (baselineBoard_subset p H).2.trans fun x hx => by
      have := Finset.mem_Icc.mp hx; exact Finset.mem_range.mpr (by omega)
  · exact bandFlags_cols_subset p H m
  · exact Finset.empty_subset _

/-- Every block of an admitted sequence has equal numbers of rows and columns. -/
theorem blocks_balanced {p : ℕ} {H : Diagram} {j : ℕ} (hadm : BandsAdmitted p H j) (m : ℕ) :
    (colsBlock p H j m).card = (rowsBlock p H j m).card := by
  classical
  obtain ⟨hbase, hmem⟩ := hadm
  unfold colsBlock rowsBlock
  by_cases hmj : m < j
  · by_cases hm0 : m = 0
    · simp only [if_pos hmj, if_pos hm0]; exact hbase.1.symm
    · simp only [if_pos hmj, if_neg hm0]
      exact bandSpectrum_card (baselineBoard_subset p H).1 (baselineBoard_subset p H).2 hbase.1
        (hmem m (by omega) hmj)
  · simp [hmj]

/-- Every block of an admitted sequence has nonnegative local height. -/
theorem blocks_height {p : ℕ} (hp : 0 < p) {H : Diagram} {j : ℕ} (hadm : BandsAdmitted p H j)
    (m : ℕ) (hm : m < j) (y : ℕ) (hy : y < p) :
    0 ≤ height (rowsBlock p H j m) (colsBlock p H j m) y := by
  classical
  obtain ⟨hbase, hmem⟩ := hadm
  unfold rowsBlock colsBlock
  by_cases hm0 : m = 0
  · simp only [if_pos hm, if_pos hm0]; exact hbase.2.1 y hy
  · simp only [if_pos hm, if_neg hm0]
    exact bandSpectrum_height (baselineBoard_subset p H).1 (baselineBoard_subset p H).2 hbase.1
      hbase.2.1 hp (hmem m (by omega) hm) y hy

theorem mem_unionAt_iff {p j x : ℕ} {I : ℕ → Finset ℕ} :
    x ∈ unionAt p j I ↔ ∃ m, m < j ∧ ∃ z ∈ I m, z + m * p = x := by
  unfold unionAt
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

/-- The rows of the context are positive. -/
theorem context_rows_pos {p : ℕ} (hp : 0 < p) (H : Diagram) (j : ℕ) {x : ℕ}
    (hx : x ∈ unionAt p j (rowsBlock p H j)) : 0 < x := by
  classical
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_unionAt_iff.mp hx
  unfold rowsBlock at hz
  rw [if_pos hm] at hz
  by_cases hm0 : m = 0
  · rw [if_pos hm0] at hz
    have := Finset.mem_Icc.mp ((baselineBoard_subset p H).1 hz)
    omega
  · have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
    omega

/-- The columns of the context are positive. -/
theorem context_cols_pos {p : ℕ} (hp : 0 < p) (H : Diagram) (j : ℕ) {x : ℕ}
    (hx : x ∈ unionAt p j (colsBlock p H j)) : 0 < x := by
  classical
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_unionAt_iff.mp hx
  unfold colsBlock at hz
  rw [if_pos hm] at hz
  by_cases hm0 : m = 0
  · rw [if_pos hm0] at hz
    have := Finset.mem_Icc.mp ((baselineBoard_subset p H).2 hz)
    omega
  · have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
    omega

/-- The preceding bands of `H` before the grid `j` are *weakly feasible*: each block of rows and
columns is balanced and has nonnegative height at every position of its period. -/
def BandsFeasible (p : ℕ) (H : Diagram) (j : ℕ) : Prop :=
  (∀ m, m < j → (colsBlock p H j m).card = (rowsBlock p H j m).card) ∧
    ∀ m, m < j → ∀ y, y < p → 0 ≤ height (rowsBlock p H j m) (colsBlock p H j m) y

/-- Admitted bands are weakly feasible: the baseline conditions and the band spectrum give the
balance and the height of every preceding block. -/
theorem BandsAdmitted.feasible {p : ℕ} {H : Diagram} {j : ℕ} (hadm : BandsAdmitted p H j) :
    BandsFeasible p H j := by
  refine ⟨fun m _ => blocks_balanced hadm m, fun m hm y hy => ?_⟩
  have hp : 0 < p := by omega
  exact blocks_height hp hadm m hm y hy

theorem BandsFeasible.balanced {p : ℕ} {H : Diagram} {j : ℕ} (h : BandsFeasible p H j) (m : ℕ) :
    (colsBlock p H j m).card = (rowsBlock p H j m).card := by
  classical
  by_cases hm : m < j
  · exact h.1 m hm
  · simp [colsBlock, rowsBlock, hm]

/-- The flag profile of the context `K_j`: the profile whose proper rows and columns are the unions
of the blocks of the preceding bands, with top label `j p`. -/
noncomputable def contextProfile {p : ℕ} (hp : 0 < p) {H : Diagram} {j : ℕ} (hj : 0 < j)
    (hfeas : BandsFeasible p H j) : Profile (unionAt p j (rowsBlock p H j)).card :=
  flagProfile (unionAt p j (rowsBlock p H j)) (unionAt p j (colsBlock p H j)) _ rfl
    (card_unionAt_eq (rowsBlock_subset p H j) (colsBlock_subset p H j) hfeas.balanced j)
    (j * p) (fun x hx => mem_unionAt_lt (rowsBlock_subset p H j) hx) (Nat.mul_pos hj hp)
    (fun x hx => context_rows_pos hp H j hx) (fun x hx => context_cols_pos hp H j hx)
    (union_hh hp (rowsBlock_subset p H j) (colsBlock_subset p H j) hfeas.balanced j
      (fun m hm y hy => hfeas.2 m hm y hy))

end SkewRestorationBash
