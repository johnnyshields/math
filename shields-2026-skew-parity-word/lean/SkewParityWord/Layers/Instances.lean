/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers.Residual
import SkewParityWord.Layers.Runs
import SkewParityWord.Layers.Equal

/-!
# Non-vacuity instances for «Run sizes and maximizing deletions»

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`): concrete flag pairs on which the hypotheses of `prop:rank-cut`, `eq:runs` and
`eq:max-sum` are met with nontrivial content.

`exRow2` is a single row of length `2` in the frame `[0, 2]`: `X = {2}`, `Y = {0}`.  Its target is
`{3, 4, 5}`, its displacements are `(3, 2, 1)`, and its ideal is the six intervals
`[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- A single row of length `2`: flags `X = {2}`, `Y = {0}` in the frame `[0, 2]`. -/
def exRow2 : FlagPair 2 1 :=
  FlagPair.ofHeights {2} {0} (by decide) (by decide) rfl rfl (by
    intro j
    unfold hgt
    by_cases h0 : j < 2
    · have h1 : ({2} : Finset ℕ).filter (· ≤ j) = ∅ := by
        ext x; simp; omega
      have h2 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      rw [h1, h2]; simp
    · have h1 : ({2} : Finset ℕ).filter (· ≤ j) = {2} := by
        ext x; simp; omega
      have h2 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

theorem exRow2_target : exRow2.target = {3, 4, 5} := by decide

theorem exRow2_disp (i : ℕ) (hi : i ≤ 2) : exRow2.disp i = 3 - i := by
  refine FlagPair.disp_eq_of_target (e := fun i ↦ 3 - i) (fun i hi ↦ by omega) exRow2 ?_ i hi
  rw [exRow2_target]
  decide

theorem exRow2_ideal : exRow2.ideal = idealOfDisp 2 (fun i ↦ 3 - i) := by
  rw [exRow2.ideal_eq_idealOfDisp]
  unfold idealOfDisp
  exact Finset.biUnion_congr rfl fun i hi ↦ by
    rw [exRow2_disp i (by simpa [Nat.lt_succ_iff] using hi)]

theorem exRow2_ideal_eq : exRow2.ideal = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} := by
  rw [exRow2_ideal]
  decide

theorem exRow2_layerStarts (j : ℕ) :
    exRow2.layerStarts j = (range 3).filter fun i ↦ j ≤ 3 - i := by
  unfold FlagPair.layerStarts
  refine Finset.filter_congr fun i hi ↦ ?_
  rw [exRow2_disp i (by simpa [Nat.lt_succ_iff] using hi)]

theorem exRow2_layerStarts_one : exRow2.layerStarts 1 = {0, 1, 2} := by
  rw [exRow2_layerStarts]; decide

theorem exRow2_layerStarts_two : exRow2.layerStarts 2 = {0, 1} := by
  rw [exRow2_layerStarts]; decide

theorem exRow2_layerStarts_three : exRow2.layerStarts 3 = {0} := by
  rw [exRow2_layerStarts]; decide

/-- The full character of `exRow2` at the word `OOOEEO`: the three singletons in any order, the two
length-two intervals in any order, then the length-three interval. -/
theorem exRow2_C : exRow2.C [Letter.O, Letter.O, Letter.O, Letter.E, Letter.E, Letter.O] = 12 := by
  unfold FlagPair.C
  rw [exRow2_target]
  decide +kernel

theorem exRow2_gamma_one : exRow2.gamma 1 = [Letter.O, Letter.O, Letter.O] := by
  simp [FlagPair.gamma, exRow2_layerStarts_one]

/-- **No consumer here:** a non-vacuity witness for `FlagPair.gamma` on `exRow2`. -/
theorem exRow2_gamma_three :
    exRow2.gamma 3 = [Letter.O, Letter.O, Letter.O, Letter.E, Letter.E, Letter.O] := by
  simp [FlagPair.gamma, List.range_succ, exRow2_layerStarts_one, exRow2_layerStarts_two,
    exRow2_layerStarts_three]


/-! ## `prop:rank-cut` -/

theorem exRow2_cutTarget_one : exRow2.cutTarget 1 = {2, 3} := by
  have : exRow2.cutTarget 1 = (range 2).image fun i ↦ 2 * i + (3 - i - 1) := by
    unfold FlagPair.cutTarget
    refine Finset.image_congr fun i hi ↦ ?_
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    rw [exRow2_disp i (by omega)]
  rw [this]
  decide

/-- **No consumer here:** a non-vacuity witness for `FlagPair.cutTarget` at `k = 0`. -/
theorem exRow2_cutTarget_zero : exRow2.cutTarget 0 = exRow2.target := by
  rw [exRow2.target_eq_image_disp]
  rfl

/-- A weak flag pair in the shortened frame `[0, 1]` with target `B^{(1)}`: a single row of
length `1`. -/
def exRow1 : FlagPair 1 1 :=
  FlagPair.ofHeights {1} {0} (by decide) (by decide) rfl rfl (by
    intro j
    unfold hgt
    by_cases h0 : j < 1
    · have h1 : ({1} : Finset ℕ).filter (· ≤ j) = ∅ := by
        ext x; simp; omega
      have h2 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      rw [h1, h2]; simp
    · have h1 : ({1} : Finset ℕ).filter (· ≤ j) = {1} := by
        ext x; simp; omega
      have h2 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

theorem exRow1_target : exRow1.target = {2, 3} := by decide

/-- `prop:rank-cut`, `eq:rank-cut` at `k = 1`, `w = EEO`: both sides are computed, `12 = 3! · 2`.

**No consumer here:** a non-vacuity witness for `prop:rank-cut` and `eq:rank-cut`. -/
theorem exRow2_rank_cut_instance :
    exRow2.C (exRow2.gamma 1 ++ [Letter.E, Letter.E, Letter.O]) = 12 ∧
      (∏ a ∈ range 1, (exRow2.layerStarts (a + 1)).card.factorial) = 6 ∧
      histCount (sigmaWord 1 [Letter.E, Letter.E, Letter.O]) (ground (2 - 1))
        (exRow2.cutTarget 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exRow2_gamma_one]
    exact exRow2_C
  · simp only [range_one, prod_singleton, zero_add, exRow2_layerStarts_one]
    decide
  · rw [exRow2_cutTarget_one]
    simp only [sigmaWord]
    decide +kernel

/-- The equation `eq:rank-cut` at `k = 1` on `exRow2`, with both sides evaluated. -/
example : exRow2.C (exRow2.gamma 1 ++ [Letter.E, Letter.E, Letter.O]) = 6 * 2 := by
  obtain ⟨-, h2, h3⟩ := exRow2_rank_cut_instance
  have := exRow2.rank_cut 1 [Letter.E, Letter.E, Letter.O]
  rw [h2, h3] at this
  exact this

/-- `prop:rank-cut`, first sentence, at `k = 1`: the shortened target `{2, 3}` is the target of the
weak flag pair `exRow1` in `[0, 1]`. -/
example : ∃ (r' : ℕ) (G : FlagPair (2 - 1) r'), G.target = exRow2.cutTarget 1 :=
  exRow2.cutTarget_weak 1

example : exRow1.target = exRow2.cutTarget 1 := by rw [exRow1_target, exRow2_cutTarget_one]

/-- `prop:rank-cut`, last sentence at `k = 0`: the area drops from `2` to `1`.

**No consumer here:** a non-vacuity witness for the area clause of `prop:rank-cut`. -/
theorem exRow2_area : exRow2.area = 2 := by
  rw [exRow2.area_eq]
  simp [Finset.sum_range_succ, exRow2_disp]

/-- **No consumer here:** a non-vacuity witness for the area clause of `prop:rank-cut`. -/
theorem exRow1_area : exRow1.area = 1 := by
  rw [exRow1.area_eq]
  have hd : ∀ i ≤ 1, exRow1.disp i = 2 - i := by
    refine FlagPair.disp_eq_of_target (e := fun i ↦ 2 - i) (fun i hi ↦ by omega) exRow1 ?_
    rw [exRow1_target]
    decide
  simp [Finset.sum_range_succ, hd]

example : exRow1.area < exRow2.area := by
  have := exRow2.cut_area_lt (k := 0) (by decide) exRow2 exRow1 (by rw [exRow2_cutTarget_zero])
    (by rw [exRow1_target, show exRow2.cutTarget (0 + 1) = exRow2.cutTarget 1 from rfl,
      exRow2_cutTarget_one])
    (by rw [exRow2_area]; decide)
  exact this

/-! ## The greedy blocks -/

/-- **No consumer here:** a non-vacuity witness for `FlagPair.greedy_block` on `exRow2`. -/
theorem exRow2_greedy_card : (exRow2.layerStarts (0 + 1)).card = 3 := by
  rw [zero_add, exRow2_layerStarts_one]
  decide

/-- The greedy block at `k = 0`: the first block of `O`'s has length exactly `3 = |A_1|`; `OOOO`
is not an admissible prefix. -/
example : ¬ exRow2.IsPrefix (exRow2.gamma 0 ++ List.replicate 4 (layerColor (0 + 1))) := fun h ↦ by
  have := (exRow2.greedy_block 0).2 4 h
  rw [exRow2_greedy_card] at this
  omega

example : exRow2.IsPrefix (exRow2.gamma (0 + 1)) := (exRow2.greedy_block 0).1


/-! ## `eq:runs` -/

theorem exRow2_heads : Paths.heads ({0, 1, 2} : Finset ℕ) {0, 1} = {0} := by decide

theorem exRow2_csize : Paths.csize ({0, 1, 2} : Finset ℕ) {0, 1} 0 = 3 := by decide

/-- The graph on `A_1 = {0, 1, 2}` with edges `0 — 1`, `1 — 2` (one for each element of
`A_2 = {0, 1}`) is a single path of size `3`. -/
theorem exRow2_runSizes : Paths.runSizes ({0, 1, 2} : Finset ℕ) {0, 1} = [3] := by
  unfold Paths.runSizes Paths.sortedHeads
  rw [exRow2_heads]
  simp [exRow2_csize]

theorem exRow2_tau : Paths.tau ({0, 1, 2} : Finset ℕ) {0, 1} 3 = 1 := by
  rw [Paths.tau_eq_iff (by decide) (by decide)]
  simp [Paths.prefSum, exRow2_runSizes]

/-- `eq:runs` at `j = 1`, `k = 3`: the maximum next block of `E`'s after three `O`'s is
`3 - 1 = 2`, and a block of three is not possible.

**No consumer here:** a non-vacuity witness for `eq:runs` on `exRow2`. -/
theorem exRow2_maxBlock : exRow2.maxBlock 0 3 = 2 := by
  have hk : 3 ≤ (exRow2.layerStarts (0 + 1)).card := by
    rw [zero_add, exRow2_layerStarts_one]
    decide
  rw [exRow2.maxBlock_eq 0 3 hk, zero_add, exRow2_layerStarts_one, show 0 + 2 = 2 from rfl,
    exRow2_layerStarts_two, exRow2_tau]

example : (∃ w : List Letter, exRow2.C (exRow2.gamma 0 ++ List.replicate 3 (layerColor (0 + 1)) ++
    List.replicate 2 (layerColor (0 + 2)) ++ w) ≠ 0) ∧
    ¬ ∃ w : List Letter, exRow2.C (exRow2.gamma 0 ++ List.replicate 3 (layerColor (0 + 1)) ++
      List.replicate 3 (layerColor (0 + 2)) ++ w) ≠ 0 := by
  have hk : 3 ≤ (exRow2.layerStarts (0 + 1)).card := by
    rw [zero_add, exRow2_layerStarts_one]
    decide
  have h := exRow2.isGreatest_maxBlock 0 3 hk
  rw [zero_add, exRow2_layerStarts_one, show 0 + 2 = 2 from rfl, exRow2_layerStarts_two,
    exRow2_tau] at h
  refine ⟨h.1, fun hw ↦ ?_⟩
  have := h.2 hw
  omega

/-- A graph with several components: `A_j = {0, …, 6}` and edges for `{0, 1, 2, 4}` give paths
of sizes `4, 2, 1`, and the largest number of induced edges on `k` vertices is
`k - min{t : l_1 + ⋯ + l_t ≥ k}` for `k = 1, …, 7`.

**No consumer here:** a non-vacuity witness for `eq:runs`. -/
theorem paths_instance :
    (fun k ↦ ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard k).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ)))) 0 = 0 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 1).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 0 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 2).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 1 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 4).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 3 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 5).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 3 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 6).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 4 ∧
    ((({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 7).sup
      (Paths.edgesIn ({0, 1, 2, 4} : Finset ℕ))) = 4 := by
  decide +kernel


theorem paths_heads :
    Paths.heads ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} = {0, 4, 6} := by decide

theorem paths_csize :
    Paths.csize ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 0 = 4 ∧
    Paths.csize ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 4 = 2 ∧
    Paths.csize ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 6 = 1 := by decide

/-- The component sizes in decreasing order are `4, 2, 1`. -/
theorem paths_runSizes :
    Paths.runSizes ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} = [4, 2, 1] := by
  obtain ⟨c0, c4, c6⟩ := paths_csize
  set V : Finset ℕ := {0, 1, 2, 3, 4, 5, 6}
  set W : Finset ℕ := {0, 1, 2, 4}
  have hperm : (Paths.sortedHeads V W).Perm [0, 4, 6] := by
    refine Paths.sortedHeads_perm.trans ?_
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (by decide) ?_
    rw [Finset.toList_toFinset, paths_heads]
    decide
  have hsorted : Paths.sortedHeads V W = [0, 4, 6] := by
    refine List.Perm.eq_of_pairwise ?_ Paths.sortedHeads_pairwise ?_ hperm
    · intro a b ha hb h1 h2
      have ha' : a ∈ [0, 4, 6] := hperm.subset ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb
      rcases ha' with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all
    · simp [c0, c4, c6]
  unfold Paths.runSizes
  rw [hsorted]
  simp [c0, c4, c6]

/-- **No consumer here:** a non-vacuity witness for `eq:runs`. -/
theorem paths_tau :
    Paths.tau ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 4 = 1 ∧
    Paths.tau ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 5 = 2 ∧
    Paths.tau ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 6 = 2 ∧
    Paths.tau ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) {0, 1, 2, 4} 7 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Paths.tau_eq_iff (by decide) (by decide)]
    simp [Paths.prefSum, paths_runSizes]


/-! ## `eq:max-sum` -/

instance : DecidableRel Ivl.ssub := fun a b ↦
  inferInstanceAs (Decidable ((b.1 ≤ a.1 ∧ a.1 + a.2 ≤ b.1 + b.2) ∧ a ≠ b))

theorem exRow2_maxOf_O : maxOf exRow2.ideal Letter.O = {(0, 3)} := by
  rw [exRow2_ideal_eq]
  have key : ∀ x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset Ivl),
      (x.color = Letter.O ∧ ∀ y ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset Ivl),
        ¬ Ivl.ssub x y) ↔ x = (0, 3) := by decide
  ext x
  rw [mem_maxOf, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h⟩
    exact (key x hx).1 h
  · rintro rfl
    exact ⟨by decide, (key _ (by decide)).2 rfl⟩

theorem covers_eq_filter (J : Finset Ivl) (x : Ivl) :
    covers J x = J.filter fun y : Ivl ↦ y.2 = x.2 + 1 ∧ y.1 ≤ x.1 ∧ x.1 ≤ y.1 + 1 := by
  ext y
  simp [mem_covers]

/-- After removing the maximal `O`-interval `[0, 2]`, the available `E`-intervals are
`[0, 1]` and `[1, 2]`. -/
theorem exRow2_avail : avail exRow2.ideal Letter.E {(0, 3)} = {(0, 2), (1, 2)} := by
  rw [exRow2_ideal_eq]
  have key : ∀ x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset Ivl),
      (x.color = Letter.E ∧
        (({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset Ivl).filter
          fun y : Ivl ↦ y.2 = x.2 + 1 ∧ y.1 ≤ x.1 ∧ x.1 ≤ y.1 + 1) ⊆ {(0, 3)}) ↔
        x ∈ ({(0, 2), (1, 2)} : Finset Ivl) := by decide
  ext x
  rw [mem_avail, covers_eq_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact (key x hx).1 h
  · intro hx
    have hxJ : x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset Ivl) := by
      revert hx; revert x; decide
    exact ⟨hxJ, (key x hxJ).2 hx⟩

theorem exRow2_mVal : mVal exRow2.ideal Letter.O {(0, 3)} = 2 := by
  have hS : ({(0, 3)} : Finset Ivl) ⊆ maxOf exRow2.ideal Letter.O := by
    rw [exRow2_maxOf_O]
  have := card_avail_eq_mVal exRow2.ideal_isIvlIdeal hS
  rw [Letter.swap] at this
  rw [← this, exRow2_avail]
  rfl

theorem exRow2_mMax : mMax exRow2.ideal Letter.O 1 = 2 := by
  unfold mMax
  rw [exRow2_maxOf_O]
  have : (({(0, 3)} : Finset Ivl).powersetCard 1) = {{(0, 3)}} := by decide
  rw [this, Finset.sup_singleton, exRow2_mVal]

theorem exRow2_resid : resid exRow2.ideal Letter.O {(0, 3)} = {(0, 1), (1, 1), (2, 1)} := by
  unfold resid
  rw [Letter.swap, exRow2_avail, exRow2_ideal_eq]
  decide

/-- **No consumer here:** a non-vacuity witness for `eq:max-sum` on `exRow2`. -/
theorem exRow2_maxSum_filter : maximizers exRow2.ideal Letter.O 1 = {{(0, 3)}} := by
  unfold maximizers
  rw [exRow2_maxOf_O, exRow2_mMax]
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hS, hc⟩, hM⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc
    have := Finset.singleton_subset_iff.1 hS
    rw [Finset.mem_singleton] at this
    rw [this]
  · rintro rfl
    exact ⟨⟨subset_rfl, rfl⟩, exRow2_mVal⟩

/-- `eq:max-sum` on `exRow2` with `a = O`, `k = 1`, `v = OOO`: `m(1) = 2`, one maximizing set, and
`12 = 1! · 2! · 6`.

**No consumer here:** a non-vacuity witness for `eq:max-sum`. -/
theorem exRow2_max_sum_instance :
    mMax exRow2.ideal Letter.O 1 = 2 ∧
    exRow2.C ([Letter.O, Letter.O, Letter.O] ++ List.replicate 2 Letter.E ++
      List.replicate 1 Letter.O) = 12 ∧
    histCount [Letter.O, Letter.O, Letter.O] (ground 2)
      (stateOfIdeal 2 (resid exRow2.ideal Letter.O {(0, 3)})) = 6 := by
  refine ⟨exRow2_mMax, ?_, ?_⟩
  · exact exRow2_C
  · rw [exRow2_resid]
    decide +kernel

/-- The identity `eq:max-sum` on `exRow2`: the left side is `12`, the right side `1! · 2! · 6`. -/
example : exRow2.C ([Letter.O, Letter.O, Letter.O] ++ List.replicate 2 Letter.E ++
    List.replicate 1 Letter.O) = 1 * 2 * 6 := by
  obtain ⟨-, -, h3⟩ := exRow2_max_sum_instance
  have := exRow2.max_sum Letter.O 1 [Letter.O, Letter.O, Letter.O]
  rw [exRow2_maxSum_filter, Finset.sum_singleton, exRow2_mMax, h3] at this
  simpa [Nat.factorial, Letter.swap] using this


/-! ## Ordinarily equal sources -/

/-- **No consumer here:** a helper for the non-vacuity witnesses of `eq:max-sum` below. -/
theorem hgt_nonneg_of_counts (X Y : Finset ℕ) (N : ℕ) (hX : X ⊆ range (N + 1))
    (hY : Y ⊆ range (N + 1)) (h : ∀ j ≤ N, (X.filter (· ≤ j)).card ≤ (Y.filter (· ≤ j)).card)
    (hc : X.card = Y.card) (j : ℕ) : 0 ≤ hgt X Y j := by
  unfold hgt
  by_cases hj : j ≤ N
  · have := h j hj
    omega
  · have e1 : X.filter (· ≤ j) = X := Finset.filter_true_of_mem fun x hx ↦ by
      have := Finset.mem_range.1 (hX hx)
      omega
    have e2 : Y.filter (· ≤ j) = Y := Finset.filter_true_of_mem fun x hx ↦ by
      have := Finset.mem_range.1 (hY hx)
      omega
    rw [e1, e2]
    omega

/-- Two distinct flag pairs in the frame `[0, 3]` with two rows: `X = {1, 3}, Y = {0, 1}`. -/
def exRows : FlagPair 3 2 :=
  FlagPair.ofHeights {1, 3} {0, 1} (by decide) (by decide) rfl rfl
    (hgt_nonneg_of_counts _ _ 3 (by decide) (by decide) (by decide) rfl)

/-- The half-turn of `exRows`: `X = {2, 3}, Y = {0, 2}`. -/
def exRowsTurn : FlagPair 3 2 :=
  FlagPair.ofHeights {2, 3} {0, 2} (by decide) (by decide) rfl rfl
    (hgt_nonneg_of_counts _ _ 3 (by decide) (by decide) (by decide) rfl)

theorem orderEmb_pair (a b : ℕ) (hab : a < b) (h : ({a, b} : Finset ℕ).card = 2) (i : Fin 2) :
    ({a, b} : Finset ℕ).orderEmbOfFin h i = ![a, b] i := by
  have := Finset.orderEmbOfFin_unique (s := ({a, b} : Finset ℕ)) h (f := ![a, b])
    (fun x ↦ by fin_cases x <;> simp) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  exact (congrFun this i).symm

theorem exRows_s : exRows.s = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 := by
  have x0 : exRows.x 0 = 1 := orderEmb_pair 1 3 (by omega) (by decide) 0
  have x1 : exRows.x 1 = 3 := orderEmb_pair 1 3 (by omega) (by decide) 1
  have y0 : exRows.y 0 = 0 := orderEmb_pair 0 1 (by omega) (by decide) 0
  have y1 : exRows.y 1 = 1 := orderEmb_pair 0 1 (by omega) (by decide) 1
  unfold FlagPair.s
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, x0, x1, y0, y1]
  simp [hh]

theorem exRowsTurn_s : exRowsTurn.s = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 := by
  have x0 : exRowsTurn.x 0 = 2 := orderEmb_pair 2 3 (by omega) (by decide) 0
  have x1 : exRowsTurn.x 1 = 3 := orderEmb_pair 2 3 (by omega) (by decide) 1
  have y0 : exRowsTurn.y 0 = 0 := orderEmb_pair 0 2 (by omega) (by decide) 0
  have y1 : exRowsTurn.y 1 = 2 := orderEmb_pair 0 2 (by omega) (by decide) 1
  unfold FlagPair.s
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, x0, x1, y0, y1]
  simp [hh]
  ring

/-- **No consumer here:** a non-vacuity witness for `eq:max-sum`: the two pairs differ in `X`. -/
theorem exRows_ne_exRowsTurn : exRows.X ≠ exRowsTurn.X := by decide

/-- `prop:rank-cut`, second sentence, on the distinct ordinarily equal pair `exRows, exRowsTurn` at
`k = 1`.

**No consumer here:** a non-vacuity witness for `FlagPair.cut_s_eq`. -/
theorem exRows_cut_s_eq : ∃ (r₁ : ℕ) (G G' : FlagPair (3 - 1) r₁),
    G.target = exRows.cutTarget 1 ∧ G'.target = exRowsTurn.cutTarget 1 ∧ G.s = G'.s :=
  FlagPair.cut_s_eq exRows exRowsTurn (exRows_s.trans exRowsTurn_s.symm) (by decide)


/-! ## Unique maximizers on the pair `exRows, exRowsTurn` -/

/-- **No consumer here:** a helper for the non-vacuity witnesses of `eq:max-sum` below. -/
theorem filter_maxSum_of_maxOf_singleton (J : Finset Ivl) (a : Letter) (x : Ivl)
    (h : maxOf J a = {x}) :
    maximizers J a 1 = {{x}} := by
  unfold maximizers
  have h1 : ({x} : Finset Ivl).powersetCard 1 = {{x}} := by
    rw [Finset.powersetCard_one]
    simp
  have h2 : mMax J a 1 = mVal J a {x} := by
    unfold mMax
    rw [h, h1, Finset.sup_singleton]
  rw [h, h1, Finset.filter_singleton, h2]
  simp

theorem exRows_target : exRows.target = {2, 5, 6, 7} := by decide

theorem exRowsTurn_target : exRowsTurn.target = {3, 4, 6, 7} := by decide

theorem exRows_ideal_eq : exRows.ideal =
    {(0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} := by
  have hd : ∀ i ≤ 3, exRows.disp i = [2, 3, 2, 1].getD i 0 := by
    refine FlagPair.disp_eq_of_target (e := fun i ↦ [2, 3, 2, 1].getD i 0)
      (fun i hi ↦ by interval_cases i <;> decide) exRows ?_
    rw [exRows_target]
    decide
  rw [exRows.ideal_eq_idealOfDisp]
  have : idealOfDisp 3 exRows.disp = idealOfDisp 3 (fun i ↦ [2, 3, 2, 1].getD i 0) := by
    unfold idealOfDisp
    exact Finset.biUnion_congr rfl fun i hi ↦ by
      rw [hd i (by simpa [Nat.lt_succ_iff] using hi)]
  rw [this]
  decide

theorem exRowsTurn_ideal_eq : exRowsTurn.ideal =
    {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} := by
  have hd : ∀ i ≤ 3, exRowsTurn.disp i = [3, 2, 2, 1].getD i 0 := by
    refine FlagPair.disp_eq_of_target (e := fun i ↦ [3, 2, 2, 1].getD i 0)
      (fun i hi ↦ by interval_cases i <;> decide) exRowsTurn ?_
    rw [exRowsTurn_target]
    decide
  rw [exRowsTurn.ideal_eq_idealOfDisp]
  have : idealOfDisp 3 exRowsTurn.disp = idealOfDisp 3 (fun i ↦ [3, 2, 2, 1].getD i 0) := by
    unfold idealOfDisp
    exact Finset.biUnion_congr rfl fun i hi ↦ by
      rw [hd i (by simpa [Nat.lt_succ_iff] using hi)]
  rw [this]
  decide

/-- **No consumer here:** a non-vacuity witness for `eq:max-sum` on `exRows`. -/
theorem exRows_maxOf_O : maxOf exRows.ideal Letter.O = {(1, 3)} := by
  rw [exRows_ideal_eq]
  have key : ∀ x ∈ ({(0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} :
      Finset Ivl), (x.color = Letter.O ∧ ∀ y ∈ ({(0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 1),
        (2, 2), (3, 1)} : Finset Ivl), ¬ Ivl.ssub x y) ↔ x = (1, 3) := by decide
  ext x
  rw [mem_maxOf, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h⟩
    exact (key x hx).1 h
  · rintro rfl
    exact ⟨by decide, (key _ (by decide)).2 rfl⟩

/-- **No consumer here:** a non-vacuity witness for `eq:max-sum` on `exRowsTurn`. -/
theorem exRowsTurn_maxOf_O : maxOf exRowsTurn.ideal Letter.O = {(0, 3)} := by
  rw [exRowsTurn_ideal_eq]
  have key : ∀ x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} :
      Finset Ivl), (x.color = Letter.O ∧ ∀ y ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1),
        (2, 2), (3, 1)} : Finset Ivl), ¬ Ivl.ssub x y) ↔ x = (0, 3) := by decide
  ext x
  rw [mem_maxOf, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h⟩
    exact (key x hx).1 h
  · rintro rfl
    exact ⟨by decide, (key _ (by decide)).2 rfl⟩

/-- **No consumer here:** a non-vacuity witness for `eq:max-sum`: two pairs with the same character.
-/
theorem exRows_exRowsTurn_C (w : List Letter) : exRows.C w = exRowsTurn.C w :=
  (parity_criterion exRows exRowsTurn).1 (exRows_s.trans exRowsTurn_s.symm) w

/-- `max_sum_unique` on the distinct equal-character pair `exRows, exRowsTurn`, `a = O`, `k = 1`:
each has the single maximizing set `{[1,3]}` resp. `{[0,2]}`. -/
example (v : List Letter) :
    histCount v (ground 3) (stateOfIdeal 3 (resid exRows.ideal Letter.O {(1, 3)})) =
      histCount v (ground 3) (stateOfIdeal 3 (resid exRowsTurn.ideal Letter.O {(0, 3)})) :=
  FlagPair.max_sum_unique exRows exRowsTurn exRows_exRowsTurn_C Letter.O 1
    (filter_maxSum_of_maxOf_singleton _ _ _ exRows_maxOf_O)
    (filter_maxSum_of_maxOf_singleton _ _ _ exRowsTurn_maxOf_O) v

example : ∃ (r₁ : ℕ) (G G' : FlagPair 3 r₁),
    G.target = stateOfIdeal 3 (resid exRows.ideal Letter.O {(1, 3)}) ∧
    G'.target = stateOfIdeal 3 (resid exRowsTurn.ideal Letter.O {(0, 3)}) ∧ G.s = G'.s :=
  FlagPair.max_sum_unique_s exRows exRowsTurn exRows_exRowsTurn_C Letter.O 1
    (filter_maxSum_of_maxOf_singleton _ _ _ exRows_maxOf_O)
    (filter_maxSum_of_maxOf_singleton _ _ _ exRowsTurn_maxOf_O)

end SkewParityWord
