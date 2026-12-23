/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Examples
import SkewRibbonCuts.ObstructionFitted
import SkewRibbonCuts.Obstruction
import SkewRibbonCuts.InsertionCount
import SkewRibbonCuts.CommonInner

/-!
# Instances of the obstruction, contacts, insertion and `common_inner_full`

A concrete instance in which the hypotheses of `obstruction`, `obstruction_fitted`, `contacts` and
`insertion` hold together: `d = 4`, `n = 3`, `F = {1, 5, 6, 8, 9}`, `H = {1, 4, 5, 6, 9}` of weight `12`.
The words agree off the `4`-grid, the samples are the half-turns `{2}`, `{1}`, their only birth is `1`,
and the windows `Z_0 = 100`, `Z_1 = 110` differ, so `FirstDiffBirth 4 3 F H 1`; the odd word
`γ = (0, 1, 0, -1)` on `ℤ/4` of least period `4` gives `F_i - F_{12-i}` off the grid (`HasProfile 4 12 F`).
The inventories of `F` and `H` differ, as `prop:obstruction` predicts: the three-part `B = {1, 2, 5}` (the
fitted triple `r = 2`, `v = 1`, `u = 0`) gives the whole counts `2` and `0` at `{4} ⊔ B`.

The second part reads off `common_inner_full` for `F = K ∘ K`, `H = K* ∘ K` with `K = 01`, the pair of
weight nine.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace Examples

/-- `F` of the `d = 4`, `n = 3` instance, weight `12`. -/
def obsF : Finset ℕ := {1, 5, 6, 8, 9}

/-- `H` of the instance. -/
def obsH : Finset ℕ := {1, 4, 5, 6, 9}

/-- The odd word of least period `4` on `ℤ/4`. -/
def obsGamma : ZMod 4 → ℤ := ![0, 1, 0, -1]

lemma obs_samples : sampleCuts 4 3 obsF = {2} ∧ sampleCuts 4 3 obsH = {1} := by
  exact ⟨by unfold obsF; decide, by unfold obsH; decide⟩

lemma obs_births : births ({2} : Finset ℕ) {1} 2 = {1} := by
  rw [births_eq_birthsC]; decide +kernel

lemma obs_liftHyp : LiftHyp 4 3 obsF obsH where
  hd := by norm_num
  hn := by norm_num
  hF := by unfold obsF; decide
  hH := by unfold obsH; decide
  agree := by
    have h : ∀ x < 4 * 3, 0 < x → ¬ 4 ∣ x → (x ∈ obsF ↔ x ∈ obsH) := by
      unfold obsF obsH; decide
    exact fun x hx0 hx1 hnd => h x hx1 hx0 hnd
  inv := by
    rw [obs_samples.1, obs_samples.2]
    apply G_eq_of_gaps
    decide +kernel

lemma obs_firstDiff : FirstDiffBirth 4 3 obsF obsH 1 := by
  rw [FirstDiffBirth, obs_samples.1, obs_samples.2, show 3 - 1 = 2 from rfl, obs_births]
  refine ⟨by decide, ?_, by decide⟩
  unfold obsF; decide

lemma obs_profileWord : ProfileWord 4 12 obsF obsGamma := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro e h0 h1
    interval_cases e
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩
  · have h : ∀ i < 12, 0 < i → ¬ 4 ∣ i → bit obsF i - bit obsF (12 - i) = obsGamma (i : ZMod 4) := by
      unfold bit obsF; decide +kernel
    exact fun i h0 h1 h2 => h i h1 h0 h2

lemma obs_hasProfile : HasProfile 4 (4 * 3) obsF :=
  ⟨obsGamma, obs_profileWord⟩

lemma obs_birthData : birthData ({2} : Finset ℕ) {1} 1 = ({1}, -1) := by
  have hb : 1 ∈ births ({2} : Finset ℕ) {1} 1 := by
    rw [births_eq_birthsC]; decide +kernel
  rw [birthData_a hb (by decide)]
  simp

lemma obs_insertionLengths (B : Multiset ℕ) :
    insertionLengths 4 3 obsF obsH 1 B = {4} + B := by
  unfold insertionLengths
  rw [obs_samples.1, obs_samples.2, obs_birthData]
  simp

lemma offGridSub_iff {d m : ℕ} {B : Multiset ℕ} :
    OffGridSub d m B ↔ B.sum = m ∧ ∀ N' ∈ B.powerset, N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum := by
  unfold OffGridSub
  simp only [Multiset.mem_powerset]

/-- The whole-ribbon counts at `{4} ⊔ B`, for the three-part `B` of total `8`. -/
theorem obs_counts :
    OffGridSub 4 (4 * (3 - 1)) {1, 2, 5} ∧
      mult 12 obsF ({4} + {1, 2, 5}) = 2 ∧ mult 12 obsH ({4} + {1, 2, 5}) = 0 ∧
    OffGridSub 4 (4 * (3 - 1)) {1, 1, 6} ∧
      mult 12 obsF ({4} + {1, 1, 6}) = 1 ∧ mult 12 obsH ({4} + {1, 1, 6}) = 2 ∧
    OffGridSub 4 (4 * (3 - 1)) {2, 3, 3} ∧
      mult 12 obsF ({4} + {2, 3, 3}) = 0 ∧ mult 12 obsH ({4} + {2, 3, 3}) = 1 ∧
    ¬ OffGridSub 4 (4 * (3 - 1)) {1, 3, 4} ∧ ¬ OffGridSub 4 (4 * (3 - 1)) {2, 2, 4} := by
  unfold obsF obsH
  simp only [offGridSub_iff]
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide, by decide⟩

/-- The hypotheses of `obstruction`, `contacts`, `insertion`: `LiftHyp 4 3`, a first birth `t = 1` of the
samples (`{2}`, `{1}`, the half-turns) at which the windows `Z_0 = 100`, `Z_1 = 110` differ, and the odd
word `γ = (0, 1, 0, -1)` of least period `4`.  The inventories of `F` and `H` differ. -/
theorem obs_hypotheses :
    LiftHyp 4 3 obsF obsH ∧ FirstDiffBirth 4 3 obsF obsH 1 ∧ HasProfile 4 (4 * 3) obsF ∧
    ProfileWord 4 12 obsF obsGamma ∧ sampleCuts 4 3 obsF = {2} ∧ sampleCuts 4 3 obsH = {1} ∧
    births ({2} : Finset ℕ) {1} 2 = {1} ∧
    internalWord 4 obsF 0 = [true, false, false] ∧ internalWord 4 obsF 1 = [true, true, false] ∧
    G 12 obsF ≠ G 12 obsH := by
  refine ⟨obs_liftHyp, obs_firstDiff, obs_hasProfile, obs_profileWord, obs_samples.1, obs_samples.2,
    obs_births, by unfold obsF; decide, by unfold obsF; decide, ?_⟩
  intro h
  have := mult_eq_of_G_eq (by norm_num : 0 < 12) (obs_liftHyp.hF) (obs_liftHyp.hH) h ({4} + {1, 2, 5})
  rw [obs_counts.2.1, obs_counts.2.2.1] at this
  omega

/-- `prop:obstruction` at the instance: a three-part `B` with a count difference of one or two exists
(`obstruction`), and `B = {1, 2, 5}` is one: `mult F = 2`, `mult H = 0` at `{4, 1, 2, 5}`. -/
theorem obs_obstruction :
    (∃ B : Multiset ℕ, Multiset.card B = 3 ∧ OffGridSub 4 (4 * (3 - 1)) B ∧
      (|(mult (4 * 3) obsF (insertionLengths 4 3 obsF obsH 1 B) : ℤ) -
          (mult (4 * 3) obsH (insertionLengths 4 3 obsF obsH 1 B) : ℤ)| = 1 ∨
        |(mult (4 * 3) obsF (insertionLengths 4 3 obsF obsH 1 B) : ℤ) -
          (mult (4 * 3) obsH (insertionLengths 4 3 obsF obsH 1 B) : ℤ)| = 2) ∧
      Multiset.card (insertionLengths 4 3 obsF obsH 1 B) ≤ 3 + Nat.log 2 (3 - 1)) ∧
    Multiset.card ({1, 2, 5} : Multiset ℕ) = 3 ∧
    |(mult (4 * 3) obsF (insertionLengths 4 3 obsF obsH 1 {1, 2, 5}) : ℤ) -
        (mult (4 * 3) obsH (insertionLengths 4 3 obsF obsH 1 {1, 2, 5}) : ℤ)| = 2 ∧
    Multiset.card (insertionLengths 4 3 obsF obsH 1 {1, 2, 5}) = 4 := by
  refine ⟨obstruction obs_liftHyp obs_hasProfile obs_firstDiff, by decide, ?_, ?_⟩
  · rw [obs_insertionLengths, obs_counts.2.1, obs_counts.2.2.1]; norm_num
  · rw [obs_insertionLengths]; decide

/-- `prop:obstruction` with the triple of `eq:fitted`: the blank residue `r = 2` and the colored
`v = 1` (`γ_2 = 0`, `γ_1 = 1`, `γ_3 = -1 ≠ γ_1`) give the triples `fitB 4 2 2 1 u = {2 + 4u, 1 + 4 (1 - u), 1}`:
`{1, 2, 5}` (`u = 0`, difference two) and `{1, 1, 6}` (`u = 1`, difference one). -/
theorem obs_fitted :
    FittedObstruction 4 3 obsF obsH 1 obsGamma ∧ FitParams 4 obsGamma 2 1 ∧
    fitB 4 (3 - 1) 2 1 0 = {1, 2, 5} ∧ fitB 4 (3 - 1) 2 1 1 = {1, 1, 6} ∧
    |(mult 12 obsF (insertionLengths 4 3 obsF obsH 1 (fitB 4 (3 - 1) 2 1 0)) : ℤ) -
        (mult 12 obsH (insertionLengths 4 3 obsF obsH 1 (fitB 4 (3 - 1) 2 1 0)) : ℤ)| = 2 ∧
    |(mult 12 obsF (insertionLengths 4 3 obsF obsH 1 (fitB 4 (3 - 1) 2 1 1)) : ℤ) -
        (mult 12 obsH (insertionLengths 4 3 obsF obsH 1 (fitB 4 (3 - 1) 2 1 1)) : ℤ)| = 1 := by
  have e0 : fitB 4 (3 - 1) 2 1 0 = {1, 2, 5} := by unfold fitB; decide
  have e1 : fitB 4 (3 - 1) 2 1 1 = {1, 1, 6} := by unfold fitB; decide
  refine ⟨obstruction_fitted obs_liftHyp obs_profileWord obs_firstDiff, ?_, e0, e1, ?_, ?_⟩
  · unfold FitParams
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> (unfold obsGamma; decide +kernel)
  · rw [e0, obs_insertionLengths, obs_counts.2.1, obs_counts.2.2.1]; norm_num
  · rw [e1, obs_insertionLengths, obs_counts.2.2.2.2.1, obs_counts.2.2.2.2.2.1]; norm_num

/-- `lem:contacts` at the instance: the first alternative (a three-part `B`) holds, and the second
(`X_i - Y_i` constant on each nonzero residue class of the window) fails at `i = 2`, `i' = 6`. -/
theorem obs_contacts :
    ((∃ B : Multiset ℕ, Multiset.card B = 3 ∧ OffGridSub 4 (4 * (3 - 1)) B ∧
      (|(mult (4 * 3) obsF (insertionLengths 4 3 obsF obsH 1 B) : ℤ) -
          (mult (4 * 3) obsH (insertionLengths 4 3 obsF obsH 1 B) : ℤ)| = 1 ∨
        |(mult (4 * 3) obsF (insertionLengths 4 3 obsF obsH 1 B) : ℤ) -
          (mult (4 * 3) obsH (insertionLengths 4 3 obsF obsH 1 B) : ℤ)| = 2)) ∨
    (∀ i i', 0 < i → i < 4 * (3 - 1) → 0 < i' → i' < 4 * (3 - 1) → ¬ 4 ∣ i → i % 4 = i' % 4 →
      bit obsF i - bit obsF (4 * 1 + i) = bit obsF i' - bit obsF (4 * 1 + i'))) ∧
    ¬ (∀ i i', 0 < i → i < 4 * (3 - 1) → 0 < i' → i' < 4 * (3 - 1) → ¬ 4 ∣ i → i % 4 = i' % 4 →
      bit obsF i - bit obsF (4 * 1 + i) = bit obsF i' - bit obsF (4 * 1 + i')) := by
  refine ⟨contacts obs_liftHyp obs_hasProfile obs_firstDiff, fun h => ?_⟩
  have := h 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  revert this
  unfold bit obsF
  decide

/-- `lem:insertion` at the instance, for the three admissible triples `B`: the count difference
equals `ε_1 = -1` times the difference of the window counts. -/
theorem obs_insertion :
    (mult 12 obsF (insertionLengths 4 3 obsF obsH 1 {1, 2, 5}) : ℤ) -
        mult 12 obsH (insertionLengths 4 3 obsF obsH 1 {1, 2, 5}) =
      (birthData (sampleCuts 4 3 obsF) (sampleCuts 4 3 obsH) 1).2 *
        ((mult (4 * (3 - 1)) (windowY 4 1 (4 * (3 - 1)) obsF) {1, 2, 5} : ℤ) -
          mult (4 * (3 - 1)) (windowX (4 * (3 - 1)) obsF) {1, 2, 5}) ∧
    (birthData (sampleCuts 4 3 obsF) (sampleCuts 4 3 obsH) 1).2 = -1 ∧
    mult (4 * (3 - 1)) (windowY 4 1 (4 * (3 - 1)) obsF) {1, 2, 5} = 0 ∧
      mult (4 * (3 - 1)) (windowX (4 * (3 - 1)) obsF) {1, 2, 5} = 2 ∧
    mult (4 * (3 - 1)) (windowY 4 1 (4 * (3 - 1)) obsF) {1, 1, 6} = 1 ∧
      mult (4 * (3 - 1)) (windowX (4 * (3 - 1)) obsF) {1, 1, 6} = 0 ∧
    mult (4 * (3 - 1)) (windowY 4 1 (4 * (3 - 1)) obsF) {2, 3, 3} = 1 ∧
      mult (4 * (3 - 1)) (windowX (4 * (3 - 1)) obsF) {2, 3, 3} = 0 := by
  refine ⟨insertion obs_liftHyp obs_firstDiff obs_counts.1, ?_, ?_⟩
  · rw [obs_samples.1, obs_samples.2, obs_birthData]
  · unfold windowX windowY obsF
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-! ### `common_inner_full` on the pair of weight nine -/

/-- `K ∘ K` with `K = 01`: `{1, 3, 4, 7}`. -/
def ciF : Finset ℕ := compCuts 3 {1} 3 {1}

/-- `K* ∘ K`: `{1, 4, 6, 7}`. -/
def ciH : Finset ℕ := compCuts 3 {2} 3 {1}

lemma ciF_eq : ciF = {1, 3, 4, 7} := by unfold ciF; decide
lemma ciH_eq : ciH = {1, 4, 6, 7} := by unfold ciH; decide

lemma ci_G : G 9 ciF = G 9 ciH := by
  rw [ciF_eq, ciH_eq]
  apply G_eq_of_gaps
  decide +kernel

lemma ci_position : PositionHyp 9 ciF ciH :=
  ⟨by norm_num, by rw [ciF_eq]; decide, by rw [ciH_eq]; decide, ci_G⟩

lemma ci_births : births ciF ciH 8 = {3} := by
  rw [births_eq_birthsC, ciF_eq, ciH_eq]; decide +kernel

lemma ci_weight : commonInnerWeight 9 ciF ciH = 3 := by
  refine commonInnerWeight_eq_of ci_position 3 (by norm_num) (by norm_num) ?_ ?_
  · rw [finest_iff_birthsC _ _ (Nat.zero_le _)]
    unfold ciF ciH; decide +kernel
  · intro k hk hk'
    rw [finest_iff_birthsC _ _ (Nat.zero_le _)]
    have : ∀ k < 3, 0 < k → k ∉ reachC (birthsC ciF ciH (9 - 1)) (9 - 1) 0 := by
      unfold ciF ciH; decide +kernel
    exact this k hk' hk

/-- The hypotheses of `common_inner_full` hold for `F = K ∘ K`, `H = K* ∘ K` (`K = 01`, weight nine), and
the conclusion reads off: the first asymmetric step is `p = 1`, `G' = H`, the outers `A = {1}`, `Z = {2}`
(half-turns), the common inner `E = {1}` of weight `e = D(F, G') = 3`, `m = 3`. -/
theorem ci_instance :
    IsCutSet 9 ciF ∧ IsCutSet 9 ciH ∧ G 9 ciF = G 9 ciH ∧ ciH ≠ ciF ∧ ciH ≠ revCuts 9 ciF ∧
    (∃ p, IsFirstAsym 9 ciF p ∧ ∃ G' : Finset ℕ, (G' = ciH ∨ G' = revCuts 9 ciH) ∧
      (p ∈ G' ↔ p ∈ ciF) ∧
      (∀ G'', (G'' = ciH ∨ G'' = revCuts 9 ciH) → (p ∈ G'' ↔ p ∈ ciF) → G'' = G') ∧
      ∃ (m e : ℕ) (A Z E : Finset ℕ), m * e = 9 ∧ 3 ≤ m ∧ m < 9 ∧ 3 ≤ e ∧ e < 9 ∧
        e = commonInnerWeight 9 ciF G' ∧ IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet e E ∧
        ciF = compCuts m A e E ∧ G' = compCuts m Z e E ∧ G m A = G m Z ∧
        revCuts m A ≠ A ∧ revCuts m Z ≠ Z ∧ revCuts e E ≠ E) ∧
    (∃ p, IsFirstAsym 9 ciF p ∧ p = 1) := by
  have hF : IsCutSet 9 ciF := by rw [ciF_eq]; decide
  have hH : IsCutSet 9 ciH := by rw [ciH_eq]; decide
  have hne : ciH ≠ ciF := by rw [ciF_eq, ciH_eq]; decide
  have hrev : ciH ≠ revCuts 9 ciF := by rw [ciF_eq, ciH_eq]; decide
  refine ⟨hF, hH, ci_G, hne, hrev, ?_, ⟨1, ?_, rfl⟩⟩
  · -- the theorem applies
    have := common_inner_full hF hH ci_G hne hrev
    exact this
  · rw [ciF_eq]
    refine ⟨by norm_num, by norm_num, by decide, fun i h0 h1 => by omega⟩

/-- The explicit witness of `ci_instance`. -/
theorem ci_witness :
    IsFirstAsym 9 ciF 1 ∧ (1 ∈ ciH ↔ 1 ∈ ciF) ∧
      (∀ G'', (G'' = ciH ∨ G'' = revCuts 9 ciH) → (1 ∈ G'' ↔ 1 ∈ ciF) → G'' = ciH) ∧
      3 * 3 = 9 ∧ commonInnerWeight 9 ciF ciH = 3 ∧ ciF = compCuts 3 {1} 3 {1} ∧
      ciH = compCuts 3 {2} 3 {1} ∧ G 3 {1} = G 3 {2} ∧ revCuts 3 {1} ≠ ({1} : Finset ℕ) ∧
      revCuts 3 {2} ≠ ({2} : Finset ℕ) := by
  refine ⟨?_, by rw [ciF_eq, ciH_eq]; decide, ?_, by norm_num, ci_weight, rfl, rfl, ?_,
    by decide, by decide⟩
  · rw [ciF_eq]
    exact ⟨by norm_num, by norm_num, by decide, fun i h0 h1 => by omega⟩
  · rintro G'' (rfl | rfl) h
    · rfl
    · exfalso
      revert h
      rw [ciF_eq, ciH_eq]
      decide
  · rw [← show revCuts 3 ({1} : Finset ℕ) = {2} by decide]
    exact (G_revCuts 3 {1} (by decide)).symm

end Examples

end SkewRibbonCuts
