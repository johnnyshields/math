-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteHallActivity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteHallActivity.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/DiscreteHallActivity.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.HallLeading

/-!
# Hall activity of the actual discrete interior

«Discrete interiors at a common period» (`sec:discrete`, `lem:hall-activity`).
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan HallLeading

private theorem unitGapMiddle_tail {a : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : UnitGapMiddle (a :: l)) : UnitGapMiddle l := by
  intro i hi
  have h' := h (i + 1) (by simp only [List.length_cons]; omega)
  simpa only [List.getElem_cons_succ, Nat.add_assoc] using h'

private theorem unitGapMiddle_prefix {l s : List (ℕ × ℕ)}
    (h : UnitGapMiddle (l ++ s)) : UnitGapMiddle l := by
  intro i hi
  have h' := h i (by rw [List.length_append]; omega)
  simpa only [List.getElem_append_left (as := l) (by omega : i < l.length),
    List.getElem_append_left (as := l) hi] using h'

private theorem runSplit_prefix {l : List (ℕ × ℕ)} (hg : ∀ q ∈ l, q.1 ≤ 1) :
    ∃ suffix, l = ((runSplit l).1.map fun u => (1,u)) ++ suffix := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨g, u⟩ := a
    have hg₀ : g ≤ 1 := hg (g,u) (List.mem_cons_self ..)
    have htail : ∀ q ∈ l, q.1 ≤ 1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    by_cases h0 : g = 0
    · subst g
      refine ⟨(0,u) :: l, ?_⟩
      rw [runSplit_fst_zero]
      rfl
    · have h1 : g = 1 := by omega
      subst g
      obtain ⟨s, hs⟩ := ih htail
      refine ⟨s, ?_⟩
      rw [runSplit_fst_pos (by decide : (1 : ℕ) ≠ 0), List.map_cons, List.cons_append, ← hs]

private theorem middle_first_run {l : List (ℕ × ℕ)}
    (hg : ∀ q ∈ l, q.1 ≤ 1) (hm : UnitGapMiddle l) :
    UnitGapMiddle ((runSplit l).1.map fun u => (1,u)) := by
  obtain ⟨s, hs⟩ := runSplit_prefix hg
  exact unitGapMiddle_prefix (hs ▸ hm)

private theorem middle_tail_runs {l : List (ℕ × ℕ)} (hg : ∀ q ∈ l, q.1 ≤ 1)
    (hm : UnitGapMiddle l) : ∀ q ∈ (runSplit l).2, UnitGapMiddle (q.2.map fun u => (1,u)) := by
  induction l with
  | nil => simp [runSplit]
  | cons a l ih =>
    obtain ⟨g,u⟩ := a
    have hg' : ∀ q ∈ l, q.1 ≤ 1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hm' := unitGapMiddle_tail hm
    by_cases h0 : g = 0
    · subst g
      rw [runSplit_snd_zero]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact middle_first_run hg' hm'
      · exact ih hg' hm' q hq
    · rw [runSplit_snd_pos h0]
      exact ih hg' hm'

private theorem middle_runList {r : ℕ} {l : List (ℕ × ℕ)} (hg : ∀ q ∈ l, q.1 ≤ 1)
    (hm : UnitGapMiddle l) {q : ℕ × List ℕ} (hq : q ∈ runList r l) :
    UnitGapMiddle (q.2.map fun u => (1,u)) := by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact middle_first_run hg hm
  · exact middle_tail_runs hg hm q hq

private theorem run_rows_ge_two {r : ℕ} {rs : List ℕ}
    (h : BinaryProfile r (rs.map fun u => (1, u))) :
    ∀ u ∈ rs, 2 ≤ u := by
  induction rs generalizing r with
  | nil => simp
  | cons u rs ih =>
    obtain ⟨_, _, hu, htail⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hu
    · exact ih htail _ hv

private theorem unitGap_nonzero_of_unitGaps {l : List (ℕ × ℕ)} (h : 0 < unitGaps l) :
    ∃ p ∈ l, p.1 ≠ 0 := by
  by_contra! hh
  have hz : (l.map Prod.fst).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact hh p hp
  exact (Nat.ne_of_gt h) hz

/-- `lem:hall-activity`: one of modes two and three is nonzero on an actual connected skew
Schur function with nonempty discrete southeast interior. -/
theorem discrete_hall_activity {D : Diagram} (hD : IsConnectedSkew D) (hI : DiscreteInterior D)
    (hN : (southeastInterior D).Nonempty) :
    pDeriv 2 (cellSchur D) ≠ 0 ∨ pDeriv 3 (cellSchur D) ≠ 0 := by
  obtain ⟨r, l, hr, hb, hm, ht, he⟩ := exists_cellSchur_hallFold hD hI
  have hgap : 0 < unitGaps l := by rw [ht]; exact Finset.card_pos.mpr hN
  have hrun : ∃ q ∈ runList r l, q.2 ≠ [] := by
    rcases exists_long_run l (unitGap_nonzero_of_unitGaps hgap) with h | ⟨q,hq,h⟩
    · exact ⟨(r, (runSplit l).1), List.mem_cons_self .., h⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
  obtain ⟨q, hq, hqne⟩ := hrun
  have hqbin : BinaryProfile q.1 (q.2.map fun u => (1,u)) := by
    obtain ⟨hfirst, htail⟩ := runSplit_binary l r hb
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hfirst
    · exact (htail q hq').2
  have hqfirst : 2 ≤ q.1 := by
    cases hlist : q.2 with
    | nil => exact (hqne hlist).elim
    | cons u us =>
      rw [hlist] at hqbin
      exact hqbin.2.1
  have hqmid : ∀ i : ℕ, ∀ hi : i + 1 < q.2.length, 3 ≤ q.2[i]'(by omega) := by
    intro i hi
    have hm' := middle_runList (binaryProfile_gaps hb) hm hq
    have hmi := hm' i (by simpa using hi)
    simpa only [List.getElem_map, Prod.fst, Prod.snd] using hmi (by simp) (by simp)
  have ha := hall_unit_run_active q.1 q.2 hqfirst (run_rows_ge_two hqbin) hqmid hqne
  rw [he]
  apply pDeriv_two_or_three_ne_zero hr hb
  refine ⟨q, hq, ?_⟩
  have e₂ : hallLead 2 = hallTopDeriv 2 := hallLead_eq_hallTopDeriv 2
  have e₃ : hallLead 3 = hallTopDeriv 3 := hallLead_eq_hallTopDeriv 3
  simpa only [e₂, e₃] using ha

end SkewMarkedFactor
