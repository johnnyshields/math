-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/RestoredSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.Windows
import SkewRibbonPeriod.Contacts.Leading.Assembly

/-!
# The restored sets of a ribbon window and the standing data of the contact theorem

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`) with `thm:contact-rigidity` of "Same-core contact
currents" (`app:contacts`).

The ribbon of a composition `c` with positive parts and area `m = ∑ c` has beta lists `ξ_0 = m`,
`ζ_i = ∑_{k > i} c_k`, `ξ_{i+1} = ζ_i`.  Its common betas are `ζ_0, …, ζ_{n-1}`, the restored set
`restoredSet c`; the zero-free core is the single row `X = {m}`, `Y = {0}`.  Two windows of equal
area have the same core, so their restored sets satisfy the standing data `StandingF` of the
contact theorem at the shared contacts `r = m`, `t = 0`, and every restored label lies strictly
between them.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewGluing

/-- The restored set of the ribbon of `c`: the common betas `ζ_i = ∑_{k > i} c_k`, `i < n`. -/
def restoredSet (c : List ℕ) : Finset ℤ :=
  (Finset.range (c.length - 1)).image fun i => (((c.drop (i + 1)).sum : ℕ) : ℤ)

theorem pos_sum_of_ne_nil {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) (hne : l ≠ []) : 1 ≤ l.sum := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hl a (by simp)
  simp only [List.sum_cons]
  omega

/-- Every restored label lies strictly between `0` and the area. -/
theorem restoredSet_bounds (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) {z : ℤ} (hz : z ∈ restoredSet c) :
    0 < z ∧ z < c.sum := by
  unfold restoredSet at hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hi
  have hsplit := List.sum_take_add_sum_drop c (i + 1)
  have hd : (c.drop (i + 1)) ≠ [] := by
    intro h
    have := List.length_drop (i := i + 1) (l := c)
    rw [h] at this
    simp at this
    omega
  have h1 := pos_sum_of_ne_nil (fun x hx => hc x (List.mem_of_mem_drop hx)) hd
  have ht : (c.take (i + 1)) ≠ [] := by
    intro h
    have := List.length_take (i := i + 1) (l := c)
    rw [h] at this
    simp at this
    omega
  have h2 := pos_sum_of_ne_nil (fun x hx => hc x (List.mem_of_mem_take hx)) ht
  constructor
  · exact_mod_cast h1
  · exact_mod_cast (by omega : (c.drop (i + 1)).sum < c.sum)

/-- The beta list `ζ` of the ribbon profile is the suffix sums of the composition. -/
theorem zeta_ribbon (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ [])
    {n : ℕ} (P : Profile n) (hn : n + 1 = c.length)
    (hr : ∀ i : Fin (n + 1), (P.r i : ℕ) = c.getD i 0) (hg : ∀ j : Fin n, P.g j = 0)
    (i : Fin (n + 1)) : P.zeta i = (((c.drop (i + 1)).sum : ℕ) : ℤ) := by
  have key : ∀ d : ℕ, ∀ i : Fin (n + 1), n - (i : ℕ) = d →
      P.zeta i = (((c.drop (i + 1)).sum : ℕ) : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
      subst this
      rw [P.zeta_last]
      have : c.drop (n + 1 + 0) = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
    | succ d ih =>
      intro i hi
      have hlt : (i : ℕ) < n := by omega
      let j : Fin n := ⟨i, hlt⟩
      have hj : j.castSucc = i := Fin.ext rfl
      have h1 := P.zeta_castSucc j
      rw [hj, hg j] at h1
      have h2 := ih j.succ (by simp [j]; omega)
      rw [h1, h2]
      have hr1 := hr j.succ
      have hlen : (i : ℕ) + 1 < c.length := by omega
      rw [hr1] at *
      have e1 : (j.succ : ℕ) = (i : ℕ) + 1 := rfl
      rw [e1] at *
      rw [List.getD_eq_getElem _ _ hlen, List.drop_eq_getElem_cons hlen, List.sum_cons]
      push_cast
      omega
  exact key _ i rfl

/-- The height data of the core row `X = {m}`, `Y = {0}`. -/
theorem heights_row {m : ℤ} (hm : 1 ≤ m) : Contacts.Heights {m} {0} m := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_singleton] at hx; omega
  · intro y hy; rw [Finset.mem_singleton] at hy; omega
  · intro x h1 h2
    have c1 : Contacts.cnt ({0} : Finset ℤ) x = 0 := by
      unfold Contacts.cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy; rw [Finset.mem_singleton] at hy; omega
    have c2 : Contacts.cnt ({m} : Finset ℤ) x = 1 := by
      unfold Contacts.cnt
      rw [Finset.card_eq_one]
      exact ⟨m, by ext y; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
                   · exact fun h => h.1
                   · intro h; subst h; exact ⟨rfl, h2⟩⟩
    omega

/-- **The standing data of the contact theorem for two ribbon windows of equal area.**  The
zero-free core is the row `({m}, {0})`, the restored sets are those of the two windows, and the
contacts are `r = m`, `t = 0`; every label of the symmetric difference lies in `(0, m)`. -/
theorem standingF_windows (c c' : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hc' : ∀ x ∈ c', 1 ≤ x)
    (hne : c ≠ []) (hsum : c.sum = c'.sum) :
    Contacts.StandingF {(c.sum : ℤ)} {0} (restoredSet c) (restoredSet c') (c.sum : ℤ)
      (c.sum : ℤ) 0 ∧
    ∀ z ∈ restoredSet c \ restoredSet c' ∪ restoredSet c' \ restoredSet c,
      (0 : ℤ) < z ∧ z < (c.sum : ℤ) := by
  have hm : 1 ≤ (c.sum : ℤ) := by exact_mod_cast pos_sum_of_ne_nil hc hne
  have hne' : c' ≠ [] := by
    rintro rfl
    simp at hsum
    have := pos_sum_of_ne_nil hc hne
    omega
  have hdis : ∀ (d : List ℕ), (∀ x ∈ d, 1 ≤ x) → d.sum = c.sum →
      Disjoint (restoredSet d) (({(c.sum : ℤ)} : Finset ℤ) ∪ {0}) := by
    intro d hd hds
    rw [Finset.disjoint_left]
    intro z hz hz'
    have := restoredSet_bounds d hd hz
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hz'
    rw [hds] at this
    omega
  refine ⟨?_, ?_⟩
  · refine ⟨⟨heights_row hm, ?_, ?_, le_rfl, lt_of_lt_of_le zero_lt_one hm, le_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_singleton]; exact (by omega : (c.sum : ℤ) ≠ 0)
    · exact hdis c hc rfl
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact hdis c' hc' hsum.symm
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · intro z hz
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hz
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩
    · exact restoredSet_bounds c hc h
    · have := restoredSet_bounds c' hc' h
      rw [← hsum] at this
      exact this

/-- The column labels `Y ∪ ZE` of a ribbon window: the beta list `ζ` is `{0}` together with the
restored set. -/
theorem colLabels_ribbon (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ [])
    {n : ℕ} (P : Profile n) (hn : n + 1 = c.length)
    (hr : ∀ i : Fin (n + 1), (P.r i : ℕ) = c.getD i 0) (hg : ∀ j : Fin n, P.g j = 0) :
    (Finset.univ : Finset (Fin (n + 1))).image P.zeta = {0} ∪ restoredSet c := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
    restoredSet]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < n
    · right
      refine ⟨i, by rw [Finset.mem_range]; omega, ?_⟩
      exact (zeta_ribbon c hc hne P hn hr hg i).symm
    · left
      have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
      subst this
      exact P.zeta_last
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨Fin.last n, P.zeta_last⟩
    · rw [Finset.mem_range] at hi
      exact ⟨⟨i, by omega⟩, zeta_ribbon c hc hne P hn hr hg ⟨i, by omega⟩⟩

/-- The row labels `X ∪ ZE` of a ribbon window: the beta list `ξ` is `{m}` together with the
restored set. -/
theorem rowLabels_ribbon (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ [])
    {n : ℕ} (P : Profile n) (hn : n + 1 = c.length)
    (hr : ∀ i : Fin (n + 1), (P.r i : ℕ) = c.getD i 0) (hg : ∀ j : Fin n, P.g j = 0) :
    (Finset.univ : Finset (Fin (n + 1))).image P.xi = {(c.sum : ℤ)} ∪ restoredSet c := by
  have hxi0 : P.xi 0 = (c.sum : ℤ) := by
    have h1 : P.xi 0 = P.zeta 0 + P.r 0 := rfl
    have h2 := zeta_ribbon c hc hne P hn hr hg 0
    have h3 := hr 0
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [Fin.val_zero, List.getD_cons_zero] at h3
    simp only [Fin.val_zero, zero_add, List.drop_succ_cons, List.drop_zero] at h2
    rw [h1, h2, h3]
    simp only [List.sum_cons]
    push_cast; ring
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
    restoredSet]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · left; exact hxi0
    · right
      refine ⟨j, by rw [Finset.mem_range]; omega, ?_⟩
      have h1 := P.xi_succ_sub_zeta_castSucc j
      rw [hg j] at h1
      have h2 := zeta_ribbon c hc hne P hn hr hg j.castSucc
      simp only [Fin.coe_castSucc] at h2
      push_cast at h1
      rw [← h2]; omega
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, hxi0⟩
    · rw [Finset.mem_range] at hi
      refine ⟨(⟨i, by omega⟩ : Fin n).succ, ?_⟩
      have h1 := P.xi_succ_sub_zeta_castSucc (⟨i, by omega⟩ : Fin n)
      rw [hg] at h1
      have h2 := zeta_ribbon c hc hne P hn hr hg (⟨i, by omega⟩ : Fin n).castSucc
      simp only [Fin.coe_castSucc] at h2
      push_cast at h1
      omega

end SkewRibbonPeriod
