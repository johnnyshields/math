/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The band table of one period

Finite combinatorics of a single period `{0, …, p - 1}`.  A baseline board has rows `I` and
columns `C` inside `{1, …, p - 1}`, equally many, with nonnegative weak height at every seat.  An
actual band keeps every baseline row, may add rows, and keeps only baseline columns together with
at most the grid column `0`.  If it is weakly feasible and its height returns to zero somewhere in
the period (so that no component runs through the whole period), it is the baseline board, the
baseline with one column deleted and the grid column added, or the baseline with one row added and
the grid column added.
-/

namespace SkewRestorationBash

namespace PeriodBand

/-- The height of a board at seat `x`: columns minus rows at seats `0, …, x`. -/
def height (I C : Finset ℕ) (x : ℕ) : ℤ :=
  ((C.filter (· ≤ x)).card : ℤ) - (I.filter (· ≤ x)).card

private theorem card_filter_split {S D : Finset ℕ} (h : D ⊆ S) (q : ℕ → Prop)
    [DecidablePred q] :
    (S.filter q).card = ((S \ D).filter q).card + (D.filter q).card := by
  conv_lhs => rw [← Finset.sdiff_union_of_subset h]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

private theorem filter_card_le (S : Finset ℕ) (x : ℕ) : (S.filter (· ≤ x)).card ≤ S.card :=
  Finset.card_filter_le _ _

private theorem filter_all {S : Finset ℕ} {p : ℕ} (h : S ⊆ Finset.range p) :
    S.filter (· ≤ p - 1) = S := by
  apply Finset.filter_true_of_mem
  intro y hy
  have := Finset.mem_range.mp (h hy)
  omega

/-- The height of an actual band against the baseline height: the grid column is gained, each
deleted baseline column and each added row is lost from its seat on. -/
private theorem height_band {I C I' C' : Finset ℕ}
    (hII' : I ⊆ I') (hC' : C' ⊆ insert 0 C) (x : ℕ) :
    height I' C' x = height I C x + (if 0 ∈ C' then 1 else 0)
      - ((C \ C'.erase 0).filter (· ≤ x)).card - ((I' \ I).filter (· ≤ x)).card := by
  have hCsub : C'.erase 0 ⊆ C := by
    intro y hy
    have h1 := Finset.mem_erase.mp hy
    have h2 := Finset.mem_insert.mp (hC' h1.2)
    exact h2.resolve_left h1.1
  have e1 := card_filter_split hCsub (· ≤ x)
  have e2 := card_filter_split hII' (· ≤ x)
  have e3 : (C'.filter (· ≤ x)).card =
      (if 0 ∈ C' then 1 else 0) + ((C'.erase 0).filter (· ≤ x)).card := by
    by_cases h0 : 0 ∈ C'
    · rw [ite_eq_left h0]
      conv_lhs => rw [← Finset.insert_erase h0]
      rw [Finset.filter_insert, if_pos (Nat.zero_le x), Finset.card_insert_of_notMem]
      · ring
      · simp
    · rw [if_neg h0, Finset.erase_eq_of_notMem h0]
      simp
  unfold height
  rw [e3, e2]
  split_ifs <;> push_cast <;> omega

/-- The weak-height bookkeeping at the last seat. -/
theorem band_spectrum {p : ℕ} {I C I' C' : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 (p - 1)) (hC : C ⊆ Finset.Icc 1 (p - 1)) (hcard : I.card = C.card)
    (hbase : ∀ x < p, 0 ≤ height I C x)
    (hII' : I ⊆ I') (hI'p : I' ⊆ Finset.range p) (hC' : C' ⊆ insert 0 C)
    (hfeas : ∀ x < p, 0 ≤ height I' C' x) (hspan : ∃ x < p, height I' C' x ≤ 0) :
    (I' = I ∧ C' = C) ∨
    (∃ q ∈ C, I' = I ∧ C' = insert 0 (C.erase q)) ∨
    (∃ q < p, q ∉ I ∧ I' = insert q I ∧ C' = insert 0 C) := by
  have hp : 0 < p := by
    obtain ⟨x, hx, _⟩ := hspan
    omega
  have hIp : I ⊆ Finset.range p := fun y hy => by
    have := Finset.mem_Icc.mp (hI hy)
    exact Finset.mem_range.mpr (by omega)
  have hCp : C ⊆ Finset.range p := fun y hy => by
    have := Finset.mem_Icc.mp (hC hy)
    exact Finset.mem_range.mpr (by omega)
  have hC'p : C' ⊆ Finset.range p := fun y hy => by
    rcases Finset.mem_insert.mp (hC' hy) with h | h
    · exact Finset.mem_range.mpr (by omega)
    · exact hCp h
  have hCsub : C'.erase 0 ⊆ C := by
    intro y hy
    have h1 := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp (hC' h1.2)).resolve_left h1.1
  have hform := height_band hII' hC'
  have hlast : height I' C' (p - 1) = (if 0 ∈ C' then 1 else 0) - (C \ C'.erase 0).card
      - (I' \ I).card := by
    rw [hform (p - 1), filter_all (Finset.sdiff_subset.trans hCp),
      filter_all (Finset.sdiff_subset.trans hI'p)]
    have h0 : height I C (p - 1) = 0 := by
      unfold height
      rw [filter_all hCp, filter_all hIp, hcard]
      simp
    rw [h0]
    ring
  have hD := filter_card_le (C \ C'.erase 0)
  have hA := filter_card_le (I' \ I)
  -- the final charge vanishes
  have hkey : (if 0 ∈ C' then (1 : ℤ) else 0) = (C \ C'.erase 0).card + (I' \ I).card := by
    have hnn := hfeas (p - 1) (by omega)
    by_contra hne
    obtain ⟨x, hx, hle⟩ := hspan
    have hb := hbase x hx
    have hf := hform x
    have h1 := hD x
    have h2 := hA x
    have : (0 : ℤ) < (if 0 ∈ C' then 1 else 0) - (C \ C'.erase 0).card - (I' \ I).card := by
      omega
    omega
  have hAI' : ∀ y, y ∈ I' → y ∈ I ∨ y ∈ I' \ I := fun y hy => by
    by_cases h : y ∈ I
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy, h⟩)
  have hCeq : (C \ C'.erase 0).card = 0 → C'.erase 0 = C := fun h => by
    have := Finset.card_eq_zero.mp h
    exact Finset.Subset.antisymm hCsub (Finset.sdiff_eq_empty_iff_subset.mp this)
  have hIeq : (I' \ I).card = 0 → I' = I := fun h => by
    have := Finset.card_eq_zero.mp h
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this) hII'
  by_cases h0 : 0 ∈ C'
  · rw [if_pos h0] at hkey
    have hsum : (C \ C'.erase 0).card + (I' \ I).card = 1 := by omega
    right
    rcases Nat.lt_or_ge (C \ C'.erase 0).card 1 with hd | hd
    · -- one added row
      have hd0 : (C \ C'.erase 0).card = 0 := by omega
      have ha1 : (I' \ I).card = 1 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp ha1
      have hqm : q ∈ I' \ I := by rw [hq]; simp
      have hq' := Finset.mem_sdiff.mp hqm
      refine Or.inr ⟨q, Finset.mem_range.mp (hI'p hq'.1), hq'.2, ?_, ?_⟩
      · ext y
        constructor
        · intro hy
          rcases hAI' y hy with h | h
          · exact Finset.mem_insert_of_mem h
          · rw [hq] at h
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
        · intro hy
          rcases Finset.mem_insert.mp hy with h | h
          · exact h ▸ hq'.1
          · exact hII' h
      · rw [← Finset.insert_erase h0, hCeq hd0]
    · -- one deleted column
      have hd1 : (C \ C'.erase 0).card = 1 := by omega
      have ha0 : (I' \ I).card = 0 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hd1
      have hqm : q ∈ C \ C'.erase 0 := by rw [hq]; simp
      have hq' := Finset.mem_sdiff.mp hqm
      refine Or.inl ⟨q, hq'.1, hIeq ha0, ?_⟩
      have : C'.erase 0 = C.erase q := by
        ext y
        constructor
        · intro hy
          refine Finset.mem_erase.mpr ⟨?_, hCsub hy⟩
          rintro rfl
          exact hq'.2 hy
        · intro hy
          have hy' := Finset.mem_erase.mp hy
          by_contra hn
          have : y ∈ C \ C'.erase 0 := Finset.mem_sdiff.mpr ⟨hy'.2, hn⟩
          rw [hq] at this
          exact hy'.1 (Finset.mem_singleton.mp this)
      rw [← Finset.insert_erase h0, this]
  · rw [if_neg h0] at hkey
    left
    have hd0 : (C \ C'.erase 0).card = 0 := by omega
    have ha0 : (I' \ I).card = 0 := by omega
    refine ⟨hIeq ha0, ?_⟩
    have := hCeq hd0
    rwa [Finset.erase_eq_of_notMem h0] at this

/-- Conversely, each board of the table is weakly feasible and has height zero at the last seat. -/
theorem band_table_admissible {p : ℕ} {I C : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 (p - 1)) (hC : C ⊆ Finset.Icc 1 (p - 1)) (hcard : I.card = C.card)
    (hbase : ∀ x < p, 0 ≤ height I C x) (hp : 0 < p) :
    (∀ x < p, 0 ≤ height I C x) ∧ height I C (p - 1) = 0 ∧
    (∀ q ∈ C, (∀ x < p, 0 ≤ height I (insert 0 (C.erase q)) x) ∧
      height I (insert 0 (C.erase q)) (p - 1) = 0) ∧
    (∀ q < p, q ∉ I → (∀ x < p, 0 ≤ height (insert q I) (insert 0 C) x) ∧
      height (insert q I) (insert 0 C) (p - 1) = 0) := by
  have h0C : 0 ∉ C := fun h => by have := Finset.mem_Icc.mp (hC h); omega
  have h0I : 0 ∉ I := fun h => by have := Finset.mem_Icc.mp (hI h); omega
  have hIp : I ⊆ Finset.range p := fun y hy => by
    have := Finset.mem_Icc.mp (hI hy)
    exact Finset.mem_range.mpr (by omega)
  have hCp : C ⊆ Finset.range p := fun y hy => by
    have := Finset.mem_Icc.mp (hC hy)
    exact Finset.mem_range.mpr (by omega)
  have hlast : height I C (p - 1) = 0 := by
    unfold height
    rw [filter_all hCp, filter_all hIp, hcard]
    simp
  refine ⟨hbase, hlast, ?_, ?_⟩
  · intro q hq
    have hform := height_band (I := I) (C := C) (I' := I) (C' := insert 0 (C.erase q))
      (Finset.Subset.refl _) (by
        intro y hy
        rcases Finset.mem_insert.mp hy with h | h
        · exact h ▸ Finset.mem_insert_self 0 C
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h))
    have hD : C \ (insert 0 (C.erase q)).erase 0 = {q} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hn⟩
        by_contra hyq
        exact hn ⟨fun h => h0C (h ▸ hy), Or.inr ⟨hyq, hy⟩⟩
      · rintro rfl
        refine ⟨hq, ?_⟩
        rintro ⟨_, h | h⟩
        · exact h0C (h ▸ hq)
        · exact h.1 rfl
    have hval (x : ℕ) : height I (insert 0 (C.erase q)) x = height I C x + 1
        - (if q ≤ x then 1 else 0) := by
      rw [hform x, hD, if_pos (Finset.mem_insert_self 0 _)]
      simp only [Finset.sdiff_self, Finset.filter_empty, Finset.card_empty]
      by_cases h : q ≤ x
      · simp [Finset.filter_singleton, h]
      · simp [Finset.filter_singleton, h]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hval x]
      have := hbase x hx
      split_ifs <;> omega
    · rw [hval, hlast]
      have : q ≤ p - 1 := by
        have := Finset.mem_range.mp (hCp hq)
        omega
      simp [this]
  · intro q hq hqI
    have hform := height_band (I := I) (C := C) (I' := insert q I) (C' := insert 0 C)
      (Finset.subset_insert _ _) (Finset.Subset.refl _)
    have hD : C \ (insert 0 C).erase 0 = ∅ := by
      rw [Finset.erase_insert h0C]
      simp
    have hA : insert q I \ I = {q} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd h hn
      · rintro rfl
        exact ⟨Or.inl rfl, hqI⟩
    have hval (x : ℕ) : height (insert q I) (insert 0 C) x = height I C x + 1
        - (if q ≤ x then 1 else 0) := by
      rw [hform x, hD, hA, if_pos (Finset.mem_insert_self 0 _)]
      simp only [Finset.filter_empty, Finset.card_empty]
      by_cases h : q ≤ x
      · simp [Finset.filter_singleton, h]
      · simp [Finset.filter_singleton, h]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hval x]
      have := hbase x hx
      split_ifs <;> omega
    · rw [hval, hlast]
      have : q ≤ p - 1 := by omega
      simp [this]

end PeriodBand

end SkewRestorationBash
