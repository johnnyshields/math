/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Two reflection-fixed components of a step graph

The first observation in the proof of `lem:primitive-graph`: if the step graph on `[0, m-1]` has
two components, each fixed by the reflection `i ↦ m-1-i`, then their cardinalities differ.
-/

namespace SkewExistenceAyb

open Finset Relation

/-- Adjacency in the step graph on `[0, m-1]` with step lengths in `S`. -/
def StepAdj (m : ℕ) (S : Finset ℕ) (i j : ℕ) : Prop :=
  i < m ∧ j < m ∧ ∃ s ∈ S, j = i + s ∨ i = j + s

theorem StepAdj.symm {m : ℕ} {S : Finset ℕ} {i j : ℕ} (h : StepAdj m S i j) : StepAdj m S j i :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ h => ⟨h.1, h.2.symm⟩⟩

/-- The signed prefix sums of a two-component step graph all have one weak sign on the step
lengths, and a strict sign at `m`. -/
theorem exists_sign_prefix_sum (m : ℕ) (S : Finset ℕ) (σ : ℕ → ℤ)
    (hS : ∀ s ∈ S, 0 < s ∧ s < m) (hσ : ∀ i < m, σ i = 1 ∨ σ i = -1)
    (hedge : ∀ i s, s ∈ S → i + s < m → σ (i + s) = σ i)
    (hpal : ∀ i < m, σ (m - 1 - i) = σ i)
    (hconn : ∀ i < m, ∀ j < m, σ i = σ j → ReflTransGen (StepAdj m S) i j)
    (hboth : ∃ i < m, ∃ j < m, σ i ≠ σ j) :
    ∃ ε : ℤ, (∀ s ∈ S, 0 ≤ ε * ∑ i ∈ range s, σ i) ∧ 0 < ε * ∑ i ∈ range m, σ i := by
  classical
  induction m using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    obtain ⟨i0, hi0, j0, hj0, hne⟩ := hboth
    -- a vertex with no edges is its own component
    have hiso : ∀ v < m, (∀ w, ¬StepAdj m S v w) → ∀ u < m, σ u = σ v → u = v := by
      intro v hv hno u hu he
      rcases (hconn v hv u hu he.symm).cases_head with h | ⟨c, hc, -⟩
      · exact h.symm
      · exact absurd hc (hno c)
    have hm2 : 2 ≤ m := by
      by_contra c
      exact hne (by rw [show i0 = j0 by omega])
    have hSne : S.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro c
      have hno : ∀ v w, ¬StepAdj m S v w := fun v w h => by
        obtain ⟨-, -, s, hs, -⟩ := h
        simp [c] at hs
      have h0 := hiso 0 (by omega) (hno 0) (m - 1) (by omega)
        (by simpa using hpal 0 (by omega))
      omega
    set h := S.min' hSne with hh
    have hhS : h ∈ S := S.min'_mem hSne
    have hh0 := (hS h hhS).1
    have hhm := (hS h hhS).2
    have hmin : ∀ s ∈ S, h ≤ s := fun s hs => S.min'_le s hs
    set B := m - h with hB
    by_cases hcase : h ≤ B
    · -- collapse the last `h` vertices
      set S' := (S.filter (h < ·)).image (· - h) ∪ ({h} : Finset ℕ).filter (· < B) with hS'
      have memS' : ∀ t, t ∈ S' ↔ (∃ s ∈ S, h < s ∧ s - h = t) ∨ (t = h ∧ h < B) := by
        intro t
        simp only [hS', mem_union, mem_image, mem_filter, mem_singleton, and_assoc]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨rfl, c⟩; exact ⟨rfl, c⟩
        · rintro ⟨rfl, c⟩; exact ⟨rfl, c⟩
      have hper : ∀ i, i + h < m → σ (i + h) = σ i := fun i hi => hedge i h hhS hi
      have hS'B : ∀ t ∈ S', 0 < t ∧ t < B := by
        intro t ht
        rcases (memS' t).1 ht with ⟨s, hs, hlt, rfl⟩ | ⟨rfl, c⟩
        · have := (hS s hs).2
          omega
        · exact ⟨hh0, c⟩
      have hedge' : ∀ i t, t ∈ S' → i + t < B → σ (i + t) = σ i := by
        intro i t ht hit
        rcases (memS' t).1 ht with ⟨s, hs, hlt, rfl⟩ | ⟨rfl, -⟩
        · rw [← hper (i + (s - h)) (by omega), show i + (s - h) + h = i + s by omega]
          exact hedge i s hs (by omega)
        · exact hper i (by omega)
      have hpal' : ∀ i < B, σ (B - 1 - i) = σ i := by
        intro i hi
        rw [← hper (B - 1 - i) (by omega), show B - 1 - i + h = m - 1 - i by omega]
        exact hpal i (by omega)
      -- the projection onto the first `B` vertices
      let π : ℕ → ℕ := fun i => if i < B then i else i - h
      have hπB : ∀ i < m, π i < B := fun i hi => by
        simp only [π]; split <;> omega
      have hπσ : ∀ i < m, σ (π i) = σ i := fun i hi => by
        simp only [π]
        split
        · rfl
        · rw [← hper (i - h) (by omega), show i - h + h = i by omega]
      -- edges of length `h` inside the first `B` vertices
      have hstep_h : ∀ i, i + h < B → ReflTransGen (StepAdj B S') i (i + h) := fun i hi =>
        .single ⟨by omega, hi, h, (memS' h).2 (Or.inr ⟨rfl, by omega⟩), Or.inl rfl⟩
      have hlift : ∀ i s, s ∈ S → i + s < m →
          ReflTransGen (StepAdj B S') (π i) (π (i + s)) := by
        intro i s hs his
        have hhs := hmin s hs
        have hiB : i < B := by omega
        have e : π i = i := if_pos hiB
        rw [e]
        rcases eq_or_lt_of_le hhs with c | c
        · rw [← c]
          by_cases d : i + h < B
          · rw [show π (i + h) = i + h from if_pos d]
            exact hstep_h i d
          · rw [show π (i + h) = i from (if_neg d).trans (by omega)]
        · have h1 : StepAdj B S' i (i + (s - h)) :=
            ⟨hiB, by omega, s - h, (memS' _).2 (Or.inl ⟨s, hs, c, rfl⟩), Or.inl rfl⟩
          by_cases d : i + s < B
          · rw [show π (i + s) = i + (s - h) + h from (if_pos d).trans (by omega)]
            exact (ReflTransGen.single h1).trans (hstep_h _ (by omega))
          · rw [show π (i + s) = i + (s - h) from (if_neg d).trans (by omega)]
            exact .single h1
      have hsymm : ∀ a b, ReflTransGen (StepAdj B S') a b → ReflTransGen (StepAdj B S') b a := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ st ih => exact ih.head st.symm
      have hpath : ∀ a b, ReflTransGen (StepAdj m S) a b →
          ReflTransGen (StepAdj B S') (π a) (π b) := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | @tail c d _ st ih =>
          obtain ⟨hc, hd, s, hs, e | e⟩ := st
          · subst e
            exact ih.trans (hlift c s hs hd)
          · subst e
            exact ih.trans (hsymm _ _ (hlift d s hs hc))
      have hconn' : ∀ i < B, ∀ j < B, σ i = σ j → ReflTransGen (StepAdj B S') i j := by
        intro i hi j hj he
        have h1 := hpath i j (hconn i (by omega) j (by omega) he)
        rwa [show π i = i from if_pos hi, show π j = j from if_pos hj] at h1
      obtain ⟨ε, hε, hεB⟩ := ih B (by omega) S' hS'B (fun i hi => hσ i (by omega)) hedge'
        hpal' hconn'
        ⟨π i0, hπB i0 hi0, π j0, hπB j0 hj0, by rwa [hπσ i0 hi0, hπσ j0 hj0]⟩
      -- the prefix sums add along the period
      have hsum : ∀ s, h ≤ s → s ≤ m →
          ∑ i ∈ range s, σ i = ∑ i ∈ range h, σ i + ∑ i ∈ range (s - h), σ i := by
        intro s hs hsm
        conv_lhs => rw [show s = h + (s - h) by omega]
        rw [sum_range_add]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [add_comm]
        exact hper i (by omega)
      have hεh : 0 ≤ ε * ∑ i ∈ range h, σ i := by
        rcases eq_or_lt_of_le hcase with c | c
        · rw [c]; exact hεB.le
        · exact hε h ((memS' h).2 (Or.inr ⟨rfl, c⟩))
      refine ⟨ε, fun s hs => ?_, ?_⟩
      · rcases eq_or_lt_of_le (hmin s hs) with c | c
        · rw [← c]; exact hεh
        · rw [hsum s c.le (hS s hs).2.le, mul_add]
          exact add_nonneg hεh (hε _ ((memS' _).2 (Or.inl ⟨s, hs, c, rfl⟩)))
      · rw [hsum m hhm.le le_rfl, mul_add]
        exact add_pos_of_nonneg_of_pos hεh hεB
    · -- the middle vertices are isolated
      have hno : ∀ v, B ≤ v → v < h → ∀ w, ¬StepAdj m S v w := by
        rintro v h1 h2 w ⟨-, hw, s, hs, e | e⟩
        · have := hmin s hs
          omega
        · have := hmin s hs
          omega
      have hBv : B < h := by omega
      have hmid : m - 1 - B = B := by
        refine hiso B (by omega) (hno B le_rfl hBv) (m - 1 - B) (by omega) (hpal B (by omega))
      have hother : ∀ u < m, u ≠ B → σ u = -σ B := by
        intro u hu hne'
        have h1 : σ u ≠ σ B := fun c => hne' (hiso B (by omega) (hno B le_rfl hBv) u hu c)
        rcases hσ u hu with a | a <;> rcases hσ B (by omega) with b | b <;> omega
      have hsq : σ B * σ B = 1 := by
        rcases hσ B (by omega) with b | b <;> simp [b]
      have hsum : ∀ s, B < s → s ≤ m → -σ B * ∑ i ∈ range s, σ i = (s : ℤ) - 2 := by
        intro s hBs hsm
        have hmem : B ∈ range s := mem_range.2 hBs
        rw [← add_sum_erase _ _ hmem,
          sum_congr rfl (g := fun _ => -σ B) fun u hu => by
            rw [mem_erase, mem_range] at hu
            exact hother u (by omega) hu.1,
          sum_const, card_erase_of_mem hmem, card_range, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        linear_combination ((s : ℤ) - 2) * hsq
      refine ⟨-σ B, fun s hs => ?_, ?_⟩
      · have h1 := hmin s hs
        rw [hsum s (by omega) (hS s hs).2.le]
        omega
      · rw [hsum m (by omega) le_rfl]
        omega

/-- Two reflection-fixed components of a step graph on `[0, m-1]` have different cardinalities:
the observation opening the proof of `lem:primitive-graph`.  The two components are the two level
sets of `σ`. -/
theorem card_components_ne (m : ℕ) (S : Finset ℕ) (σ : ℕ → ℤ)
    (hS : ∀ s ∈ S, 0 < s ∧ s < m) (hσ : ∀ i < m, σ i = 1 ∨ σ i = -1)
    (hedge : ∀ i s, s ∈ S → i + s < m → σ (i + s) = σ i)
    (hpal : ∀ i < m, σ (m - 1 - i) = σ i)
    (hconn : ∀ i < m, ∀ j < m, σ i = σ j → ReflTransGen (StepAdj m S) i j)
    (hboth : ∃ i < m, ∃ j < m, σ i ≠ σ j) :
    ((range m).filter fun i => σ i = 1).card ≠ ((range m).filter fun i => σ i = -1).card := by
  intro hcard
  obtain ⟨ε, -, hε⟩ := exists_sign_prefix_sum m S σ hS hσ hedge hpal hconn hboth
  have h0 : ∑ i ∈ range m, σ i = 0 := by
    have hneg : (range m).filter (fun i => ¬σ i = 1) = (range m).filter fun i => σ i = -1 := by
      refine filter_congr fun i hi => ?_
      rcases hσ i (mem_range.1 hi) with a | a <;> simp [a]
    rw [← sum_filter_add_sum_filter_not (range m) (fun i => σ i = 1), hneg,
      sum_congr rfl (g := fun _ => (1 : ℤ)) fun i hi => (mem_filter.1 hi).2,
      sum_congr rfl (s₁ := (range m).filter fun i => σ i = -1) (g := fun _ => (-1 : ℤ))
        fun i hi => (mem_filter.1 hi).2,
      sum_const, sum_const, hcard]
    simp
  rw [h0, mul_zero] at hε
  exact lt_irrefl _ hε

end SkewExistenceAyb
