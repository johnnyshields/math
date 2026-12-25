/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.PrimitiveGraph

/-!
# Constant increments on a connected step graph

The combinatorial part of the increment assertion of `lem:primitive-graph`.  A binary list on
`[0, m-1]` whose increment is constant on the fitting starts of every supported step of a connected
step graph, the least step being below `m / 2`, is either constant or has a first nonperiod whose
two windows carry opposite values, with the list anti-symmetric under `i ↦ m-1-i`.

The remaining case is excluded in `Grids.IncrementProof`.
-/

namespace SkewExistenceAyb.Grids

open Finset Relation

/-- The increment of `w` across `s` is constant on the fitting starts below `m`. -/
def ConstIncrement (w : ℕ → ℤ) (m s : ℕ) : Prop :=
  ∃ c : ℤ, ∀ i, i + s < m → w (i + s) - w i = c

/-- The first step is a period: it fits twice in succession. -/
theorem period_of_two_fit {w : ℕ → ℤ} {m q : ℕ} (bin : ∀ i < m, w i = 0 ∨ w i = 1)
    (h : ConstIncrement w m q) (hq : 2 * q < m) : ∀ i, i + q < m → w (i + q) = w i := by
  obtain ⟨c, hc⟩ := h
  have h1 := hc 0 (by omega)
  have h2 := hc q (by omega)
  have e : q + q = 2 * q := by omega
  rw [zero_add] at h1
  rw [e] at h2
  have b0 := bin 0 (by omega)
  have b1 := bin q (by omega)
  have b2 := bin (2 * q) hq
  have c0 : c = 0 := by omega
  intro i hi
  have := hc i hi
  omega

/-- **The reduction of the increment assertion.** -/
theorem const_or_antisymmetric {w : ℕ → ℤ} {m q : ℕ} {S : Finset ℕ}
    (bin : ∀ i < m, w i = 0 ∨ w i = 1) (con : StepConnected m S)
    (inc : ∀ s ∈ S, ConstIncrement w m s) (hqS : q ∈ S) (qmin : ∀ t ∈ S, q ≤ t) (hq : 2 * q < m) :
    (∀ i < m, w i = w 0) ∨
      ∃ s ∈ S, q < s ∧ s < m ∧ ∃ a : ℤ, (a = 0 ∨ a = 1) ∧
        (∀ i, i + s < m → w i = a ∧ w (i + s) = 1 - a) ∧
        (∀ t ∈ S, t < s → ∀ i, i + t < m → w (i + t) = w i) ∧
        ∀ i < m, w (m - 1 - i) = 1 - w i := by
  classical
  have perq := period_of_two_fit bin (inc q hqS) hq
  by_cases all : ∀ t ∈ S, ∀ i, i + t < m → w (i + t) = w i
  · refine Or.inl fun i hi => ?_
    have path := con 0 (by omega) i hi
    have key : ∀ j, ReflTransGen (StepAdj m S) 0 j → w j = w 0 := by
      intro j hj
      induction hj with
      | refl => rfl
      | tail _ st ih =>
        obtain ⟨h1, h2, t, ht, rfl | h⟩ := st
        · rw [all t ht _ h2, ih]
        · rw [h] at ih h1
          rwa [all t ht _ h1] at ih
    exact key i path
  refine Or.inr ?_
  have ex : ∃ s, s ∈ S ∧ ∃ i, i + s < m ∧ w (i + s) ≠ w i := by
    simpa only [not_forall, exists_prop] using all
  set s := Nat.find ex with hs
  obtain ⟨sS, i0, hi0, ne0⟩ := Nat.find_spec ex
  rw [← hs] at sS hi0 ne0
  have below : ∀ t ∈ S, t < s → ∀ i, i + t < m → w (i + t) = w i := by
    intro t ht lt i hi
    by_contra c
    exact Nat.find_min ex lt ⟨ht, i, hi, c⟩
  have sm : s < m := by omega
  have qs : q < s := by
    refine lt_of_le_of_ne (qmin s sS) fun c => ?_
    exact ne0 (c ▸ perq i0 (c ▸ hi0))
  -- the two windows
  obtain ⟨c, hc⟩ := inc s sS
  have c0 : c ≠ 0 := fun z => ne0 (by have := hc i0 hi0; omega)
  obtain ⟨a, ha, win⟩ : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧
      ∀ i, i + s < m → w i = a ∧ w (i + s) = 1 - a := by
    have h0 := hc i0 hi0
    have b1 := bin i0 (by omega)
    have b2 := bin (i0 + s) hi0
    refine ⟨w i0, b1, fun i hi => ?_⟩
    have h1 := hc i hi
    have b3 := bin i (by omega)
    have b4 := bin (i + s) hi
    omega
  refine ⟨s, sS, qs, sm, a, ha, win, below, ?_⟩
  -- the good steps
  set G := S.filter (· < s) with hG
  have good : ∀ x y, ReflTransGen (StepAdj m G) x y → w y = w x ∧
      ReflTransGen (StepAdj m G) (m - 1 - x) (m - 1 - y) := by
    intro x y h
    induction h with
    | refl => exact ⟨rfl, .refl⟩
    | tail _ st ih =>
      rename_i u v _
      obtain ⟨hu, hv, t, ht, e⟩ := st
      have ht' := mem_filter.1 ht
      constructor
      · rcases e with rfl | e
        · rw [below t ht'.1 ht'.2 _ hv, ih.1]
        · have := below t ht'.1 ht'.2 v (e ▸ hu)
          rw [← e] at this
          rw [← this, ih.1]
      · refine ih.2.tail ⟨by omega, by omega, t, ht, ?_⟩
        rcases e with e | e
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
  have symm : ∀ x y, ReflTransGen (StepAdj m G) x y → ReflTransGen (StepAdj m G) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ st ih => exact .head st.symm ih
  -- every good component meets a window
  set Meets : ℕ → Prop := fun x =>
    ∃ j, j + s < m ∧ (ReflTransGen (StepAdj m G) x j ∨
      ReflTransGen (StepAdj m G) x (m - 1 - j)) with hMeets
  have meets : ∀ x < m, Meets x := by
    intro x hx
    have path := con x hx 0 (by omega)
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by omega, Or.inl .refl⟩
    | head st _ ih =>
      rename_i u v _
      obtain ⟨hu, hv, t, ht, e⟩ := st
      by_cases lt : t < s
      · have edge : ReflTransGen (StepAdj m G) u v :=
          .single ⟨hu, hv, t, mem_filter.2 ⟨ht, lt⟩, e⟩
        obtain ⟨j, hj, h | h⟩ := ih hv
        · exact ⟨j, hj, Or.inl (edge.trans h)⟩
        · exact ⟨j, hj, Or.inr (edge.trans h)⟩
      · rcases e with e | e
        · exact ⟨u, by omega, Or.inl .refl⟩
        · refine ⟨m - 1 - u, by omega, Or.inr ?_⟩
          rw [show m - 1 - (m - 1 - u) = u by omega]
  have first : ∀ j, j + s < m → w j = a ∧ w (m - 1 - j) = 1 - a := by
    intro j hj
    refine ⟨(win j hj).1, ?_⟩
    have h := (win (m - 1 - j - s) (by omega)).2
    rwa [show m - 1 - j - s + s = m - 1 - j by omega] at h
  intro x hx
  obtain ⟨j, hj, h | h⟩ := meets x hx
  · have h1 := good _ _ h
    have h2 := (good _ _ h1.2).1
    have f := first j hj
    have e1 := h1.1
    have e2 := (good _ _ h1.2).1
    omega
  · have h1 := good _ _ h
    have f := first j hj
    have e1 := h1.1
    have e2 := (good _ _ h1.2).1
    rw [show m - 1 - (m - 1 - j) = j by omega] at e2
    omega

/-- The constancy on `[0, m-1]` carries over to `[0, m]` through a period. -/
theorem const_succ {w : ℕ → ℤ} {m q : ℕ} (bin : ∀ i < m + 1, w i = 0 ∨ w i = 1)
    (inc : ConstIncrement w (m + 1) q) (q0 : 0 < q) (hq : 2 * q < m)
    (h : ∀ i < m, w i = w 0) : ∀ i < m + 1, w i = w 0 := by
  intro i hi
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with c | c
  · exact h i c
  rw [c]
  have per := period_of_two_fit bin inc (by omega) (m - q) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at per
  rw [per, h _ (by omega)]

end SkewExistenceAyb.Grids
