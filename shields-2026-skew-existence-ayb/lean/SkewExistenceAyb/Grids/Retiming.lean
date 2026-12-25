/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.PrimitiveGraph

/-!
# Retiming a disconnected step graph

The combinatorial half of the connectivity induction of `lem:primitive-graph`.  If the step graph
on `[0, m-1]` is disconnected, there are gap lengths, constant along the steps, whose total is
strictly between `m` and `2 m`: lengths one and two, not symmetric under `i ↦ m-1-i`, or lengths
one and three, symmetric.  The clock of such gaps is additive along every supported step.
-/

namespace SkewExistenceAyb.Grids

open Finset Relation

/-- The cumulative length of the gaps before `i`. -/
def clock (g : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, g j

/-- Gap lengths constant along a step make the clock additive across it. -/
theorem clock_add {g : ℕ → ℕ} {m s : ℕ} (h : ∀ i, i + s < m → g (i + s) = g i) :
    ∀ i, i + s ≤ m → clock g (i + s) = clock g i + clock g s := by
  intro i
  induction i with
  | zero => intro _; simp [clock]
  | succ i ih =>
    intro hi
    have e : i + 1 + s = i + s + 1 := by omega
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    simp only [clock] at h1 ⊢
    rw [e, sum_range_succ, sum_range_succ (n := i), h1, h2]
    omega

/-- The clock turns a step from the end into the retimed step from the end. -/
theorem clock_sub {g : ℕ → ℕ} {m s : ℕ} (h : ∀ i, i + s < m → g (i + s) = g i) (hs : s ≤ m) :
    clock g (m - s) = clock g m - clock g s := by
  have := clock_add h (m - s) (by omega)
  rw [Nat.sub_add_cancel hs] at this
  omega

private theorem clock_indicator (m c : ℕ) (C : Finset ℕ) (hC : C ⊆ range m) :
    clock (fun i => 1 + if i ∈ C then c else 0) m = m + c * C.card := by
  simp only [clock, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  rw [sum_ite_mem, inter_eq_right.2 hC, sum_const, smul_eq_mul, mul_comm]

/-- **The gaps of a disconnected step graph.** -/
theorem exists_gaps (m : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s ∧ s < m)
    (hn : ¬StepConnected m S) :
    ∃ g : ℕ → ℕ, (∀ s ∈ S, ∀ i, i + s < m → g (i + s) = g i) ∧ m < clock g m ∧
      clock g m < 2 * m ∧
      (((∀ i, g i = 1 ∨ g i = 2) ∧ ∃ i < m, g i ≠ g (m - 1 - i)) ∨
        ((∀ i, g i = 1 ∨ g i = 3) ∧ ∀ i < m, g (m - 1 - i) = g i)) := by
  classical
  -- components
  set R := ReflTransGen (StepAdj m S) with hR
  have Rsymm : ∀ {a b}, R a b → R b a := fun {a b} h => by
    induction h with
    | refl => exact .refl
    | tail _ st ih => exact .head st.symm ih
  set comp : ℕ → Finset ℕ := fun v => (range m).filter (R v) with hcomp
  have mem : ∀ v w, w ∈ comp v ↔ w < m ∧ R v w := fun v w => by
    simp [hcomp]
  have self : ∀ v < m, v ∈ comp v := fun v hv => (mem v v).2 ⟨hv, .refl⟩
  have sub : ∀ v, comp v ⊆ range m := fun v => filter_subset _ _
  have refl_adj : ∀ a b, StepAdj m S a b → StepAdj m S (m - 1 - a) (m - 1 - b) := by
    rintro a b ⟨ha, hb, s, hs, h | h⟩
    · exact ⟨by omega, by omega, s, hs, Or.inr (by omega)⟩
    · exact ⟨by omega, by omega, s, hs, Or.inl (by omega)⟩
  have refl_R : ∀ {a b}, R a b → R (m - 1 - a) (m - 1 - b) := fun {a b} h =>
    ReflTransGen.lift (fun i => m - 1 - i) refl_adj _ _ h
  -- an indicator of a component is constant along the steps
  have const : ∀ (C : Finset ℕ), (∀ a b, StepAdj m S a b → (a ∈ C ↔ b ∈ C)) → ∀ c : ℕ,
      ∀ s ∈ S, ∀ i, i + s < m →
        (1 + if i + s ∈ C then c else 0) = (1 + if i ∈ C then c else 0) := by
    intro C hC c s hs i hi
    have := hC i (i + s) ⟨by omega, hi, s, hs, Or.inl rfl⟩
    simp only [this]
  have closed : ∀ v a b, StepAdj m S a b → (a ∈ comp v ↔ b ∈ comp v) := by
    intro v a b h
    rw [mem, mem]
    exact ⟨fun c => ⟨h.2.1, c.2.tail h⟩, fun c => ⟨h.1, c.2.tail h.symm⟩⟩
  -- two vertices in different components
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x < m, ∃ y < m, ¬R x y := by
    simpa only [StepConnected, not_forall, exists_prop] using hn
  by_cases hfix : ∀ v < m, R v (m - 1 - v)
  swap
  · -- a component not fixed by the reflection
    simp only [not_forall, exists_prop] at hfix
    obtain ⟨v, hv, hnv⟩ := hfix
    set C := comp v with hC
    have disj : ∀ i ∈ C, m - 1 - i ∉ C := by
      intro i hi c
      rw [hC, mem] at hi c
      have h1 : R (m - 1 - v) (m - 1 - i) := refl_R hi.2
      exact hnv (c.2.trans (Rsymm h1))
    have card2 : 2 * C.card ≤ m := by
      have h1 : C.image (fun i => m - 1 - i) ⊆ range m \ C := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
        have := mem_range.1 (sub v hi)
        exact mem_sdiff.2 ⟨mem_range.2 (by omega), disj i hi⟩
      have h2 : (C.image (fun i => m - 1 - i)).card = C.card := by
        refine card_image_of_injOn fun a ha b hb e => ?_
        have := mem_range.1 (sub v ha)
        have := mem_range.1 (sub v hb)
        change m - 1 - a = m - 1 - b at e
        omega
      have h3 := card_le_card h1
      rw [h2, card_sdiff_of_subset (show C ⊆ range m from sub v), card_range] at h3
      omega
    have Cpos : 0 < C.card := card_pos.2 ⟨v, self v hv⟩
    have len := clock_indicator m 1 C (sub v)
    refine ⟨fun i => 1 + if i ∈ C then 1 else 0, fun s hs i hi => const C (closed v) 1 s hs i hi,
      by rw [len]; omega, by rw [len]; omega, Or.inl ⟨fun i => ?_, v, hv, ?_⟩⟩
    · by_cases h : i ∈ C
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])
    · have a1 : v ∈ C := self v hv
      simp [a1, disj v a1]
  -- every component fixed: a smallest one has fewer than half the vertices
  obtain ⟨v, hv, hmin⟩ := exists_min_image (range m) (fun v => (comp v).card)
    ⟨x, mem_range.2 hx⟩
  rw [mem_range] at hv
  set C := comp v with hC
  have Cpos : 0 < C.card := card_pos.2 ⟨v, self v hv⟩
  have disjoint : ∀ a b, a < m → b < m → ¬R a b → Disjoint (comp a) (comp b) := by
    intro a b _ _ h
    refine disjoint_left.2 fun w hw hw' => h ?_
    rw [mem] at hw hw'
    exact hw.2.trans (Rsymm hw'.2)
  have small : 2 * C.card < m := by
    by_cases h3 : ∃ z < m, ¬R x z ∧ ¬R y z
    · obtain ⟨z, hz, hxz, hyz⟩ := h3
      have h1 := card_le_card (union_subset (union_subset (sub x) (sub y)) (sub z))
      rw [card_union_of_disjoint, card_union_of_disjoint (disjoint x y hx hy hxy),
        card_range] at h1
      · have m1 := hmin x (mem_range.2 hx)
        have m2 := hmin y (mem_range.2 hy)
        have m3 := hmin z (mem_range.2 hz)
        omega
      exact disjoint_union_left.2 ⟨disjoint x z hx hz hxz, disjoint y z hy hz hyz⟩
    · -- exactly two components
      have two : ∀ z < m, ¬R x z → R y z := fun z hz h => by
        by_contra c
        exact h3 ⟨z, hz, h, c⟩
      set σ : ℕ → ℤ := fun i => if R x i then 1 else -1 with hσ
      have same : ∀ a b, R a b → σ a = σ b := by
        intro a b h
        have : R x a ↔ R x b := ⟨fun c => c.trans h, fun c => c.trans (Rsymm h)⟩
        simp only [hσ, this]
      have val : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
        by_cases h : R x i
        · exact Or.inl (ite_eq_left h)
        · exact Or.inr (ite_eq_right h)
      obtain ⟨ε, -, hpos⟩ := exists_sign_prefix_sum m S σ hS (fun i _ => val i)
        (fun i s hs hi => (same _ _ (.single ⟨by omega, hi, s, hs, Or.inl rfl⟩)).symm)
        (fun i hi => (same _ _ (hfix i hi)).symm)
        (fun i hi j hj e => by
          by_cases h : R x i
          · have h' : R x j := by
              by_contra c
              simp only [hσ, ite_eq_left h, ite_eq_right c] at e
              omega
            exact (Rsymm h).trans h'
          · have h' : ¬R x j := by
              intro c
              simp only [hσ, ite_eq_right h, ite_eq_left c] at e
              omega
            exact (Rsymm (two i hi h)).trans (two j hj h'))
        ⟨x, hx, y, hy, by
          simp only [hσ, ite_eq_left (show R x x from .refl), ite_eq_right hxy]
          omega⟩
      have cx : (range m).filter (R x) = comp x := rfl
      have cy : (range m).filter (fun i => ¬R x i) = comp y := by
        refine filter_congr fun i hi => ⟨two i (mem_range.1 hi), fun h c => hxy ?_⟩
        exact c.trans (Rsymm h)
      have tot : (comp x).card + (comp y).card = m := by
        rw [← cx, ← cy, card_filter_add_card_filter_not, card_range]
      have sum : ∑ i ∈ range m, σ i = (comp x).card - (comp y).card := by
        rw [← cx, ← cy]
        simp only [hσ, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
        ring
      have ne : (comp x).card ≠ (comp y).card := by
        intro c
        rw [sum, c, sub_self, mul_zero] at hpos
        exact lt_irrefl _ hpos
      have m1 := hmin x (mem_range.2 hx)
      have m2 := hmin y (mem_range.2 hy)
      omega
  have len := clock_indicator m 2 C (sub v)
  refine ⟨fun i => 1 + if i ∈ C then 2 else 0, fun s hs i hi => const C (closed v) 2 s hs i hi,
    by rw [len]; omega, by rw [len]; omega, Or.inr ⟨fun i => ?_, fun i hi => ?_⟩⟩
  · by_cases h : i ∈ C
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])
  · have : m - 1 - i ∈ C ↔ i ∈ C := by
      rw [hC, mem, mem]
      exact ⟨fun c => ⟨hi, c.2.trans (Rsymm (hfix i hi))⟩,
        fun c => ⟨by omega, c.2.trans (hfix i hi)⟩⟩
    simp only [this]

/-- The step graph on `[0, 3]` with the single step `2` is disconnected, so the hypotheses of
`exists_gaps` are satisfiable. -/
theorem not_stepConnected_witness : ¬StepConnected 4 {2} := by
  intro h
  have key : ∀ w, ReflTransGen (StepAdj 4 {2}) 0 w → w % 2 = 0 := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ st ih =>
      obtain ⟨-, -, s, hs, h | h⟩ := st <;> rw [mem_singleton] at hs <;> omega
  have := key 1 (h 0 (by omega) 1 (by omega))
  omega

end SkewExistenceAyb.Grids
