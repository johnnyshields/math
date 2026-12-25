/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A connected cyclic graph with one vertex removed

The graph step of `subsec:shorter-horizon`: the graph on `ZMod n` whose edges are the steps of a
generating set stays connected when one vertex is removed, so a function constant along the
remaining edges is constant off that vertex.
-/

namespace SkewExistenceAyb.Depart2

/-- The cyclic graph with step set `S`. -/
def stepGraph {n : ℕ} (S : Set (ZMod n)) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel fun a b => b - a ∈ S

theorem reachable_add {n : ℕ} {S : Set (ZMod n)} {g : ZMod n} (hg : g ∈ AddSubgroup.closure S) :
    ∀ a : ZMod n, (stepGraph S).Reachable a (a + g) := by
  induction hg using AddSubgroup.closure_induction with
  | mem s hs =>
    intro a
    by_cases h : a = a + s
    · rw [← h]
    · refine SimpleGraph.Adj.reachable ⟨h, Or.inl ?_⟩
      change a + s - a ∈ S
      rwa [add_sub_cancel_left]
  | zero => intro a; rw [add_zero]
  | add x y _ _ hx hy =>
    intro a
    rw [← add_assoc]
    exact (hx a).trans (hy (a + x))
  | neg x _ hx =>
    intro a
    have := hx (a + -x)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- A function constant along every step avoiding `x` is constant off `x`, if the steps generate
the cycle. -/
theorem eq_of_step_off_vertex {α : Type*} {n : ℕ} [NeZero n] (S : Set (ZMod n))
    (hS : AddSubgroup.closure S = ⊤) (x : ZMod n) (f : ZMod n → α)
    (hf : ∀ u, ∀ s ∈ S, u ≠ x → u + s ≠ x → f (u + s) = f u)
    {a b : ZMod n} (ha : a ≠ x) (hb : b ≠ x) : f a = f b := by
  rcases subsingleton_or_nontrivial (ZMod n) with h | h
  · exact absurd (Subsingleton.elim a x) ha
  have hc : (stepGraph S).Connected := by
    refine ⟨fun u v => ?_⟩
    have := reachable_add (S := S) (g := v - u) (by rw [hS]; trivial) u
    rwa [add_sub_cancel] at this
  obtain ⟨v, hv⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have mem : ∀ c : ZMod n, c ≠ x → c - x + v ∈ ({v}ᶜ : Set (ZMod n)) := by
    intro c hc' h
    have h' : c - x + v = v := h
    exact hc' (sub_eq_zero.1 (add_right_cancel (h'.trans (zero_add v).symm)))
  have key : ∀ p q : ({v}ᶜ : Set (ZMod n)),
      ((stepGraph S).induce ({v}ᶜ : Set (ZMod n))).Reachable p q →
      f ((p : ZMod n) - v + x) = f ((q : ZMod n) - v + x) := by
    intro p q hpq
    rw [SimpleGraph.reachable_iff_reflTransGen] at hpq
    induction hpq with
    | refl => rfl
    | @tail c d _ hcd ih =>
      refine ih.trans ?_
      have off : ∀ e : ({v}ᶜ : Set (ZMod n)), (e : ZMod n) - v + x ≠ x := by
        intro e h
        have h' : (e : ZMod n) - v = 0 := add_right_cancel (h.trans (zero_add x).symm)
        exact e.2 (sub_eq_zero.1 h')
      have step : ∀ e g : ({v}ᶜ : Set (ZMod n)), (g : ZMod n) - e ∈ S →
          f ((g : ZMod n) - v + x) = f ((e : ZMod n) - v + x) := by
        intro e g hs
        have eq : (e : ZMod n) - v + x + ((g : ZMod n) - e) = (g : ZMod n) - v + x := by abel
        have := hf ((e : ZMod n) - v + x) _ hs (off e) (by rw [eq]; exact off g)
        rwa [eq] at this
      rcases hcd.2 with hs | hs
      · exact (step c d hs).symm
      · exact step d c hs
  have := key ⟨_, mem a ha⟩ ⟨_, mem b hb⟩ (hv.preconnected _ _)
  simpa using this

/-- The hypotheses of `eq_of_step_off_vertex` hold on the cycle of length three with step one. -/
example : AddSubgroup.closure ({1} : Set (ZMod 3)) = ⊤ := by
  rw [← AddSubgroup.zmultiples_eq_closure]
  refine eq_top_iff.2 fun g _ => ?_
  exact ⟨(g.val : ℤ), by simp⟩

end SkewExistenceAyb.Depart2
