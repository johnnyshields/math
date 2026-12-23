/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.RealSolutions

/-!
# Where the boundary pair sits, and the gaps on either side

§9 `lem:bulk-two-channel` of `../shields-2026-exterior-sinc-hierarchies.tex` opens by deriving
`s_{k-1}(p) < s_k(p) = s_{k+1}(p) < s_{k+2}(p)` from the parity analysis of
`lem:staircase-boundary-pair`, and this module carries that derivation.  Two facts do all of it:

* **a modulus circle carries at most two solutions** — circular rigidity, so a third would have to
  equal one of the first two;
* **the count strictly inside a conjugate pair's circle is even** — `RealSolutions`, applied at
  the radius `‖ζ‖` where `BoundaryPair.lpReal_gt_of_conj_pair` supplies the hypothesis.

Together the pair occupies ranks `r+1, r+2` with `r` even, and nothing else shares its modulus, so
the rank below it is at a strictly smaller modulus and the rank above at a strictly larger one.
That is the paper's chain, with `k = r + 1` odd.

Ranks are counts rather than the values of a sorted enumeration: `Shields.FactoredOn.modulusRank i`
is the number of nodes of modulus strictly below `a i`'s, so `s_j` is at rank `j - 1` here.  The two
ordering lemmas below are what a sorted enumeration would be used for.

## Main results

* `Shields.FactoredOn.card_norm_eq_le_two` — **at most two solutions share a modulus**.
* `Shields.FactoredOn.card_norm_eq_conj_pair` — **exactly two** at a nonreal solution's modulus.
* `Shields.FactoredOn.even_modulusRank_of_nonreal` — **the pair's rank is odd**, `r` being even.
* `Shields.FactoredOn.modulusRank_lt_of_norm_lt`,
  `Shields.FactoredOn.modulusRank_add_two_le_of_norm_lt` — the strict gaps `s_{k-1} < s_k` and
  `s_{k+1} < s_{k+2}`.
* `Shields.FactoredOn.conj_pair_placement` — the whole chain in one statement.

Sorry-free.
-/

open Set

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}


variable {c R' : ℝ} {k : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}

/-- Each displayed node solves the level. -/
theorem _root_.Shields.FactoredOn.node_isRoot
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (i : Fin k) : lpSymbol γ x (a i) = (c : ℂ) := by
  have hz := hfac.eq (a i)
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (sub_self _), zero_mul] at hz
  exact sub_eq_zero.mp hz

/-- **At most two solutions share a modulus.**  Circular rigidity sends every solution on the
circle to the first one or its conjugate, and the nodes are distinct. -/
theorem _root_.Shields.FactoredOn.card_norm_eq_le_two (h : IsLPData γ x)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i) (R : ℝ) :
    (Finset.univ.filter fun i : Fin k => ‖a i‖ = R).card ≤ 2 := by
  classical
  set S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ‖a i‖ = R with hS
  rcases Finset.eq_empty_or_nonempty S with hemp | ⟨i₀, hi₀⟩
  · simp [hemp]
  have hi₀' : ‖a i₀‖ = R := (Finset.mem_filter.mp hi₀).2
  have hsub : ∀ i ∈ S, a i ∈ ({a i₀, (starRingEnd ℂ) (a i₀)} : Finset ℂ) := by
    intro i hi
    have hnorm : ‖a i‖ = ‖a i₀‖ := by rw [(Finset.mem_filter.mp hi).2, hi₀']
    rcases level_eq_or_eq_conj h hnorm (hfac.node_isRoot i₀) (hfac.node_isRoot i) with h1 | h1
    · exact Finset.mem_insert.mpr (Or.inl h1.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
        rw [h1, Complex.conj_conj])))
  have hcard := Finset.card_le_card_of_injOn (fun i : Fin k => a i) hsub
    (fun p _ q _ hpq => hinj hpq)
  exact le_trans hcard (le_trans (Finset.card_insert_le _ _) (by simp))

/-- **Exactly two at a nonreal solution's modulus**: the conjugate is a node too, and differs from
it.  This is the "no third point of that modulus circle" of `lem:staircase-boundary-pair`, in the
form `lem:bulk-two-channel` consumes. -/
theorem _root_.Shields.FactoredOn.card_norm_eq_conj_pair (h : IsLPData γ x)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i) {i : Fin k} (hIm : (a i).im ≠ 0) :
    (Finset.univ.filter fun j : Fin k => ‖a j‖ = ‖a i‖).card = 2 := by
  classical
  obtain ⟨m, hm, hma⟩ := hfac.conj_node_mem h i
  set i' : Fin k := ⟨m, hm⟩ with hi'
  have hai' : a i' = (starRingEnd ℂ) (a i) := hma
  have hne : i' ≠ i := by
    intro he
    have : a i = (starRingEnd ℂ) (a i) := by rw [← hai', he]
    exact hIm (Complex.conj_eq_iff_im.mp this.symm)
  have hmem : ({i, i'} : Finset (Fin k)) ⊆ Finset.univ.filter fun j : Fin k => ‖a j‖ = ‖a i‖ := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl
    · rfl
    · rw [hai', RCLike.norm_conj]
  have hge : 2 ≤ (Finset.univ.filter fun j : Fin k => ‖a j‖ = ‖a i‖).card := by
    have : ({i, i'} : Finset (Fin k)).card = 2 := Finset.card_pair hne.symm
    exact this ▸ Finset.card_le_card hmem
  exact le_antisymm (Shields.FactoredOn.card_norm_eq_le_two h hfac hinj _) hge

/-! ### Ranks -/

/-- The rank of a node by modulus: how many nodes lie strictly inside its circle.  The paper's
`s_j` sits at `Shields.FactoredOn.modulusRank = j - 1`. -/
noncomputable def _root_.Shields.FactoredOn.modulusRank {k : ℕ} (a : ℕ → ℂ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin k => ‖a j‖ < ‖a i‖).card

/-- **The pair's rank is odd.**  The count strictly inside its circle is even, so with ranks
numbered from one the pair occupies `k, k+1` with `k` odd — the paper's "every equal-modulus tie
sits on a pair of consecutive odd--even ranks". -/
theorem _root_.Shields.FactoredOn.even_modulusRank_of_nonreal (h : IsLPOrdered γ x) (hc : c < 0)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i)
    (hsimple : ∀ i : Fin k, (a i).im = 0 → deriv (lpReal γ x) (a i).re ≠ 0)
    {i : Fin k} (hIm : (a i).im ≠ 0) :
    Even (Shields.FactoredOn.modulusRank a i) := by
  refine Shields.FactoredOn.even_card_lt_radius h hc hfac hinj ?_ ?_ hsimple
  · have := hfac.mem_ball i i.isLt
    simp only [Metric.mem_ball, Complex.dist_eq, sub_zero] at this
    exact this.le
  · exact lpReal_gt_of_conj_pair h.toIsLPData hc (hfac.node_isRoot i) hIm

/-! ### The strict gaps -/

/-- A node of strictly smaller modulus has strictly smaller rank: it lies inside its own circle's
complement and inside the other's. This is `s_{k-1} < s_k`. -/
theorem _root_.Shields.FactoredOn.modulusRank_lt_of_norm_lt {i j : Fin k} (hlt : ‖a j‖ < ‖a i‖) :
    Shields.FactoredOn.modulusRank a j < Shields.FactoredOn.modulusRank a i := by
  classical
  refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact lt_trans hl hlt
  · have hj : j ∈ Finset.univ.filter fun l : Fin k => ‖a l‖ < ‖a i‖ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
    have := hsub hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact absurd this (lt_irrefl _)

/-- **A node outside the pair's circle sits at least two ranks above it.**  Everything inside the
circle, together with the two points on it, lies inside the outer node's circle.  With
`Shields.FactoredOn.even_modulusRank_of_nonreal` this is `s_{k+1} < s_{k+2}`: the pair fills ranks
`k, k+1` and nothing else shares their modulus. -/
theorem _root_.Shields.FactoredOn.modulusRank_add_two_le_of_norm_lt (h : IsLPData γ x)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i)
    {i j : Fin k} (hIm : (a i).im ≠ 0) (hlt : ‖a i‖ < ‖a j‖) :
    Shields.FactoredOn.modulusRank a i + 2 ≤ Shields.FactoredOn.modulusRank a j := by
  classical
  set Si : Finset (Fin k) := Finset.univ.filter fun l : Fin k => ‖a l‖ < ‖a i‖ with hSi
  set P : Finset (Fin k) := Finset.univ.filter fun l : Fin k => ‖a l‖ = ‖a i‖ with hP
  have hdisj : Disjoint Si P := by
    refine Finset.disjoint_left.mpr fun l hl hl' => ?_
    simp only [hSi, hP, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    exact absurd hl' (ne_of_lt hl)
  have hsub : Si ∪ P ⊆ Finset.univ.filter fun l : Fin k => ‖a l‖ < ‖a j‖ := by
    intro l hl
    simp only [Finset.mem_union, hSi, hP, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hl with hl | hl
    · exact lt_trans hl hlt
    · rw [hl]; exact hlt
  have hcard : Si.card + P.card ≤ Shields.FactoredOn.modulusRank a j := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [Shields.FactoredOn.card_norm_eq_conj_pair h hfac hinj hIm] at hcard
  exact hcard

/-- **`lem:bulk-two-channel`'s opening chain**, assembled: for the conjugate pair `ζ, conj ζ`,

* both members carry the same rank, and that rank `r` is **even**, so with ranks numbered from one
  the pair occupies `k, k+1` with `k = r + 1` odd;
* nothing else shares their modulus;
* every node inside their circle has strictly smaller rank, and every node outside sits at least
  two ranks higher.

Read on the ordered moduli this is `s_{k-1}(p) < s_k(p) = s_{k+1}(p) < s_{k+2}(p)`. -/
theorem _root_.Shields.FactoredOn.conj_pair_placement (h : IsLPOrdered γ x) (hc : c < 0)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i)
    (hsimple : ∀ i : Fin k, (a i).im = 0 → deriv (lpReal γ x) (a i).re ≠ 0)
    {i i' : Fin k} (hIm : (a i).im ≠ 0) (hconj : a i' = (starRingEnd ℂ) (a i)) :
    Shields.FactoredOn.modulusRank a i' = Shields.FactoredOn.modulusRank a i
      ∧ Even (Shields.FactoredOn.modulusRank a i)
      ∧ (∀ j : Fin k, ‖a j‖ < ‖a i‖ →
          Shields.FactoredOn.modulusRank a j < Shields.FactoredOn.modulusRank a i)
      ∧ (∀ j : Fin k, ‖a i‖ < ‖a j‖ →
          Shields.FactoredOn.modulusRank a i + 2 ≤ Shields.FactoredOn.modulusRank a j)
      ∧ (∀ j : Fin k, ‖a j‖ = ‖a i‖ → j = i ∨ j = i') := by
  classical
  have hnorm' : ‖a i'‖ = ‖a i‖ := by rw [hconj, RCLike.norm_conj]
  have hne : i' ≠ i := by
    intro he
    have : a i = (starRingEnd ℂ) (a i) := by rw [← hconj, he]
    exact hIm (Complex.conj_eq_iff_im.mp this.symm)
  refine ⟨by simp only [Shields.FactoredOn.modulusRank, hnorm'],
    Shields.FactoredOn.even_modulusRank_of_nonreal h hc hfac hinj hsimple hIm,
    fun j hj => Shields.FactoredOn.modulusRank_lt_of_norm_lt hj,
    fun j hj =>
      Shields.FactoredOn.modulusRank_add_two_le_of_norm_lt h.toIsLPData hfac hinj hIm hj,
    fun j hj => ?_⟩
  -- Only the pair sits on the circle: a two-element subset of a two-element set is everything.
  have hsub : ({i, i'} : Finset (Fin k)) ⊆ Finset.univ.filter fun l : Fin k => ‖a l‖ = ‖a i‖ := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hl with rfl | rfl
    · rfl
    · exact hnorm'
  have heq := Finset.eq_of_subset_of_card_le hsub
    (le_of_eq (by
      rw [Shields.FactoredOn.card_norm_eq_conj_pair h.toIsLPData hfac hinj hIm,
        Finset.card_pair hne.symm]))
  have hjmem : j ∈ ({i, i'} : Finset (Fin k)) := by
    rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  simpa using hjmem


/-! ### Axiom footprint -/

/--
info: 'Shields.FactoredOn.card_norm_eq_le_two' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.card_norm_eq_le_two

/--
info: 'Shields.FactoredOn.card_norm_eq_conj_pair' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.card_norm_eq_conj_pair

/--
info: 'Shields.FactoredOn.even_modulusRank_of_nonreal' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.even_modulusRank_of_nonreal

/--
info: 'Shields.FactoredOn.modulusRank_add_two_le_of_norm_lt' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.modulusRank_add_two_le_of_norm_lt

/--
info: 'Shields.FactoredOn.conj_pair_placement' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.conj_pair_placement

end ExtSinc
