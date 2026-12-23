/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.LevelCountExact
import ExtSinc.CriticalRigidity

/-!
# The boundary pair is a unique simple conjugate pair

§9 `lem:staircase-boundary-pair` of `../shields-2026-exterior-sinc-hierarchies.tex` asserts that
the roots of `f(t) = 1 - 1/p` of modulus ranks `k, k+1` form "a unique simple conjugate pair",
and that the inner multiset is conjugation-invariant with positive product.  Its proof gives
three reasons, and all three are already in this tree:

* **conjugate** — `RealAxis.conj_lpSymbol`, the symbol has real coefficients, so a real level's
  solution set is closed under conjugation;
* **unique on its modulus circle** — `CircularRigidity.eq_or_eq_conj_of_norm_eq`, equal moduli of
  `z` and of `f(z)` force the points to agree or to be conjugate;
* **simple** — `CriticalRigidity.im_eq_zero_of_deriv_eq_zero`, every critical point of `f` is
  real, so a nonreal solution cannot be one.

`exists_unique_conj_pair` assembles the three into the lemma's clause, and
`Shields.FactoredOn.conj_node_mem` carries the first to a zero count: the displayed nodes of a real
level are closed under conjugation, so at distinct nodes their product is real
(`Shields.FactoredOn.prod_nodes_isReal`), which is what `TwoChannel.prod_real_and_conj_pairs` needs
to turn into positivity.

Two of the three steps of the *rank bookkeeping* follow: `lpReal_gt_of_conj_pair` is the inequality
that rules out a radius strictly inside a lobe crossing, and
`Shields.FactoredOn.even_card_of_nonreal` is the parity — with no real solution the enclosed count
is even, so "every conjugate pair occupies ranks `2s+1, 2s+2`".  What is **not** carried is the
enumeration of the negative lobes that turns those two into the placement at ranks `k, k+1`.

## Main results

* `conj_mem_level` — a real level's solution set is conjugation-closed.
* `deriv_ne_zero_of_im_ne_zero` — every nonreal point is noncritical, hence every nonreal
  solution is simple.
* `exists_unique_conj_pair` — **the unique simple conjugate pair on its modulus circle**.
* `lpReal_gt_of_conj_pair` — at the pair's radius the real axis has not crossed the level.
* `Shields.FactoredOn.conj_node_mem`, `Shields.FactoredOn.prod_nodes_isReal` — the zero count is
  conjugation-closed, and its product real.
* `even_card_of_involutive_no_fixed`, `Shields.FactoredOn.even_card_of_nonreal` — **the parity
  step**: with no real solution the enclosed count is even.

Sorry-free.
-/

open Complex Metric Set

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### Conjugation closure and simplicity -/

/-- **A real level's solution set is conjugation-closed.**  The symbol has real coefficients, so
conjugating a solution gives a solution of the same real level. -/
theorem conj_mem_level (h : IsLPData γ x) {c : ℝ} {z : ℂ} (hz : lpSymbol γ x z = (c : ℂ)) :
    lpSymbol γ x ((starRingEnd ℂ) z) = (c : ℂ) := by
  rw [← conj_lpSymbol h, hz, Complex.conj_ofReal]

/-- **Every nonreal point is noncritical**, so every nonreal solution is simple.  This is the
lemma's "it is simple because all critical points are real". -/
theorem deriv_ne_zero_of_im_ne_zero (h : IsLPData γ x) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (lpSymbol γ x) z ≠ 0 :=
  fun hd => hz (im_eq_zero_of_deriv_eq_zero h hd)

/-- Two solutions of a common level at a common modulus are equal or conjugate — circular
rigidity, applied through the moduli of the values. -/
theorem level_eq_or_eq_conj (h : IsLPData γ x) {c : ℂ} {z w : ℂ} (hnorm : ‖w‖ = ‖z‖)
    (hz : lpSymbol γ x z = c) (hw : lpSymbol γ x w = c) :
    z = w ∨ z = (starRingEnd ℂ) w :=
  eq_or_eq_conj_of_norm_eq h hnorm (by rw [hz, hw])

/-! ### The boundary pair -/

/-- **`lem:staircase-boundary-pair`'s rigidity clause.**  A nonreal solution of a real level comes
with its conjugate, at the same modulus and distinct from it; both are simple; and no other point
of that modulus circle is a solution.

The three reasons are the paper's, in order: the symbol's real coefficients, circular rigidity,
and the reality of the critical points. -/
theorem exists_unique_conj_pair (h : IsLPData γ x) {c : ℝ} {R : ℝ} {ζ : ℂ}
    (hnorm : ‖ζ‖ = R) (hval : lpSymbol γ x ζ = (c : ℂ)) (hIm : ζ.im ≠ 0) :
    lpSymbol γ x ((starRingEnd ℂ) ζ) = (c : ℂ)
      ∧ ‖(starRingEnd ℂ) ζ‖ = R
      ∧ (starRingEnd ℂ) ζ ≠ ζ
      ∧ deriv (lpSymbol γ x) ζ ≠ 0
      ∧ deriv (lpSymbol γ x) ((starRingEnd ℂ) ζ) ≠ 0
      ∧ ∀ w : ℂ, ‖w‖ = R → lpSymbol γ x w = (c : ℂ) →
          w = ζ ∨ w = (starRingEnd ℂ) ζ := by
  have hconjIm : ((starRingEnd ℂ) ζ).im ≠ 0 := by
    rw [Complex.conj_im]
    exact neg_ne_zero.mpr hIm
  refine ⟨conj_mem_level h hval, by rw [RCLike.norm_conj, hnorm], ?_,
    deriv_ne_zero_of_im_ne_zero h hIm, deriv_ne_zero_of_im_ne_zero h hconjIm, ?_⟩
  · intro heq
    exact hIm (Complex.conj_eq_iff_im.mp heq)
  · intro w hw hwval
    rcases level_eq_or_eq_conj h (z := w) (w := ζ) (by rw [hw, hnorm]) hwval hval with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-! ### Below a conjugate pair, the real axis has not crossed -/

/-- **The radius of a nonreal solution is not inside a lobe crossing.**  This is the inequality
the rank bookkeeping turns on: at `R = |ζ_r(p)|` the paper needs `f(R) > c`, since `f(R) < c < 0`
would give `|f(R)| > |c| = |f(ζ_r)|` against circular rigidity.  Here it is the other way round —
`cor:radial-min` says the radial minimum of `‖f‖` sits at the positive real point and nowhere
else, so `‖f(R)‖ < ‖f(ζ)‖ = |c|` outright, and a real number of modulus below `|c|` exceeds a
negative `c`. -/
theorem lpReal_gt_of_conj_pair (h : IsLPData γ x) {c : ℝ} (hc : c < 0) {ζ : ℂ}
    (hval : lpSymbol γ x ζ = (c : ℂ)) (hIm : ζ.im ≠ 0) :
    c < lpReal γ x ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    exact hIm (by rw [h0]; simp)
  have hR : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hne : ζ ≠ ((‖ζ‖ : ℝ) : ℂ) := by
    intro heq
    exact hIm (by rw [heq]; simp)
  have hmin := norm_lpSymbol_radial_min h hR rfl hne
  rw [hval] at hmin
  have hreal : ‖lpSymbol γ x ((‖ζ‖ : ℝ) : ℂ)‖ = |lpReal γ x ‖ζ‖| := by
    rw [← ofReal_lpReal h, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hmin
  have := abs_lt.mp hmin
  linarith [this.1, abs_of_neg hc]

/-! ### The zero count is conjugation-closed -/


variable {c : ℝ} {R : ℝ} {k : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}

/-- **A real level's displayed nodes are closed under conjugation.**  Conjugating a node gives a
solution of the same modulus, hence one of the disk's zeros, hence a node. -/
theorem _root_.Shields.FactoredOn.conj_node_mem (h : IsLPData γ x)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R k a G) (i : Fin k) :
    ∃ j < k, a j = (starRingEnd ℂ) (a i) := by
  have hroot : lpSymbol γ x (a i) = (c : ℂ) := by
    have hz := hfac.eq (a i)
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (sub_self _), zero_mul] at hz
    exact sub_eq_zero.mp hz
  have hmem : (starRingEnd ℂ) (a i) ∈ Metric.closedBall (0 : ℂ) R := by
    have hb := Metric.ball_subset_closedBall (hfac.mem_ball i i.isLt)
    simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero] at hb ⊢
    rwa [RCLike.norm_conj]
  refine (hfac.eq_zero_iff hmem).mp ?_
  rw [conj_mem_level h hroot, sub_self]

/-- **At distinct nodes the product is real.**  Conjugation permutes the nodes, so the product is
its own conjugate — which is `lem:staircase-boundary-pair`'s inner product `Π_{k-1}(p) ∈ ℝ`. -/
theorem _root_.Shields.FactoredOn.prod_nodes_isReal (h : IsLPData γ x)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R k a G)
    (hinj : Function.Injective fun i : Fin k => a i) :
    (starRingEnd ℂ) (∏ i : Fin k, a i) = ∏ i : Fin k, a i := by
  classical
  -- Conjugation induces a map on the index set, injective because `a` is.
  have hex : ∀ i : Fin k, ∃ j : Fin k, a j = (starRingEnd ℂ) (a i) := by
    intro i
    obtain ⟨j, hj, hja⟩ := Shields.FactoredOn.conj_node_mem h hfac i
    exact ⟨⟨j, hj⟩, hja⟩
  choose σ hσ using hex
  have hσinj : Function.Injective σ := by
    intro i₁ i₂ he
    have h1 : (starRingEnd ℂ) (a i₁) = (starRingEnd ℂ) (a i₂) := by
      rw [← hσ i₁, ← hσ i₂, he]
    exact hinj (by simpa using congrArg (starRingEnd ℂ) h1)
  have hbij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσinj
  rw [map_prod]
  calc ∏ i : Fin k, (starRingEnd ℂ) (a i) = ∏ i : Fin k, a (σ i) :=
        Finset.prod_congr rfl fun i _ => (hσ i).symm
    _ = ∏ i : Fin k, a i := Fintype.prod_bijective σ hbij _ _ fun _ => rfl


/-! ### The enclosed count is even when no solution is real -/

/-- A fixed-point-free involution on a finite index set forces an even cardinality: it pairs the
indices below their image with those above. -/
theorem even_card_of_involutive_no_fixed {k : ℕ} (σ : Fin k → Fin k)
    (hinv : ∀ i, σ (σ i) = i) (hnofix : ∀ i, σ i ≠ i) : Even k := by
  classical
  have hσinj : Function.Injective σ := Function.Involutive.injective hinv
  set s : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i < σ i with hs
  set t : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ¬ (i < σ i) with ht
  have himage : s.image σ = t := by
    refine Finset.Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, hinv, not_lt]
      exact hi.le
    · refine Finset.mem_image.mpr ⟨σ y, ?_, hinv y⟩
      simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, hinv]
      exact lt_of_le_of_ne hy (hnofix y)
  have hcard : t.card = s.card := by
    rw [← himage, Finset.card_image_of_injective _ hσinj]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k => i < σ i)
  rw [Finset.card_univ, Fintype.card_fin, ← hs, ← ht, hcard] at hsum
  exact ⟨s.card, by omega⟩

/-- **`lem:staircase-boundary-pair`'s parity step.**  When no displayed solution is real, they
pair off under conjugation, so the enclosed count is even.  The paper reads that as "every
conjugate pair occupies ranks `2s+1, 2s+2`". -/
theorem _root_.Shields.FactoredOn.even_card_of_nonreal (h : IsLPData γ x) {c R : ℝ} {k : ℕ}
    {a : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R k a G)
    (hinj : Function.Injective fun i : Fin k => a i)
    (hnonreal : ∀ i : Fin k, (a i).im ≠ 0) : Even k := by
  classical
  have hex : ∀ i : Fin k, ∃ j : Fin k, a j = (starRingEnd ℂ) (a i) := by
    intro i
    obtain ⟨j, hj, hja⟩ := hfac.conj_node_mem h i
    exact ⟨⟨j, hj⟩, hja⟩
  choose σ hσ using hex
  refine even_card_of_involutive_no_fixed σ (fun i => ?_) (fun i hfix => ?_)
  · refine hinj ?_
    change a (σ (σ i)) = a i
    rw [hσ (σ i), hσ i, Complex.conj_conj]
  · have : a i = (starRingEnd ℂ) (a i) := by rw [← hσ i, hfix]
    exact hnonreal i (Complex.conj_eq_iff_im.mp this.symm)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.conj_mem_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conj_mem_level

/--
info: 'ExtSinc.exists_unique_conj_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_conj_pair

/--
info: 'ExtSinc.lpReal_gt_of_conj_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lpReal_gt_of_conj_pair

/--
info: 'Shields.FactoredOn.conj_node_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.conj_node_mem

/--
info: 'Shields.FactoredOn.prod_nodes_isReal' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.prod_nodes_isReal

/--
info: 'ExtSinc.even_card_of_involutive_no_fixed' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms even_card_of_involutive_no_fixed

/--
info: 'Shields.FactoredOn.even_card_of_nonreal' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.even_card_of_nonreal

end ExtSinc
