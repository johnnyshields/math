import Mathlib.Tactic.Common
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# The nonconstant face gcd in case (B) of the Newton-face reduction

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A
«Finite Newton-face classification» (`app:Newton-proof`), Lemma `lem:appNF-termination`,
case (B).

The lemma attaches to a stratum the lexicographic invariant `(dim Σ, r)` with `r` the
current packet degree, and sets

    r_eff := r - deg gcd (H, P).

Case (B) is the hypothesis `J_k ≡ 0` on `Σ`, equivalently `r_eff < k` generically.  What
is formalized here is its arithmetic consequence: the enclosing theorem supplies `k ≤ r`,
so `r_eff < k ≤ r`, and hence `deg gcd = r - r_eff ≥ 1` — the exposed faces really do
share a nonconstant factor.

Case (B) is nonetheless *terminal* in the paper: no analytic reduction accompanies it,
because a common factor of the face polynomials need not lift to a common factor of the
analytic pair `(B, W)`, so dividing it out is a statement about the faces alone and
leaves no reduced analytic family to continue with.  `Remark rem:appNF-rank` records what
survives at lower order.  The witness behind that non-lifting is
`scripts/verify_appA_face_gcd_lifting.py`; nothing here asserts a reduction step.

`appNF_termination_step` is the implication above.  `appNF_termination_needs_k_le_r`
shows the hypothesis `k ≤ r` is what forces the gcd to be nonconstant, by exhibiting a
configuration with a constant gcd the moment it is dropped — matching `rem:appNF-rank`'s
"`k > r` lies outside the one-packet theorem".  Part B of
`scripts/verify_coalescence_recentering.py` enumerates the same 120 admissible triples.

Sorry-free.
-/

namespace NewtonBoundary

/-- Case (B) of `lem:appNF-termination`: with `1 ≤ k ≤ r` (the enclosing theorem) and
`r_eff < k` (case (B)), the effective degree lies strictly below the packet degree, so
the gcd of the exposed faces is nonconstant. -/
theorem appNF_termination_step {k r rEff : ℕ} (_hk : 1 ≤ k) (hkr : k ≤ r)
    (hB : rEff < k) : rEff < r ∧ 1 ≤ r - rEff := by
  omega

/-- The bound `k ≤ r` is what forces the gcd to be nonconstant.  Drop it and case (B)'s
hypothesis admits configurations with `rEff ≥ r`, where the gcd is constant and the
arithmetic above yields nothing.  Witness `r = 1`, `k = 2`, `rEff = 1`; correspondingly
`rem:appNF-rank` puts `k > r` outside the one-packet theorem. -/
theorem appNF_termination_needs_k_le_r :
    ∃ k r rEff : ℕ, 1 ≤ k ∧ rEff < k ∧ ¬ k ≤ r ∧ r ≤ rEff :=
  ⟨2, 1, 1, by omega, by omega, by omega, by omega⟩

/-- The step-count bound of `lem:appNF-termination` case (A): the restriction to a
component of the degeneracy locus attaches the invariant `(dim Σ, r)`, which lives in
`{0,…,d} × {0,…,r}` and strictly decreases in the lexicographic order, so at most
`(d+1)(r+1)` such restrictions occur.  The chain is finite, so no well-foundedness is
needed: a lexicographically strictly decreasing sequence is injective into the invariant
box, and the box has `(d+1)(r+1)` elements. -/
theorem appNF_step_bound {d r N : ℕ} (dimS deg : ℕ → ℕ)
    (hdim : ∀ i < N, dimS i ≤ d) (hdeg : ∀ i < N, deg i ≤ r)
    (hdec : ∀ i j, i < j → j < N →
      dimS j < dimS i ∨ (dimS j = dimS i ∧ deg j < deg i)) :
    N ≤ (d + 1) * (r + 1) := by
  classical
  set f : ℕ → ℕ × ℕ := fun i => (dimS i, deg i) with hf
  have hmaps : ∀ i ∈ Finset.range N,
      f i ∈ Finset.range (d + 1) ×ˢ Finset.range (r + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hf, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hdim i hi), Nat.lt_succ_of_le (hdeg i hi)⟩
  have hinj : Set.InjOn f (Finset.range N) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_ge i j with h | h
    · rcases hdec i j h hj with h1 | ⟨h1, h2⟩
      · exact absurd (congrArg Prod.fst hij) (by simp [hf]; omega)
      · exact absurd (congrArg Prod.snd hij) (by simp [hf]; omega)
    · have hji : j < i := by omega
      rcases hdec j i hji hi with h1 | ⟨h1, h2⟩
      · exact absurd (congrArg Prod.fst hij) (by simp [hf]; omega)
      · exact absurd (congrArg Prod.snd hij) (by simp [hf]; omega)
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_product] using this

/-- The bound is attained, so it is not vacuous: for every `d` and `r` there is a chain
of exactly `(d+1)(r+1)` steps meeting the hypotheses of `appNF_step_bound`.  Without
this, an unsatisfiable hypothesis would make the bound above say nothing. -/
theorem appNF_step_bound_sharp (d r : ℕ) :
    ∃ dimS deg : ℕ → ℕ,
      (∀ i < (d + 1) * (r + 1), dimS i ≤ d) ∧
      (∀ i < (d + 1) * (r + 1), deg i ≤ r) ∧
      (∀ i j, i < j → j < (d + 1) * (r + 1) →
        dimS j < dimS i ∨ (dimS j = dimS i ∧ deg j < deg i)) := by
  refine ⟨fun i => d - i / (r + 1), fun i => r - i % (r + 1), ?_, ?_, ?_⟩
  · intro i _; exact Nat.sub_le _ _
  · intro i _; exact Nat.sub_le _ _
  · intro i j hij hj
    have hr : 0 < r + 1 := Nat.succ_pos r
    have hdi := Nat.div_add_mod i (r + 1)
    have hdj := Nat.div_add_mod j (r + 1)
    have hmi := Nat.mod_lt i hr
    have hmj := Nat.mod_lt j hr
    have hjd : j / (r + 1) ≤ d := by
      have := (Nat.div_lt_iff_lt_mul hr).mpr hj
      omega
    have hid : i / (r + 1) ≤ j / (r + 1) := Nat.div_le_div_right (le_of_lt hij)
    rcases Nat.lt_or_ge (i / (r + 1)) (j / (r + 1)) with h | h
    · exact Or.inl (show d - j / (r + 1) < d - i / (r + 1) by omega)
    · have heq : i / (r + 1) = j / (r + 1) := le_antisymm hid h
      -- rewrite so the two `(r+1) * _` products are the SAME atom for omega
      rw [heq] at hdi
      exact Or.inr ⟨show d - j / (r + 1) = d - i / (r + 1) by omega,
                    show r - j % (r + 1) < r - i % (r + 1) by omega⟩

end NewtonBoundary
