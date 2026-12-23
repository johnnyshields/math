-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/HallActivity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/HallActivity.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/HallActivity.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.MixedChain
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Hall activity and products

«Discrete interiors at a common period» (`sec:discrete`, `lem:hall-activity`) of
`shields-2026-skew-marked-factor.tex`.
-/

noncomputable section

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-- For nonzero factors, the derivative cannot cancel between factors of a product if the
iterates vanish separately beyond finite orders. The proof uses the last term of the iterated
Leibniz formula rather than the polynomial exponential. -/
theorem derivation_mul_ne_zero_of_active (δ : Derivation ℚ Lambda Lambda) {f g : Lambda}
    {m n : ℕ} (hf : δ^[m] f ≠ 0) (hg : δ^[n] g ≠ 0)
    (hf0 : δ^[m + 1] f = 0) (hg0 : δ^[n + 1] g = 0) (hmn : 0 < m + n) :
    δ (f * g) ≠ 0 := by
  have vanishes {x : Lambda} {j k : ℕ} (h : δ^[j] x = 0) (hjk : j ≤ k) : δ^[k] x = 0 := by
    have e : k = (k - j) + j := by omega
    rw [e, Function.iterate_add_apply, h, derivation_iterate_zero]
  have hlast : δ^[m + n] (f * g) ≠ 0 := by
    rw [derivation_iterate_mul, Finset.sum_eq_single (m, n)]
    · rw [nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (mul_ne_zero hf hg)
    · rintro ⟨i, j⟩ hmem hne
      have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      have hn' : i ≠ m := by
        intro hi
        apply hne
        exact Prod.ext hi (by simp only at hij; omega)
      rcases lt_or_gt_of_ne hn' with h | h
      · have hz := vanishes hg0 (k := j) (by simp only at hij h; omega)
        simp [hz]
      · have hz := vanishes hf0 (k := i) (by omega)
        simp [hz]
    · intro h
      exact False.elim (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
  intro h
  exact hlast (vanishes (show δ^[1] (f * g) = 0 by simpa using h) (by omega))

private theorem pderiv_eq_zero_below_weight {f : Lambda} {a : ℕ}
    (hf : IsWeightedHomogeneous degWeight f a) {k : ℕ+} (hk : a < (k : ℕ)) :
    pderiv k f = 0 := by
  ext d
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have hn : Finsupp.weight degWeight (d + Finsupp.single k 1) ≠ a := by
    rw [map_add, Finsupp.weight_single]
    simp only [degWeight, one_smul]
    omega
  rw [hf.coeff_eq_zero _ hn, zero_mul]
  rfl

/-- The part of the Hall derivation preserving the number of complete-generator factors. -/
def hallTopDeriv (k : ℕ+) : Derivation ℚ Lambda Lambda :=
  pDeriv (k : ℕ) - MvPolynomial.pderiv k

private theorem hall_top_iterate_eq_zero_of_weight {k : ℕ+} :
    ∀ (j a : ℕ) {f : Lambda}, IsWeightedHomogeneous degWeight f a → a < j →
      (hallTopDeriv k)^[j] f = 0 := by
  intro j
  induction j with
  | zero => intro a f hf h; omega
  | succ j ih =>
    intro a f hf ha
    rw [Function.iterate_succ_apply]
    by_cases hk : a < (k : ℕ)
    · have hz : hallTopDeriv k f = 0 := by
        rw [hallTopDeriv, Derivation.sub_apply, pDeriv_eq_zero_of_weight_lt hf hk,
          pderiv_eq_zero_below_weight hf hk, sub_self]
      rw [hz, derivation_iterate_zero]
    · have hw : IsWeightedHomogeneous degWeight (hallTopDeriv k f) (a - (k : ℕ)) := by
        rw [hallTopDeriv, Derivation.sub_apply]
        exact (homogeneous_pDeriv hf k.pos).sub (hf.pderiv (by change a - (k : ℕ) + k = a; omega))
      exact ih _ hw (by have := k.pos; omega)

/-- The degree-preserving part of the Hall derivation is locally nilpotent: it still lowers
the ordinary symmetric-function weight by the positive shift. -/
theorem hall_top_locally_nilpotent (k : ℕ+) (f : Lambda) :
    ∃ j : ℕ, (hallTopDeriv k)^[j] f = 0 := by
  classical
  let δ := hallTopDeriv k
  have hm (j : ℕ) (s : Finset (ℕ+ →₀ ℕ)) (g : (ℕ+ →₀ ℕ) → Lambda) :
      δ^[j] (∑ d ∈ s, g d) = ∑ d ∈ s, δ^[j] (g d) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, map_sum]
  let N := f.weightedTotalDegree degWeight + 1
  have he : δ^[N] f = δ^[N] (∑ d ∈ f.support, monomial d (f.coeff d)) :=
    congrArg (fun q : Lambda => δ^[N] q) f.as_sum
  refine ⟨N, ?_⟩
  change δ^[N] f = 0
  rw [he, hm]
  refine Finset.sum_eq_zero fun d hd => hall_top_iterate_eq_zero_of_weight _ _
    (isWeightedHomogeneous_monomial _ _ _ rfl) ?_
  exact Nat.lt_succ_of_le (le_weightedTotalDegree _ hd)

private theorem exists_last_nonzero_iterate (δ : Derivation ℚ Lambda Lambda)
    {f : Lambda} (hf : f ≠ 0) (h : ∃ j : ℕ, δ^[j] f = 0) :
    ∃ m : ℕ, δ^[m] f ≠ 0 ∧ δ^[m+1] f = 0 := by
  have hn : Nat.find h ≠ 0 := by
    intro he
    have hx := Nat.find_spec h
    rw [he] at hx
    exact hf hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, Nat.find_min h (by rw [hm]; exact Nat.lt_succ_self _), ?_⟩
  simpa only [hm] using Nat.find_spec h

/-- A nonzero derivative cannot be canceled by multiplication with a nonzero polynomial
under the degree-preserving part of a Hall derivation. -/
theorem hall_top_mul_ne_zero (k : ℕ+) {f g : Lambda}
    (hf : hallTopDeriv k f ≠ 0) (hg : g ≠ 0) : hallTopDeriv k (f * g) ≠ 0 := by
  let δ := hallTopDeriv k
  have hf0 : f ≠ 0 := fun hz => hf (by rw [hz, map_zero])
  obtain ⟨m, hmf, h0f⟩ := exists_last_nonzero_iterate δ hf0 (hall_top_locally_nilpotent k f)
  obtain ⟨n, hmg, h0g⟩ := exists_last_nonzero_iterate δ hg (hall_top_locally_nilpotent k g)
  refine derivation_mul_ne_zero_of_active δ hmf hmg h0f h0g ?_
  have hm : m ≠ 0 := by
    intro h
    apply hf
    simpa only [h, zero_add, Function.iterate_one] using h0f
  omega

end SkewMarkedFactor
