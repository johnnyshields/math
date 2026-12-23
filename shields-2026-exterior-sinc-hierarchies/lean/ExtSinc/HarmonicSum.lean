/-
# The neutral-model harmonic identity

Formalizes the finite partial-fraction sum behind the confluent shift of
`../shields-2026-exterior-sinc-hierarchies.tex`, §11 «Bessel and neutral
models» (`sec:0f1`, `cor:neutral-staircase-global`):
\[
  \sum_{s=1}^{r-1}\frac1{(s-r)(s+r-1)}=-\frac{H_{2r-2}}{2r-1},
\]
where `H_m = ∑_{j=1}^m 1/j`.  Writing `n = r-1` and `i = s-1`, the sum is the
range-indexed `neutralPFSum n`; the identity is `neutralPFSum_eq`.  It feeds the
neutral shift `β^{neu}_r = 2r - 3/2 - (2r-1)H_{2r-2}`
(`eq:neutral-staircase-beta`) assembled in `BesselNeutral`.

Purely combinatorial: partial fractions per term, then two harmonic-number
decompositions by reindexing.  Sorry-free and axiom-clean.
-/
import Mathlib

open scoped BigOperators

namespace ExtSinc

/-- The harmonic number `H_m` is Mathlib's `harmonic`, which is rational-valued;
everything here is real, so this is the cast, written as the sum of reciprocals
the partial fractions below produce. -/
theorem harmonic_cast (m : ℕ) :
    ((harmonic m : ℚ) : ℝ) = ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  exact Finset.sum_congr rfl fun i _ => (one_div _).symm

/-- Paper §11 `cor:neutral-staircase-global` — the range-indexed neutral sum
`∑_{i=0}^{n-1} 1/((i-n)(i+n+1))`, equal to `∑_{s=1}^{r-1} 1/((s-r)(s+r-1))` for
`n = r-1` (via `i = s-1`). -/
noncomputable def neutralPFSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) - (n : ℝ)) * ((i : ℝ) + (n : ℝ) + 1))

/-- Reindexing lemma: `∑_{i<n} 1/(i-n) = -H_n`.  Reflect `i ↦ n-1-i`, giving the
`-1/(i+1)` terms. -/
private theorem sum_lower_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) - (n : ℝ)) = - (harmonic n : ℝ) := by
  rw [harmonic_cast]
  rw [← Finset.sum_range_reflect (fun i => (1 : ℝ) / ((i : ℝ) - (n : ℝ))) n,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
    rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast, show (n : ℝ) - 1 - (i : ℝ) - (n : ℝ) = -((i : ℝ) + 1) from by ring, div_neg]

/-- Reindexing lemma: `∑_{i<n} 1/(i+n+1) = H_{2n} - H_n`.  Split
`range (2n) = range n ⊎ (n + range n)`. -/
private theorem sum_upper_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + (n : ℝ) + 1)
      = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  have hsplit : ((harmonic (2 * n) : ℚ) : ℝ)
      = ((harmonic n : ℚ) : ℝ) + ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + (n : ℝ) + 1) := by
    rw [harmonic_cast, harmonic_cast]
    rw [two_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring_nf
  linarith [hsplit]

/-- **Paper §11 `cor:neutral-staircase-global`.**  The neutral partial-fraction
sum evaluates to `-H_{2n}/(2n+1)`:
\[
  \sum_{i=0}^{n-1}\frac1{(i-n)(i+n+1)}=-\frac{H_{2n}}{2n+1}.
\]
With `n = r-1` this is `∑_{s=1}^{r-1} 1/((s-r)(s+r-1)) = -H_{2r-2}/(2r-1)`. -/
theorem neutralPFSum_eq (n : ℕ) :
    neutralPFSum n = - (harmonic (2 * n) : ℝ) / (2 * (n : ℝ) + 1) := by
  -- Per-term partial fraction, valid since the denominators are nonzero on `range n`.
  have hpf : ∀ i ∈ Finset.range n,
      (1 : ℝ) / (((i : ℝ) - (n : ℝ)) * ((i : ℝ) + (n : ℝ) + 1))
        = 1 / (2 * (n : ℝ) + 1)
          * (1 / ((i : ℝ) - (n : ℝ)) - 1 / ((i : ℝ) + (n : ℝ) + 1)) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have h1 : ((i : ℝ) - (n : ℝ)) ≠ 0 := by
      have : (i : ℝ) < (n : ℝ) := by exact_mod_cast hin
      linarith
    have h2 : ((i : ℝ) + (n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  unfold neutralPFSum
  rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_lower_eq, sum_upper_eq]
  ring

end ExtSinc
