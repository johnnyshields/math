-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Arithmetic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Arithmetic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Arithmetic.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.ChartScore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the positive coincident attachment phases

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`; `lem:coincident-width`, `eq:coincident-charge`, `eq:two-coincident-counts`,
`lem:mark-pair`, `lem:one-coincident-entry`, `lem:coincident-reader`, `prop:two-coincident`,
`prop:one-coincident`).

The integer content of each step: the zero-offset covariance and width descent of the gcd
stripping, the equal-width and copy-count equations of two coincident marks, the valuation count
that confines every internal marked class to the two primes, the width and phase equations of one
coincident mark, the comparison-range and clock bounds, the count of highest-pole paths, the
synchronization of an `A`-periodic slot word by a step `B` coprime to `A`, the signs of the
leading coefficients of the three graph sums, and the score comparison of the forbidden finer
chart.  The diagram-theoretic content (actual charts, full hats, Hall operators, the residue
calculation) is not formalized here.

Sorry-free.

**Differs from the paper's route.**  Each numerical step is proved from its displayed equalities
alone, with the row, gap and range relations taken as hypotheses on integers.
-/

namespace SkewRibbonPeriod

/-! ### Zero-offset descent (`lem:coincident-width`) -/

/-- The covariance `0 = θ_lower + ε d θ_upper` with `|θ_lower| < d` forces both offsets zero. -/
theorem offsets_zero {d θl θu ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hd : 0 < d)
    (h : 0 = θl + ε * d * θu) (hl : |θl| < d) : θl = 0 ∧ θu = 0 := by
  have habs : |θl| = d * |θu| := by
    have : θl = -(ε * d * θu) := by linarith
    rw [this, abs_neg, abs_mul, abs_mul]
    rcases hε with rfl | rfl <;> simp [abs_of_pos hd, mul_comm]
  have hθu : θu = 0 := by
    by_contra hne
    have : 1 ≤ |θu| := Int.one_le_abs hne
    nlinarith
  subst hθu
  exact ⟨by simpa using habs, rfl⟩

/-- The width after stripping a lower factor of period `d` and width `v < d`: `(u - v) / d`
is `⌊u / d⌋`. -/
theorem width_after_strip {u v d : ℕ} (hv : v < d) (hvu : v ≤ u) (h : d ∣ u - v) :
    (u - v) / d = u / d := by
  obtain ⟨q, hq⟩ := h
  have hu : u = v + d * q := by omega
  rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < d), hu, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hv, zero_add]

/-- After stripping a product `D₀` of periods dividing `g`, a width at least `g` stays at least
`g / D₀ ≥ 1`. -/
theorem width_ge_after_strip {g D₀ u : ℕ} (hg : 0 < g) (hD : D₀ ∣ g) (hu : g ≤ u) :
    1 ≤ g / D₀ ∧ g / D₀ ≤ u / D₀ := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hg hD) (Nat.pos_of_dvd_of_pos hD hg), ?_⟩
  exact Nat.div_le_div_right hu

/-- Rewriting the charge equation `|θ| = w - u` as an integer statement when `w ≥ u`. -/
theorem charge_abs {w u : ℕ} (hwu : u ≤ w) (θ : ℤ) (h : |θ| = ((w - u : ℕ) : ℤ)) :
    |θ| + u = w := by
  rw [h]; omega

/-- Heights: the three-line recursion is a partition of the residues `0 ≤ r < d` when
`σ ≤ v ≤ d`. -/
theorem residue_trichotomy {σ v d r : ℕ} (_hσ : σ ≤ v) (_hvd : v ≤ d) (hr : r < d) :
    (r < σ) ∨ (σ ≤ r ∧ r < v) ∨ (v ≤ r ∧ r < d) := by omega

/-! ### Two coincident marks (`eq:two-coincident-counts`, `lem:mark-pair`) -/

/-- Two coincident widths in `[2, g-1]` congruent modulo `g` are equal. -/
theorem coincident_widths_eq {g u u' : ℕ} (hu : u < g) (hu' : u' < g) (h : u ≡ u' [MOD g]) :
    u = u' :=
  Nat.ModEq.eq_of_lt_of_lt h hu hu'

/-- The copy counts of two coincident ribbons: `N = M p + u = J q + u` with `p = A g`,
`q = B g`, `M = μ B`, `J = μ A` collapse to `N = μ A B g + u`. -/
theorem two_coincident_span {A B g μ M J p q N u : ℕ} (hp : p = A * g) (hq : q = B * g)
    (hM : M = μ * B) (hJ : J = μ * A) (hN : N = M * p + u) :
    N = μ * A * B * g + u ∧ N = J * q + u := by
  subst hp hq hM hJ hN
  constructor <;> ring

/-- The valuation count of `lem:mark-pair`: a prime outside the pair with `n_E` and `n_U`
occurrences has `M n_E = J n_U`, hence `B n_E = A n_U` with `n_E < A`, `n_U < B`, and
coprimality forces both to vanish. -/
theorem seam_counts_zero {A B μ nE nU : ℕ} (hco : Nat.Coprime A B) (hμ : 0 < μ)
    (h : (μ * B) * nE = (μ * A) * nU) (hE : nE < A) : nE = 0 ∧ nU = 0 := by
  have h1 : B * nE = A * nU := by
    have : μ * (B * nE) = μ * (A * nU) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hμ this
  have hA : A ∣ nE := by
    have : A ∣ B * nE := ⟨nU, h1⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hco this
  have hnE : nE = 0 := Nat.eq_zero_of_dvd_of_lt hA hE
  subst hnE
  have : A * nU = 0 := by simpa using h1.symm
  rcases Nat.mul_eq_zero.mp this with hA0 | hnU
  · omega
  · exact ⟨rfl, hnU⟩

/-! ### One coincident mark (`lem:one-coincident-entry`) -/

/-- Width equation: `w ≡ u (mod g)` and `u < w` give `w = u + k g` with `k ≥ 1`. -/
theorem one_coincident_width {g u w : ℕ} (huw : u < w) (h : w ≡ u [MOD g]) :
    ∃ k, 1 ≤ k ∧ w = u + k * g := by
  have hd : g ∣ w - u := (Nat.modEq_iff_dvd' huw.le).mp h.symm
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, by rw [Nat.mul_comm k g]; omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · omega
  · exact hk0

/-- The phases of the wide side: `|s - t| = k g` with `t < s` give `s = t + k g`. -/
theorem wide_phase {s t k g : ℤ} (h : |s - t| = k * g) (hts : t < s) :
    s = t + k * g := by
  rw [abs_of_pos (by linarith)] at h
  linarith

/-! ### The comparison range and clocks (`lem:coincident-reader`) -/

/-- Primitive two-coincident regime: `L = A B`, `r = L - B = B (A - 1) ≥ A - 1`. -/
theorem range_two {A B : ℕ} (hB : 2 ≤ B) (hA : 2 ≤ A) :
    A * B - B = B * (A - 1) ∧ A - 1 ≤ B * (A - 1) := by
  refine ⟨?_, ?_⟩
  · rcases A with _ | A
    · omega
    · simp [Nat.mul_succ, mul_comm]
  · exact Nat.le_mul_of_pos_left _ (by omega)

/-- Exactly-one regime: `L = m A = j B + k` with `m, j ≥ 2`, `k ≥ 1` gives `r = L - B ≥ A`,
in either ordering of `A, B`. -/
theorem range_one {A B m j k L : ℕ} (hm : 2 ≤ m) (hj : 2 ≤ j) (hk : 1 ≤ k)
    (hL1 : L = m * A) (hL2 : L = j * B + k) : A ≤ L - B := by
  rcases le_or_gt B A with hBA | hAB
  · have : 2 * A ≤ L := by rw [hL1]; exact Nat.mul_le_mul_right _ hm
    omega
  · have : 2 * B ≤ j * B := Nat.mul_le_mul_right _ hj
    omega

/-- The actual clock of the wide row chart: `B g (j - 1) + k g = r g` for `r = (j-1) B + k`. -/
theorem wide_clock {B g j k : ℕ} :
    B * g * (j - 1) + k * g = ((j - 1) * B + k) * g := by
  ring

/-- The remaining length after a long edge `i → i + B`: `r` short edges, and `i + B ≤ L`
exactly when `i ≤ r = L - B`. -/
theorem pole_paths_count {L B : ℕ} (hB : B ≤ L) :
    (Finset.filter (fun i => i + B ≤ L) (Finset.range (L + 1))) = Finset.range (L - B + 1) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- A path with one long edge starting at `i ≤ r` has `r` short edges in total. -/
theorem path_short_edges {L B i : ℕ} (hi : i ≤ L - B) (hB : B ≤ L) :
    i + B + (L - B - i) = L := by omega

/-- The forbidden finer chart: score `(u, g + u) < (u, A g + u)` for `A ≥ 2`. -/
theorem finer_score_lt {A g u : ℕ} (hA : 2 ≤ A) (hg : 0 < g) :
    score g u < score (A * g) u := by
  rw [score_lt_iff_period_lt]
  nlinarith

/-! ### Synchronization of the marked slots (`eq:literal-mark-slots`) -/

/-- A word on `[0, L]` of period `A` (`f i = f (i % A)`) on which `f i = f (i + B)` for
`0 ≤ i ≤ r = L - B`, with `A - 1 ≤ r` and `gcd (A, B) = 1`, is constant on `[0, L]`. -/
theorem slot_word_constant {α : Type*} {A B L : ℕ} (hA : 0 < A) (hco : Nat.Coprime A B)
    (hr : A - 1 ≤ L - B) (_hBL : B ≤ L) (f : ℕ → α)
    (hper : ∀ i, i ≤ L → f i = f (i % A))
    (hstep : ∀ i, i ≤ L - B → f i = f (i + B)) : ∀ i, i ≤ L → f i = f 0 := by
  have hg : ∀ a, a < A → f a = f ((a + B) % A) := by
    intro a ha
    have h1 := hstep a (by omega)
    have h2 := hper (a + B) (by omega)
    rw [h1, h2]
  have hk : ∀ k, f (k * B % A) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k * B % A < A := Nat.mod_lt _ hA
      have := hg _ hlt
      rw [← ih, this]
      congr 1
      rw [Nat.succ_mul, Nat.mod_add_mod]
  intro i hi
  rw [hper i hi]
  -- every residue is a multiple of `B` modulo `A`
  have hex : ∃ k, k * B % A = i % A := by
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime i hco.symm hA.ne'
    exact ⟨m, by rw [Nat.mul_comm]; exact hm⟩
  obtain ⟨k, hk'⟩ := hex
  rw [← hk', hk]

/-! ### Signs of the leading coefficients (`eq:coincident-leading`, `eq:class-balance`) -/

/-- Positive clock `θ = r g - u`: each nonliteral edge of the first graph is strictly negative,
since `1 ≤ z ≤ u - 1 < g ≤ r g`. -/
theorem lead_edge_pos_clock {u g r z : ℤ} (hz1 : 1 ≤ z) (hzu : z ≤ u - 1) (hug : u < g)
    (hr : 1 ≤ r) : 0 < z ∧ 0 < u - z + (r * g - u) := by
  constructor
  · omega
  · nlinarith

/-- Negative clock `θ = -r g - u`: with the balance `Σ_{E∖F} P = Σ_{F∖E} P = S`, the leading
coefficient is at least `(r g - u + 2) S`. -/
theorem lead_sum_neg_clock {ι : Type*} [DecidableEq ι] (E F : Finset ι) (P z : ι → ℤ) {u g r S : ℤ}
    (hP : ∀ i, 0 ≤ P i) (hz1 : ∀ i ∈ E ∪ F, 1 ≤ z i) (hzu : ∀ i ∈ E ∪ F, z i ≤ u - 1)
    (hbalE : ∑ i ∈ E, P i = S) (hbalF : ∑ i ∈ F, P i = S) :
    (r * g - u + 2) * S ≤
      -(∑ i ∈ E, z i * P i) - ∑ i ∈ F, (u - z i + (-r * g - u)) * P i := by
  have hE : ∑ i ∈ E, z i * P i ≤ (u - 1) * S := by
    rw [← hbalE, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hzu i (Finset.mem_union_left _ hi)) (hP i)
  have hF : (r * g + 1) * S ≤ ∑ i ∈ F, (r * g + z i) * P i := by
    rw [← hbalF, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hP i)
    have := hz1 i (Finset.mem_union_right _ hi); linarith
  have : ∑ i ∈ F, (u - z i + (-r * g - u)) * P i = -∑ i ∈ F, (r * g + z i) * P i := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  nlinarith

end SkewRibbonPeriod
