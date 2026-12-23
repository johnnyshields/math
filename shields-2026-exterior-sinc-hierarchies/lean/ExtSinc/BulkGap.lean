/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib

/-!
# The uniform content of `lem:bulk-two-channel`

§9 `lem:bulk-two-channel` of `../shields-2026-exterior-sinc-hierarchies.tex` asserts three things
about a compact interval `I ⋐ (0,p_r)`, on top of the root geometry:

* `eq:bulk-gap`, that the two modulus ratios are bounded by a **single** `q_0 < 1` on `I` — the
  ratios are below `1` at each point by the geometry, and compactness is what makes one bound
  serve the whole interval;
* that the first `k+1` roots lie in a common bounded disk for `p ∈ I` — again compactness;
* that the one-sided boundary values of the exterior amplitude are conjugate,
  `𝒜_{k,-}(p) = \overline{𝒜_{k,+}(p)}`, and that writing `𝒜_{k,+} = A_re^{iδ_r}` gives `A_r > 0`.

Those three are proved here, each in the generic form that needs nothing about the staircase.
What is **not** proved is the input: that the pointwise gaps `s_{k-1}(p) < s_k(p)` and
`s_{k+1}(p) < s_{k+2}(p)` hold at each `p ∈ I`, and that the amplitude reflects, are statements
about the level set of `f(t) = 1 - 1/p` on the negative lobes, which this development does not
carry.  They enter below as hypotheses.

## Main results

* `exists_uniform_ratio_lt_one` — **`eq:bulk-gap`**: pointwise ratios below `1` on a compact set
  admit one common bound below `1`.
* `exists_uniform_bound` — a continuous family of moduli on a compact set is uniformly bounded.
* `tendsto_conj_boundary` — a reflecting function's two one-sided boundary values are conjugate.
* `polar_boundary` — and the upper one is `A_re^{iδ_r}` with `A_r > 0`.

Sorry-free.
-/

open Complex Filter Topology

namespace ExtSinc

/-- **`eq:bulk-gap`.**  Ratios below `1` at each point of a compact set are below a single `q_0 < 1`
throughout: the ratio is continuous, so it attains its maximum, and that maximum is one of the
values already known to be below `1`. -/
theorem exists_uniform_ratio_lt_one {I : Set ℝ} (hI : IsCompact I) (hIne : I.Nonempty)
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hgpos : ∀ p ∈ I, 0 < g p) (hlt : ∀ p ∈ I, f p < g p) :
    ∃ q : ℝ, q < 1 ∧ ∀ p ∈ I, f p / g p ≤ q := by
  have hcont : ContinuousOn (fun p => f p / g p) I :=
    hf.div hg fun p hp => (hgpos p hp).ne'
  obtain ⟨p₀, hp₀, hmax⟩ := hI.exists_isMaxOn hIne hcont
  refine ⟨f p₀ / g p₀, ?_, fun p hp => hmax hp⟩
  rw [div_lt_one (hgpos p₀ hp₀)]
  exact hlt p₀ hp₀

/-- A continuous family of moduli on a compact set lies in a common disk — the lemma's "the first
`k+1` roots lie in a common bounded disk for `p ∈ I`". -/
theorem exists_uniform_bound {I : Set ℝ} (hI : IsCompact I) (hIne : I.Nonempty)
    {ι : Type*} [Finite ι] [Nonempty ι] {r : ι → ℝ → ℝ}
    (hr : ∀ i, ContinuousOn (r i) I) :
    ∃ M : ℝ, ∀ p ∈ I, ∀ i, r i p ≤ M := by
  have : Fintype ι := Fintype.ofFinite ι
  have hb : ∀ i : ι, ∃ M : ℝ, ∀ p ∈ I, r i p ≤ M := by
    intro i
    obtain ⟨p₀, hp₀, hmax⟩ := hI.exists_isMaxOn hIne (hr i)
    exact ⟨r i p₀, fun p hp => hmax hp⟩
  choose M hM using hb
  exact ⟨Finset.univ.sup' Finset.univ_nonempty M, fun p hp i =>
    (hM i p hp).trans (Finset.le_sup' M (Finset.mem_univ i))⟩

/-- **The two one-sided boundary values are conjugate.**  A function commuting with conjugation
takes conjugate values at conjugate points, so the limit from below is the conjugate of the limit
from above.  This is the lemma's `𝒜_{k,-}(p) = \overline{𝒜_{k,+}(p)}`. -/
theorem tendsto_conj_boundary {A : ℂ → ℂ} {p : ℝ} {L : ℂ}
    (hrefl : ∀ z : ℂ, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (h : Tendsto (fun ε : ℝ => A ((p : ℂ) + (ε : ℂ) * I)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ => A ((p : ℂ) - (ε : ℂ) * I)) (𝓝[>] 0) (𝓝 (starRingEnd ℂ L)) := by
  have hcong : ∀ ε : ℝ, A ((p : ℂ) - (ε : ℂ) * I)
      = starRingEnd ℂ (A ((p : ℂ) + (ε : ℂ) * I)) := by
    intro ε
    rw [← hrefl]
    congr 1
    simp [Complex.ext_iff]
  simpa only [hcong, Function.comp_def] using
    (Complex.continuous_conj.continuousAt.tendsto.comp h)

/-- **The polar form of the upper boundary value.**  A nonzero amplitude is `A_r e^{iδ_r}` with
`A_r > 0`, which is the lemma's normalization of `𝒜_{k,+}`. -/
theorem polar_boundary {L : ℂ} (hL : L ≠ 0) :
    0 < ‖L‖ ∧ L = (‖L‖ : ℂ) * Complex.exp (Complex.arg L * I) :=
  ⟨norm_pos_iff.mpr hL, (Complex.norm_mul_exp_arg_mul_I L).symm⟩

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_uniform_ratio_lt_one' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_ratio_lt_one

/--
info: 'ExtSinc.exists_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_bound

/--
info: 'ExtSinc.tendsto_conj_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_conj_boundary

/--
info: 'ExtSinc.polar_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms polar_boundary

end ExtSinc
