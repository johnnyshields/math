/-
# The analytic Morse lemma at a quadratic critical point

Groundwork for `../shields-2026-exterior-sinc-hierarchies.tex`, §5 `sec:edge`.
The paper's local model at a negative critical point `τ̂_r` is the Morse inverse
`ψ` of `thm:double-pole` and `lem:weighted-divdiff`, characterized by
`f(ψ(w)) = m + κ w²` with `κ = f''(τ̂_r)/2`.  Producing `ψ` is the *analytic Morse
lemma*, which the pinned Mathlib revision does not carry and which is not in
flight.

The route, and what is done here:

1. **Order-two factorization** — `f - m` vanishes to order exactly two at `τ`
   (`f(τ) = m`, `f'(τ) = 0`, `f''(τ) ≠ 0`), so `f t - m = (t-τ)² • g t` near `τ`
   with `g` analytic and **`g τ = f''(τ)/2 ≠ 0`, proved rather than asserted** —
   differentiating the factorization twice at `τ` kills every term but `2 g τ`.
   That identification is what makes `κ` the paper's `κ = f''(τ̂_r)/2` and not an
   opaque nonzero constant, and it is carried through both later steps.  **Proved below** as
   `exists_quadratic_factor`, from `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`
   with the order pinned by `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`.
2. **Holomorphic square root** — `q = g/κ` is analytic with `q τ = 1`, and `1`
   lies in the slit plane, off `log`'s branch cut.  So `s = exp((log q)/2)` is an
   analytic square root of `q` near `τ` with `s τ = 1`, and `H t = (t-τ) s t`
   satisfies `f t - m = κ H t ²`, `H τ = 0`, `H' τ = 1`.  **Proved below** as
   `exists_morse_square`, via `analyticAt_clog` and `Complex.exp_log` — a shorter
   route than the continuous `Complex.exists_continuousOn_pow_eq`, which would
   still need upgrading from continuity to analyticity.
3. **Inversion** — `H τ = 0` and `H' τ = 1 ≠ 0`, so `H` has a local analytic
   inverse `ψ` with `ψ 0 = τ`, giving `f(ψ(w)) = m + κw²`.  **Proved below** as
   `exists_morse_inverse`, from `AnalyticAt.analyticAt_localInverse` in
   `Analysis/Calculus/InverseFunctionTheorem/Analytic.lean` — Mathlib's analytic
   inverse function theorem.

All three steps are proved: the module is sorry-free and declares no `axiom`.
What Mathlib was missing was the *assembly*, not the ingredients.

The module stands over `ℂ`, while `CriticalConstants` is stated over `ℝ` (its
`omega` goes through `Real.sqrt`), so the two do not literally compose yet.  What
`κ = f''(τ)/2` supplies is the content of that link: it is the same `κ` as
`CriticalConstants.kappa` at real critical data, which is what the paper has.
-/
import Mathlib
import ExtSinc.CriticalConstants
import Shields.Analysis.Complex.MorseLemma

open Filter Topology

namespace ExtSinc

export Shields (exists_morse_inverse exists_morse_square exists_quadratic_factor)

variable {f : ℂ → ℂ} {τ m : ℂ}

/-! ### The link to `CriticalConstants`

`Morse` stands over `ℂ` and `CriticalConstants` over `ℝ`, so the two do not
compose directly.  They meet at real critical data, which is what the paper has:
`f` is Laguerre–Pólya, `τ̂_r` is real, and `f''(τ̂_r)` is real and positive. -/

/-- **Paper §5 `thm:double-pole`.**  The Morse coefficient *is* `kappa`.  Since
`CriticalConstants.kappa` is stated over an arbitrary field, this is a literal
identity over `ℂ` and not a transfer across a coercion: the `κ` produced by
`exists_morse_inverse` is the same constant `betaPure` and `betaStaircase` are
built from. -/
theorem morse_kappa_eq_kappa {κ : ℂ} (hκ : κ = iteratedDeriv 2 f τ / 2) :
    κ = kappa (iteratedDeriv 2 f τ) := by
  rw [hκ, kappa]

/-- **Paper §5 `thm:double-pole`.**  The Morse lemma stated with the paper's own
constant: at a quadratic critical point there is an analytic `ψ` with `ψ 0 = τ`
and `f(ψ(w)) = m + κ w²` where `κ = kappa (f''(τ))`.  This is the local model
`lem:weighted-divdiff` runs on. -/
theorem exists_morse_inverse_kappa (hf : AnalyticAt ℂ f τ) (hm : f τ = m)
    (h1 : deriv f τ = 0) (h2 : iteratedDeriv 2 f τ ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = τ ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = m + kappa (iteratedDeriv 2 f τ) * w ^ 2 := by
  obtain ⟨ψ, κ, hκv, _hκ, hψa, hψ0, _hψd, heq, _⟩ := exists_morse_inverse hf hm h1 h2
  exact ⟨ψ, hψa, hψ0, by rw [← morse_kappa_eq_kappa hκv]; exact heq⟩

/-! ### The packet pair

Paper §6 `lem:packet-regularization` and §7 `lem:edge-packet` work with a *packet*:
the two solutions `ξ_±(c)` of `f(t) = c` that collide as `c → c_*`.  Near a
quadratic critical point the Morse coordinate exhibits them outright — they are
`ψ(w)` and `ψ(-w)` — so the local root count that Rouché would otherwise supply
comes free from the local model.

The pinned Mathlib revision has no Rouché, no argument principle and no winding
number, and none is in flight.  `ArgumentPrinciple` builds the argument principle
for a factored function and the deformation argument on top of it, but the §4 root
counts need Rouché unconditionally, which is not reached there.  This is the local
statement, and it is the one the packet construction actually consumes. -/

/-- **The packet pair.**  Paper §6 `lem:packet-regularization`.  Near a quadratic
critical point, the level `f(t) = m + κw²` has the two solutions `ψ(±w)`, and they
are *distinct* for small `w ≠ 0`.  This is the colliding pair `ξ_±` that the
packet machinery regularizes, obtained from the Morse coordinate rather than from
a root count. -/
theorem exists_packet_pair (hf : AnalyticAt ℂ f τ) (hm : f τ = m)
    (h1 : deriv f τ = 0) (h2 : iteratedDeriv 2 f τ ≠ 0) :
    ∃ (ψ : ℂ → ℂ) (κ : ℂ), κ ≠ 0 ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = τ ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        f (ψ w) = m + κ * w ^ 2 ∧ f (ψ (-w)) = m + κ * w ^ 2 ∧ (w ≠ 0 → ψ w ≠ ψ (-w)) := by
  obtain ⟨ψ, κ, _hκv, hκ, hψa, hψ0, _hψd, heq, s, hs, hinj⟩ := exists_morse_inverse hf hm h1 h2
  refine ⟨ψ, κ, hκ, hψa, hψ0, ?_⟩
  -- Shrink to a symmetric neighborhood inside `s` on which the level identity holds.
  have hneg : ∀ᶠ w in 𝓝 (0 : ℂ), -w ∈ s := by
    have : Filter.Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    exact this hs
  have hsw : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ s := hs
  have heqn : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ (-w)) = m + κ * w ^ 2 := by
    have hn : Filter.Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    filter_upwards [hn.eventually heq] with w hw
    rw [hw]; ring
  filter_upwards [heq, heqn, hsw, hneg] with w h1' h2' hws hnws
  refine ⟨h1', h2', fun hw0 hc => hw0 ?_⟩
  have := hinj hws hnws hc
  linear_combination this / 2

end ExtSinc
