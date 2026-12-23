/-
# Critical-scale constants of the sinc edge

Formalizes the closed-form constant identities of
`../shields-2026-exterior-sinc-hierarchies.tex`:

* §5 «The quadratic-collision model» (`sec:edge`, `thm:double-pole`): the edge
  scale `𝒞 = (π²/2) p_c² f''(τ) τ²` and the pure-pole shift
  `β = 1 + τ f'''(τ)/(3 f''(τ))`.
* §5 (`lem:weighted-divdiff`, `eq:weighted-beta`): the weighted shift
  `β_H = α + τ f'''(τ)/(3 f''(τ)) − τ ∂_tH/H`.
* §2 «Main results» (`sec:main`) and §7 (`thm:hierarchy`, `eq:staircase-beta`):
  the staircase shift
  `β_r = k + τ f'''(τ)/(3 f''(τ)) + 2τ ∑_{ℓ=1}^{k-1} 1/(η_ℓ − τ)`,
  and its identity with the weighted shift at `α = 2 − k`,
  `∂_tW_r/W_r = 2 ∑ (1/(τ − η_ℓ) − 1/τ)` — the algebra of the `thm:hierarchy`
  β-computation.  The inner poles `η_ℓ` are the binder `zeta` below.

Every statement here is an elementary field identity; nothing analytic is used.
The constants split by what they need: `kappa` and the `β` family are rational
expressions and are stated over an arbitrary field, so `Morse` uses the *same*
`kappa` over `ℂ` that the edge machinery uses over `ℝ`; `omega` and `scaleConst`
stay real, needing `Real.sqrt` and `Real.pi` respectively.  Sorry-free and
axiom-clean.
-/
import Mathlib

open scoped BigOperators

namespace ExtSinc

/-! ### Edge scale `𝒞` and the pure shift `β` (§5 `thm:double-pole`)

The constants split by what they need.  `kappa` and the `β` family are rational
expressions in the critical data and are stated over an arbitrary field, so the
complex-analytic `Morse` can use the same `kappa` the real edge machinery does.
`omega` and `scaleConst` stay over `ℝ`: the first needs `Real.sqrt`, the second
`Real.pi`, and neither has a field-general reading. -/

section Field

variable {K : Type*} [Field K]

/-- Paper §5 `thm:double-pole` — the leading Taylor coefficient `κ = f''(τ)/2`
of `f − m` at the critical point.  Field-general: this is the constant the local
model of `Morse` produces over `ℂ` and the edge machinery consumes over `ℝ`. -/
noncomputable def kappa (f2 : K) : K := f2 / 2

end Field

/-! ### The two constants that need `ℝ`

`omega` needs `Real.sqrt` and `scaleConst` needs `Real.pi`, so both stay real. -/

/-- The microscopic frequency `ω = 1/(p_c τ √κ)`.  **`ω` is not a paper
constant** — `thm:double-pole` defines only `κ`, `𝒞` and `β`, and the
manuscript's `\omega` is an unrelated §4 proof variable.  It is introduced here
so that `scaleConst_eq` can state `𝒞 = π²/ω²` as an independent route to the same
number, which is a cross-check rather than a paper claim. -/
noncomputable def omega (pc tau f2 : ℝ) : ℝ := 1 / (pc * tau * Real.sqrt (kappa f2))

/-- Paper §5 `thm:double-pole` and §2 `sec:main` — the edge scale
`𝒞 = (π²/2) p_c² f''(τ) τ²`. -/
noncomputable def scaleConst (pc tau f2 : ℝ) : ℝ :=
  Real.pi ^ 2 / 2 * pc ^ 2 * f2 * tau ^ 2

/-- **Paper §5 `thm:double-pole`.**  The two forms of the edge scale agree:
`𝒞 = π²/ω² = (π²/2) p_c² f''(τ) τ²`, whenever `f''(τ) > 0`.  (The identity is in
fact junk-safe at `p_c = 0` or `τ = 0`, so only positivity of the curvature is
needed.) -/
theorem scaleConst_eq (pc tau f2 : ℝ) (hf2 : 0 < f2) :
    Real.pi ^ 2 / (omega pc tau f2) ^ 2 = scaleConst pc tau f2 := by
  have hs : Real.sqrt (kappa f2) ^ 2 = kappa f2 := Real.sq_sqrt (by unfold kappa; linarith)
  unfold omega scaleConst
  rw [div_pow, one_pow, mul_pow, mul_pow, hs]
  unfold kappa
  field_simp

/-- The edge scale is positive on positive critical data: `p_c > 0`, `τ > 0` and
`f''(τ) > 0`. -/
theorem scaleConst_pos {pc tau f2 : ℝ} (hpc : 0 < pc) (htau : 0 < tau) (hf2 : 0 < f2) :
    0 < scaleConst pc tau f2 := by
  unfold scaleConst
  positivity

section Field

variable {K : Type*} [Field K]

/-- Paper §5 `thm:double-pole` — the pure double-pole phase shift
`β = 1 + τ f'''(τ)/(3 f''(τ))`. -/
noncomputable def betaPure (tau f2 f3 : K) : K := 1 + tau * f3 / (3 * f2)

/-! ### Weighted shift `β_H` (§5 `lem:weighted-divdiff`, `eq:weighted-beta`) -/

/-- Paper §5 `eq:weighted-beta` — the weighted phase shift
`β_H = α + τ f'''(τ)/(3 f''(τ)) − τ ∂_tH/H`.  Here `dHratio` is `∂_tH(τ,p_c)/H(τ,p_c)`. -/
noncomputable def betaWeighted (α tau f2 f3 dHratio : K) : K :=
  α + tau * f3 / (3 * f2) - tau * dHratio

/-- **Paper §5 `thm:double-pole` vs `lem:weighted-divdiff`.**  For `H ≡ 1`
(`dHratio = 0`) and `α = 1`, the weighted shift is the pure shift. -/
theorem betaWeighted_H_one (tau f2 f3 : K) :
    betaWeighted 1 tau f2 f3 0 = betaPure tau f2 f3 := by
  unfold betaWeighted betaPure; ring

/-! ### Staircase shift `β_r` (§2 `sec:main`, §7 `eq:staircase-beta`) -/

/-- Paper §2 `sec:main` / §7 `eq:staircase-beta` — the staircase phase shift
`β_r = k + τ f'''(τ)/(3 f''(τ)) + 2τ ∑_{ℓ=1}^{k-1} 1/(η_ℓ − τ)`, with
`innerSum = ∑_{ℓ=1}^{k-1} 1/(η_ℓ − τ)`.  Here `k` is the inner-pole count, which
the paper carries inside the formula rather than as a second subscript. -/
noncomputable def betaStaircase (k : ℕ) (tau f2 f3 innerSum : K) : K :=
  (k : K) + tau * f3 / (3 * f2) + 2 * tau * innerSum

/-- Paper §7 `thm:hierarchy` proof — the inner residue-Vandermonde
log-derivative `∂_tW_r/W_r = 2 ∑_{ℓ=1}^{k-1} (1/(τ − η_ℓ) − 1/τ)`. -/
noncomputable def logDerivW (k : ℕ) (tau : K) (zeta : ℕ → K) : K :=
  2 * ∑ ℓ ∈ Finset.range (k - 1), (1 / (tau - zeta ℓ) - 1 / tau)

/-- Paper §7 `thm:hierarchy` proof — the inner-pole sum
`∑_{ℓ=1}^{k-1} 1/(η_ℓ − τ)`. -/
noncomputable def innerSumS (k : ℕ) (tau : K) (zeta : ℕ → K) : K :=
  ∑ ℓ ∈ Finset.range (k - 1), 1 / (zeta ℓ - tau)

/-- **Paper §7 `thm:hierarchy` β-computation.**  Feeding `α = 2 − k` and the
inner log-derivative `∂_tW_r/W_r` into the weighted shift `eq:weighted-beta`
yields the staircase shift `eq:staircase-beta`.  Requires `τ ≠ 0`, `f''(τ) ≠ 0`. -/
theorem betaStaircase_eq (k : ℕ) (hk : 1 ≤ k) (tau f2 f3 : K) (zeta : ℕ → K)
    (htau : tau ≠ 0) (hf2 : f2 ≠ 0) :
    betaWeighted (2 - (k : K)) tau f2 f3 (logDerivW k tau zeta)
      = betaStaircase k tau f2 f3 (innerSumS k tau zeta) := by
  -- `∑ 1/(τ−ζ) = −∑ 1/(ζ−τ)` (junk-safe: pairwise sum vanishes).
  have hSf : (∑ ℓ ∈ Finset.range (k - 1), (1 : K) / (tau - zeta ℓ))
      = -(∑ ℓ ∈ Finset.range (k - 1), 1 / (zeta ℓ - tau)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by
      rw [show zeta ℓ - tau = -(tau - zeta ℓ) from by ring, div_neg, neg_neg]
  -- Split the log-derivative sum into the inner sum and the constant `1/τ` sum.
  have hsum : (∑ ℓ ∈ Finset.range (k - 1), ((1 : K) / (tau - zeta ℓ) - 1 / tau))
      = -(∑ ℓ ∈ Finset.range (k - 1), 1 / (zeta ℓ - tau)) - (↑(k - 1)) / tau := by
    rw [Finset.sum_sub_distrib, hSf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hk1 : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  unfold betaWeighted betaStaircase logDerivW innerSumS
  rw [hsum, hk1]
  field_simp
  ring

end Field

end ExtSinc
