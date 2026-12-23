/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.NoMarkov
import EdreiRecon.FunctorLimit
import EdreiRecon.TerminalAnchor

/-!
# `prop:no-Markov` with the two point masses derived

`NoMarkov.no_universal_kernel_or_pushforward` takes the two values `T μ₁ = δ_{q₁}` and
`T μ₂ = δ_{q₂}` as hypotheses.  Those bundle two things: the identification of `𝒯_k` as the
limit of the empirical zero measure of `P_{n,k}`, which this paper quotes from
`thm:moment-Toeplitz`, and the *value* of that limit, which is the balanced collapse
`eq:balanced-collapse` and is proved -- in `TerminalAnchor`, at every `n` and every odd rank,
with no hypothesis on the initial value.

This module unbundles them.  `no_markov_of_collapsed_roots` asks only that `T` send each
witness to the empirical measure of a root family, and derives the point mass from the family
sitting at one point; `root_eq_collapsePoint` supplies that from the collapse, so nothing about
the value is assumed anywhere.  What is left in the type is the identification alone, which is
the one thing the paper quotes.

On this stratum the identification at one `n` is all that is used, and it is weaker than the
limit statement: the collapse makes the empirical measures independent of `n`, so
`FunctorLimit.tendsto_transform_terminal_balanced` has the sequence constant and the limit
equal to every term.

Sorry-free.
-/

namespace EdreiRecon

open MeasureTheory ProbabilityTheory

/-! ## The value, from the collapse -/

section Roots

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Every nonzero zero of the terminal staircase minor is the collapse point.**  The
`hinit` of `FunctorLimit.eq_collapsePoint_of_staircaseMinor_eq_zero` is discharged by
`TerminalAnchor.staircaseMinor_terminal_anchor_balanced`, so only the generating-function
identity `eq:fAC` enters. -/
theorem root_eq_collapsePoint {r : ℕ} (hr : Odd r) (hr0 : 0 < r) (α β : Fin r → F)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F)
    (hf : ((denomPoly β : Polynomial F) : PowerSeries F) * (1 - hSeries d)
      = ((numerPoly α : Polynomial F) : PowerSeries F))
    {j : ℕ} (hj : 0 < j) {m : ℕ} (ρ : Fin m → F) (hρ0 : ∀ i, ρ i ≠ 0)
    (hρz : ∀ i, staircaseMinor (ρ i) d r (r + j) = 0) :
    ∀ i, ρ i = collapsePoint α β := fun i =>
  eq_collapsePoint_of_staircaseMinor_eq_zero hr hr0 α β hα hβ d (ρ i) hf
    (staircaseMinor_terminal_anchor_balanced α β (ρ i) d hf) hj (hρ0 i) (hρz i)

end Roots

/-! ## `prop:no-Markov` with the value derived -/

section Assembly

/-- **`prop:no-Markov` from the identification alone.**  `hT₁` and `hT₂` say only that `T` sends
each witness to the empirical measure of its zero family -- the identification
`thm:moment-Toeplitz`, and nothing about what that measure is.  The two point masses come from
the root families sitting at one point each, which is the collapse. -/
theorem no_markov_of_collapsed_roots (Dom : Set (Measure ℝ)) (T : Measure ℝ → Measure ℝ)
    (μ₁ μ₂ : Measure ℝ) (hμ₁ : μ₁ ∈ Dom) (hμ₂ : μ₂ ∈ Dom)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    {ρ₁ : Fin m₁ → ℝ} {ρ₂ : Fin m₂ → ℝ} {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂)
    (hroot₁ : ∀ i, ρ₁ i = c₁) (hroot₂ : ∀ i, ρ₂ i = c₂)
    (hT₁ : T μ₁ = Shields.empirical ρ₁) (hT₂ : T μ₂ = Shields.empirical ρ₂)
    (hov : ¬ μ₁ ⟂ₘ μ₂) :
    (¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ μ ∈ Dom, T μ = μ.bind κ) ∧
      ¬ ∃ φ : ℝ → ℝ, Measurable φ ∧ ∀ μ ∈ Dom, T μ = μ.map φ := by
  refine no_universal_kernel_or_pushforward Dom T μ₁ μ₂ hμ₁ hμ₂ hc ?_ ?_ hov
  · rw [hT₁, show ρ₁ = fun _ => c₁ from funext hroot₁, empirical_const hm₁]
  · rw [hT₂, show ρ₂ = fun _ => c₂ from funext hroot₂, empirical_const hm₂]

/-- **The same with the root families given as zeros of the terminal staircase minors.**  The
two collapse points are `collapsePoint α β` of the two symbols, and the only hypotheses about
`T` are the two identifications. -/
theorem no_markov_of_terminal_zeros (Dom : Set (Measure ℝ)) (T : Measure ℝ → Measure ℝ)
    (μ₁ μ₂ : Measure ℝ) (hμ₁ : μ₁ ∈ Dom) (hμ₂ : μ₂ ∈ Dom) (hov : ¬ μ₁ ⟂ₘ μ₂)
    {r : ℕ} (hr : Odd r) (hr0 : 0 < r)
    (α₁ β₁ α₂ β₂ : Fin r → ℝ) (hα₁ : ∀ i, 0 < α₁ i) (hβ₁ : ∀ i, 0 < β₁ i)
    (hα₂ : ∀ i, 0 < α₂ i) (hβ₂ : ∀ i, 0 < β₂ i) (d₁ d₂ : ℕ → ℝ)
    (hf₁ : ((denomPoly β₁ : Polynomial ℝ) : PowerSeries ℝ) * (1 - hSeries d₁)
      = ((numerPoly α₁ : Polynomial ℝ) : PowerSeries ℝ))
    (hf₂ : ((denomPoly β₂ : Polynomial ℝ) : PowerSeries ℝ) * (1 - hSeries d₂)
      = ((numerPoly α₂ : Polynomial ℝ) : PowerSeries ℝ))
    {j : ℕ} (hj : 0 < j) {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    {ρ₁ : Fin m₁ → ℝ} {ρ₂ : Fin m₂ → ℝ}
    (hρ₁0 : ∀ i, ρ₁ i ≠ 0) (hρ₂0 : ∀ i, ρ₂ i ≠ 0)
    (hρ₁z : ∀ i, staircaseMinor (ρ₁ i) d₁ r (r + j) = 0)
    (hρ₂z : ∀ i, staircaseMinor (ρ₂ i) d₂ r (r + j) = 0)
    (hc : collapsePoint α₁ β₁ ≠ collapsePoint α₂ β₂)
    (hT₁ : T μ₁ = Shields.empirical ρ₁) (hT₂ : T μ₂ = Shields.empirical ρ₂) :
    (¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ μ ∈ Dom, T μ = μ.bind κ) ∧
      ¬ ∃ φ : ℝ → ℝ, Measurable φ ∧ ∀ μ ∈ Dom, T μ = μ.map φ :=
  no_markov_of_collapsed_roots Dom T μ₁ μ₂ hμ₁ hμ₂ hm₁ hm₂ hc
    (root_eq_collapsePoint hr hr0 α₁ β₁ hα₁ hβ₁ d₁ hf₁ hj ρ₁ hρ₁0 hρ₁z)
    (root_eq_collapsePoint hr hr0 α₂ β₂ hα₂ hβ₂ d₂ hf₂ hj ρ₂ hρ₂0 hρ₂z) hT₁ hT₂ hov

end Assembly

end EdreiRecon
