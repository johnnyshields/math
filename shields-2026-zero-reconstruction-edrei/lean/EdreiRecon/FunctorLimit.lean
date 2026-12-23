/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Terminal
import EdreiRecon.PotentialTheory

/-!
# `cor:functor-limit` and `thm:exterior-Xi` at the balanced terminal rank

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5 (`cor:functor-limit`,
`eq:Tk-mu`, `thm:exterior-Xi`, `eq:Xi-exterior`) on the one branch of their domain that
needs no convergence theory at all.

`cor:functor-limit` asserts that the weak limit `𝒯_k(μ_f) = lim_n 𝒯_{n,k}(μ_f)` exists on
three pieces of its domain.  Two of them are quoted from elsewhere: the nonrational symbols
at odd surviving rank are `thm:riesz` (`EdreiRecon.PotentialTheory` discharges its inputs)
and the rational symbols at odd `k < R` are `cor:atomic-compactification`
(`EdreiRecon.Terminal` carries the arithmetic of the weights).  The third is the balanced
terminal rank `k = R`, and there the corollary's own proof observes that `eq:balanced-collapse`
makes `𝒯_{n,R}(μ_f)` *independent of `n`*, so no limit theorem is used.  That branch is
proved here.

* `eq_collapsePoint_of_staircaseMinor_eq_zero` is the zero-location step: on a balanced
  terminal stratum with `R` odd and every parameter positive, every zero of the collapsed
  staircase minor at `n > R` other than `p = 0` — and `p = 0` is the factor `p^R` the pencil
  quotient divides out — is `p_*`.  It reads the zeros off `eq:balanced-collapse` rather than
  assuming them.
* `empirical_const` and `tendsto_empirical_const` are the measure step: a root family sitting
  at one point has the point mass for its empirical measure, and a sequence of point masses at
  a fixed point converges to it.  Together with the previous item this is `eq:Tk-mu` at
  `k = R` balanced, and it is `tendsto_transform_terminal_balanced`.

`thm:exterior-Xi` at the same rank is `prop:terminal-Xi`, which
`EdreiRecon.MomentToeplitz.frakX_eq_aR_mul_xiDirac` proves by Vieta;
`xi_exterior_terminal_balanced` restates it in the shape `eq:Xi-exterior` asks for.

Not proved: `eq:Tk-mu` on the nonrational part of the domain, whose input `thm:riesz` this
paper quotes rather than proves, and the unbalanced terminal cases `a > b`, `b > a`, which
are the terminal cases of `cor:atomic-compactification` and rest on the multiplicity closed
forms that paper does not display.  `thm:exterior-Xi` off the terminal stratum needs the
logarithmic potential and is not claimed.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## The zeros of the collapsed minor -/

section ZeroLocation

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **The zero-location half of `eq:balanced-collapse`.**  On a balanced terminal stratum
`a = b = R` with `R` odd and every parameter positive, the only zero of `𝒟_{n,R}` at
`n = R + j`, `j > 0`, away from `p = 0` is the collapse point `p_*`.

`p = 0` is not an exception the statement hides: `𝒟_{n,R}` carries the factor `p^R`, which is
exactly what the pencil quotient `Π^μ_{n,R}` of `eq:Pi-mu` divides out, so the zeros of the
quotient are the zeros counted here.  The hypotheses are those of
`balanced_collapse_staircaseMinor`, with no extra assumption on `d`. -/
theorem eq_collapsePoint_of_staircaseMinor_eq_zero {r : ℕ} (hr : Odd r) (hr0 : 0 < r)
    (α β : Fin r → F) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F) (p : F)
    (hf : (denomPoly β : PowerSeries F) * (1 - hSeries d) = (numerPoly α : PowerSeries F))
    (hinit : staircaseMinor p d r r = terminalResultant α β * p ^ r)
    {j : ℕ} (hj : 0 < j) (hp : p ≠ 0)
    (hzero : staircaseMinor p d r (r + j) = 0) :
    p = collapsePoint α β := by
  have hK : terminalResultant α β ≠ 0 := ne_of_gt (terminalResultant_pos hα hβ)
  have hAB : prodAlpha α + prodBeta β ≠ 0 :=
    ne_of_gt (by linarith [prodAlpha_pos (α := α) hα, prodBeta_pos (β := β) hβ])
  have hcollapse := balanced_collapse_staircaseMinor hr hr0 α β hα hβ d p hf hinit j
  rw [hzero] at hcollapse
  have hprod : terminalResultant α β * (prodAlpha α + prodBeta β) ^ j * p ^ r
      * (p - collapsePoint α β) ^ j = 0 := hcollapse.symm
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hK
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h'') hAB
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h') hp
  · have := pow_eq_zero_iff (n := j) (by omega) |>.mp h
    linarith [sub_eq_zero.mp this]

end ZeroLocation

/-! ## The transform at a collapsed stratum -/

/-- A root family sitting at a single point has the point mass for its empirical measure. -/
theorem empirical_const {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    empirical (fun _ : Fin m => c) = Measure.dirac c := by
  ext s hs
  rw [empirical_apply _ hs, Measure.dirac_apply' _ hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hm) (by simp), one_mul]

/-- **`eq:Tk-mu` at a collapsed stratum.**  If the finite transform is the empirical measure
of a root family that sits at one point `c` for every `n`, then it is the point mass `δ_c` at
every `n` and the weak limit exists and equals `δ_c`.

Nothing is assumed about the rate, the ranks, or the symbol: the sequence does not move, so
the limit is the constant value.  This is the whole of the corollary's balanced terminal
branch once `eq_collapsePoint_of_staircaseMinor_eq_zero` has put every zero at `p_*`. -/
theorem tendsto_empirical_const {m : ℕ → ℕ} (hm : ∀ n, m n ≠ 0) (c : ℝ)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (fun _ : Fin (m n) => c))
    (hμ : (μ : Measure ℝ) = Measure.dirac c) :
    Tendsto μs atTop (𝓝 μ) := by
  have hconst : ∀ n, μs n = μ := fun n =>
    ProbabilityMeasure.toMeasure_injective (by rw [hemp n, empirical_const (hm n) c, hμ])
  have hfun : μs = fun _ => μ := funext hconst
  rw [hfun]
  exact tendsto_const_nhds

/-- **`cor:functor-limit`, the balanced terminal rank `k = R`.**  `𝒯_{n,R}(μ_f) = δ_{p_*}` for
every `n > R`, and `𝒯_R(μ_f) = δ_{p_*}`.

The collapse point is carried as `c` with the hypothesis that every zero of the finite
transform sits there; `eq_collapsePoint_of_staircaseMinor_eq_zero` is what supplies that from
`eq:balanced-collapse`, and it is kept separate so that this statement says only what the
measures do. -/
theorem tendsto_transform_terminal_balanced {m : ℕ → ℕ} (hm : ∀ n, m n ≠ 0)
    {ρ : ∀ n, Fin (m n) → ℝ} {c : ℝ} (hroot : ∀ n j, ρ n j = c)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n)) (hμ : (μ : Measure ℝ) = Measure.dirac c) :
    (∀ n, (μs n : Measure ℝ) = Measure.dirac c) ∧ Tendsto μs atTop (𝓝 μ) := by
  have hconst : ∀ n, (μs n : Measure ℝ) = empirical (fun _ : Fin (m n) => c) := fun n => by
    rw [hemp n]; exact congrArg empirical (funext (hroot n))
  exact ⟨fun n => by rw [hconst n, empirical_const (hm n) c],
    tendsto_empirical_const hm c hconst hμ⟩

/-! ## `thm:exterior-Xi` at the same rank -/

section ExteriorXi

variable {F : Type*} [Field F] {R : ℕ}

/-- **`thm:exterior-Xi`, `eq:Xi-exterior`, at the balanced terminal rank.**  `𝔛_R/a_R` is the
`Ξ`-transform of the point mass at `p_*`, which by `tendsto_transform_terminal_balanced` is
the limiting measure there.  This is `prop:terminal-Xi`, restated in the shape
`eq:Xi-exterior` asks for; the proof is Vieta on the branch equation and is in
`EdreiRecon.MomentToeplitz`. -/
theorem xi_exterior_terminal_balanced (w : F) (al be : Fin R → F)
    (hAB : aProd al + bProd be ≠ 0) :
    xiDirac (pStar al be) w = frakX w al be / aR al be :=
  (frakX_div_aR w al be hAB).symm

end ExteriorXi

end EdreiRecon
