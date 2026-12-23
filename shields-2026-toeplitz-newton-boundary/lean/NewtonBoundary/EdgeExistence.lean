import NewtonBoundary.RoucheAnalytic
import NewtonBoundary.QuadraticPacket

/-!
# Existence of the band endpoints

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the existence half of
`eq:mobius-edge-expansion` in `lem:mobius-quadratic-packet`.

The paper reaches it through a quantitative implicit function theorem in two variables.  It
does not need one.  The pencil `eq:Hp` is **affine in `p`**, hence affine in the edge parameter
`y`, and so is its `s`-derivative; the second equation of the critical system

    H = 0,      ∂_s H = 0

therefore determines `y` outright wherever the coefficient of `y` in `∂_sH` is nonzero.
Substituting leaves **one** equation in **one** variable, and its solutions are located by the
one-variable Rouché already in this development.

Write `F(s,y) = F₀(s) + y F₁(s)` and `∂_sF(s,y) = D₀(s) + y D₁(s)`.  Eliminating `y` gives the
division-free combination

    𝔊(s) = F₀(s) D₁(s) - D₀(s) F₁(s),

and the critical system is `𝔊(s) = 0` together with `y = -D₀(s)/D₁(s)`.  For the model
`1 - 2ys + s²` this is `𝔊(s) = 2(s² - 1)`, whose zeros are exactly the model's two critical
points `s = ±1` of `model_critical_iff`.

Proved here:

* `criticalPoly` and `critical_iff` — the elimination.  Where `D₁(s) ≠ 0`, the pair `(s, y)`
  solves the critical system exactly when `𝔊(s) = 0` and `y = -D₀(s)/D₁(s)`.
* `criticalPoly_model`, `zeroCount_model_pos`, `zeroCount_model_neg` — the model's `𝔊` is
  `2(s²-1)`, with exactly one zero in each disc of radius below `2` about `±1`.
* `exists_zero_criticalPoly`, `exists_critical_of_zero` — **the existence half.**  A perturbation
  of the model whose `𝔊` stays within `‖2(s²-1)‖` on the circle `‖s ∓ 1‖ = ρ` has exactly one
  zero there, hence exactly one critical point, and its `s` lies within `ρ` of `±1`.
* `exists_critical_pos`, `exists_critical_neg` — the two endpoints, stated separately, with
  the accompanying `y` exhibited.

Combined with `QuadraticPacket.model_critical_localization_pos` and `…_neg`, which give the
rate `‖s ∓ 1‖ ≤ (5/3)η` and `‖y ∓ 1‖ ≤ (13/6)η` for a near-solution, and with
`model_critical_separation`, which excludes solutions away from `±1`, this is
`eq:mobius-edge-expansion`: exactly one critical point near each of `(±1, ±1)` and none
elsewhere.

**Scope.**  The perturbation hypothesis is the `𝔊`-level form of `eq:mobius-raw-normal-form`:
it asks the eliminated equation, not the pencil, to be close to the model's.  Deriving it from
`Symbol.norm_pencilAt_sub_model_le_sqrt` needs the `s`-derivative bound, which is
`SymmetricBounds.norm_deriv_le_of_norm_le_on_closedBall`, and the bound on `D₁` away from
zero; neither is assembled here, so what is proved is the reduction and the Rouché step, not
the numerical verification for a named symbol.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric

/-! ### Eliminating the edge parameter -/

/-- The eliminated equation.  `𝔊 = F₀D₁ - D₀F₁` is the resultant-like combination that
remains when `y` is solved out of `∂_sF = 0` and substituted into `F = 0`; it is division-free,
so it is defined whether or not `D₁` vanishes. -/
noncomputable def criticalPoly (F₀ F₁ D₀ D₁ : ℂ → ℂ) (s : ℂ) : ℂ :=
  F₀ s * D₁ s - D₀ s * F₁ s

/-- **The elimination.**  Where the coefficient of `y` in `∂_sF` is nonzero, the critical system
`F = ∂_sF = 0` holds exactly when the eliminated equation does and `y` is the value the second
equation forces.  Nothing is assumed of `F₀`, `F₁`, `D₀`, `D₁` beyond the affine shape: the
step is algebra, and it is what replaces the implicit function theorem. -/
theorem critical_iff {F₀ F₁ D₀ D₁ : ℂ → ℂ} {s y : ℂ} (hD : D₁ s ≠ 0) :
    (F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0)
      ↔ (criticalPoly F₀ F₁ D₀ D₁ s = 0 ∧ y = -D₀ s / D₁ s) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [criticalPoly]
      linear_combination D₁ s * h1 - F₁ s * h2
    · rw [eq_div_iff hD]
      linear_combination h2
  · rintro ⟨h1, rfl⟩
    rw [criticalPoly] at h1
    refine ⟨?_, ?_⟩
    · have hkey : F₀ s + (-D₀ s / D₁ s) * F₁ s = (F₀ s * D₁ s - D₀ s * F₁ s) / D₁ s := by
        field_simp
        ring
      rw [hkey, h1, zero_div]
    · field_simp
      ring

/-! ### The model -/

/-- The model's eliminated equation.  With `F(s,y) = 1 - 2ys + s²` one has `F₀ = 1 + s²`,
`F₁ = -2s`, `D₀ = 2s`, `D₁ = -2`, so `𝔊(s) = 2(s² - 1)`: its zeros are the model's two
critical points `±1`, which is `model_critical_iff` read through the elimination. -/
theorem criticalPoly_model (s : ℂ) :
    criticalPoly (fun σ => 1 + σ ^ 2) (fun σ => -2 * σ) (fun σ => 2 * σ) (fun _ => -2) s
      = 2 * (s ^ 2 - 1) := by
  rw [criticalPoly]
  ring

/-- `2(s² - 1) = 2(s-1)(s+1)`, the factorization the zero count runs on. -/
theorem model_factor (s : ℂ) : 2 * (s ^ 2 - 1) = 2 * ((s - 1) * (s + 1)) := by ring

/-- The model's eliminated equation has exactly one zero in every disc of radius below `2`
about `1`: the factor `s - 1` vanishes there and `s + 1` does not, `‖s + 1‖ ≥ 2 - ρ > 0`. -/
theorem zeroCount_model_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2) :
    zeroCount (fun s : ℂ => 2 * (s ^ 2 - 1)) 1 ρ = 1 := by
  have hcof : ∀ s : ℂ, ‖s - 1‖ ≤ ρ → 2 * (s + 1) ≠ 0 := by
    intro s hs h0
    have h1 : s = -1 := by
      have : s + 1 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h two_ne_zero
        · exact h
      linear_combination this
    rw [h1] at hs
    have : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg]
      simp
    rw [this] at hs
    linarith
  have hfac : ∀ s : ℂ, 2 * (s ^ 2 - 1) = (s - 1) * (2 * (s + 1)) := by
    intro s; ring
  have hpacket : zeroCount (fun s : ℂ => 2 * (s ^ 2 - 1)) 1 ρ
      = zeroCount (fun s : ℂ => (s - 1) * (2 * (s + 1))) 1 ρ := by
    congr 1
    funext s
    exact hfac s
  rw [hpacket]
  refine zeroCount_eq_card (s := {(1 : ℂ)}) (g := fun s => 2 * (s + 1)) ?_ ?_ ?_ ?_ |>.trans ?_
  · intro u hu
    rw [Multiset.mem_singleton] at hu
    subst hu
    exact mem_ball_self hρ
  · exact fun z _ => (analyticAt_const.mul (analyticAt_id.add analyticAt_const))
  · intro z hz
    exact hcof z (by simpa [dist_eq_norm] using hz)
  · intro z
    rw [zeroFactor, Multiset.map_singleton, Multiset.prod_singleton]
  · simp

/-- The same about `-1`. -/
theorem zeroCount_model_neg {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2) :
    zeroCount (fun s : ℂ => 2 * (s ^ 2 - 1)) (-1) ρ = 1 := by
  have hcof : ∀ s : ℂ, ‖s - -1‖ ≤ ρ → 2 * (s - 1) ≠ 0 := by
    intro s hs h0
    have h1 : s = 1 := by
      have : s - 1 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h two_ne_zero
        · exact h
      linear_combination this
    rw [h1] at hs
    have : ‖(1 : ℂ) - -1‖ = 2 := by
      rw [show (1 : ℂ) - -1 = 2 by ring]
      simp
    rw [this] at hs
    linarith
  have hpacket : zeroCount (fun s : ℂ => 2 * (s ^ 2 - 1)) (-1) ρ
      = zeroCount (fun s : ℂ => (s - -1) * (2 * (s - 1))) (-1) ρ := by
    congr 1
    funext s
    ring
  rw [hpacket]
  refine zeroCount_eq_card (s := {(-1 : ℂ)}) (g := fun s => 2 * (s - 1)) ?_ ?_ ?_ ?_ |>.trans ?_
  · intro u hu
    rw [Multiset.mem_singleton] at hu
    subst hu
    exact mem_ball_self hρ
  · exact fun z _ => (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  · intro z hz
    exact hcof z (by simpa [dist_eq_norm] using hz)
  · intro z
    rw [zeroFactor, Multiset.map_singleton, Multiset.prod_singleton]
  · simp

/-! ### Existence -/

/-- **The existence half of `eq:mobius-edge-expansion`.**  If the eliminated equation of the
perturbed family stays strictly inside the model's on the circle `‖s - c‖ = ρ`, Rouché gives it
exactly as many zeros in the disc as the model has — one, by `zeroCount_model_pos` /
`zeroCount_model_neg` — so a critical point exists there, with its `y` determined.

No implicit function theorem is invoked: the two-variable system was reduced to one variable by
the affine dependence on `y`, and one-variable Rouché is `RoucheAnalytic`. -/
theorem exists_zero_criticalPoly {G : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (closedBall c ρ))
    (hcount : zeroCount (fun s : ℂ => 2 * (s ^ 2 - 1)) c ρ = 1)
    (hlt : ∀ s ∈ sphere c ρ, ‖G s - 2 * (s ^ 2 - 1)‖ < ‖2 * (s ^ 2 - 1)‖) :
    ∃ s ∈ ball c ρ, G s = 0 := by
  have hmodel : AnalyticOnNhd ℂ (fun s : ℂ => 2 * (s ^ 2 - 1)) (closedBall c ρ) :=
    fun _ _ => analyticAt_const.mul (analyticAt_id.pow 2 |>.sub analyticAt_const)
  have hdiff : AnalyticOnNhd ℂ (fun s : ℂ => G s - 2 * (s ^ 2 - 1)) (closedBall c ρ) :=
    fun z hz => (hG z hz).sub (hmodel z hz)
  have hrouche := zeroCount_add_eq hρ hmodel hdiff hlt
  have hsum : (fun s : ℂ => 2 * (s ^ 2 - 1)) + (fun s : ℂ => G s - 2 * (s ^ 2 - 1)) = G := by
    funext z
    simp
  rw [hsum, hcount] at hrouche
  exact exists_zero_of_zeroCount_ne_zero (by rw [hrouche]; exact one_ne_zero)

/-- **The critical point itself.**  A zero of the eliminated equation, together with the value
`y = -D₀/D₁` the second equation forces, is a solution of the critical system. -/
theorem exists_critical_of_zero {F₀ F₁ D₀ D₁ : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hD : ∀ s ∈ ball c ρ, D₁ s ≠ 0)
    (h : ∃ s ∈ ball c ρ, criticalPoly F₀ F₁ D₀ D₁ s = 0) :
    ∃ s ∈ ball c ρ, ∃ y : ℂ, F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0 := by
  obtain ⟨s, hs, hzero⟩ := h
  exact ⟨s, hs, -D₀ s / D₁ s, (critical_iff (hD s hs)).mpr ⟨hzero, rfl⟩⟩

/-- **`eq:mobius-edge-expansion`, existence at the upper endpoint.**  Under the perturbation
hypothesis on the eliminated equation there is a critical point with `‖s - 1‖ < ρ`, for every
`ρ` below `2`; `QuadraticPacket.model_critical_localization_pos` then upgrades the location to
the rate `‖s - 1‖ ≤ (5/3)η`. -/
theorem exists_critical_pos {F₀ F₁ D₀ D₁ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2)
    (hG : AnalyticOnNhd ℂ (criticalPoly F₀ F₁ D₀ D₁) (closedBall 1 ρ))
    (hD : ∀ s ∈ ball (1 : ℂ) ρ, D₁ s ≠ 0)
    (hlt : ∀ s ∈ sphere (1 : ℂ) ρ,
      ‖criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)‖ < ‖2 * (s ^ 2 - 1)‖) :
    ∃ s ∈ ball (1 : ℂ) ρ, ∃ y : ℂ, F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0 :=
  exists_critical_of_zero hD
    (exists_zero_criticalPoly hρ hG (zeroCount_model_pos hρ hρ2) hlt)

/-- **`eq:mobius-edge-expansion`, existence at the lower endpoint.** -/
theorem exists_critical_neg {F₀ F₁ D₀ D₁ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2)
    (hG : AnalyticOnNhd ℂ (criticalPoly F₀ F₁ D₀ D₁) (closedBall (-1) ρ))
    (hD : ∀ s ∈ ball (-1 : ℂ) ρ, D₁ s ≠ 0)
    (hlt : ∀ s ∈ sphere (-1 : ℂ) ρ,
      ‖criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)‖ < ‖2 * (s ^ 2 - 1)‖) :
    ∃ s ∈ ball (-1 : ℂ) ρ, ∃ y : ℂ, F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0 :=
  exists_critical_of_zero hD
    (exists_zero_criticalPoly hρ hG (zeroCount_model_neg hρ hρ2) hlt)

end NewtonBoundary
