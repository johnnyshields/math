/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/Gridded.lean (incident-end signal or its nonvanishing support)
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Series gridded through a degree

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`sec:grid`): "Call a series gridded through a degree if only powers divisible by `p` occur up to
that degree."

`GriddedBelow p n f` says that the coefficients of `f` at the degrees `k < n` not divisible by `p`
vanish; `GriddedThrough p d` is `GriddedBelow p (d + 1)`.  `AgreeBelow n f g` says that `f` and `g`
have the same coefficients below `n`, equivalently `X ^ n ∣ f - g`.

Results: a series is gridded below `n` exactly when it agrees below `n` with the expansion
`ρ(z^p)` of a series `ρ` in the coarse variable (`griddedBelow_iff`); gridded series are closed
under products, quotients (by a unit) and the ratio of two series with equal constant term is
gridded below `n` when both are (`GriddedBelow.mul`, `GriddedBelow.inv`, `GriddedBelow.div`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open PowerSeries

variable {K : Type*} [Field K]

/-- `f` is gridded below `n`: the coefficients at degrees `k < n` with `p ∤ k` vanish. -/
def GriddedBelow (p n : ℕ) (f : K⟦X⟧) : Prop :=
  ∀ k < n, ¬ p ∣ k → coeff k f = 0

/-- `f` is gridded through degree `d` (`sec:grid`: only powers divisible by `p` occur up to
degree `d`). -/
abbrev GriddedThrough (p d : ℕ) (f : K⟦X⟧) : Prop := GriddedBelow p (d + 1) f

/-- `f` and `g` have the same coefficients below `n`. -/
def AgreeBelow (n : ℕ) (f g : K⟦X⟧) : Prop :=
  ∀ k < n, coeff k f = coeff k g

namespace AgreeBelow

theorem refl (n : ℕ) (f : K⟦X⟧) : AgreeBelow n f f := fun _ _ => rfl

theorem symm {n : ℕ} {f g : K⟦X⟧} (h : AgreeBelow n f g) : AgreeBelow n g f :=
  fun k hk => (h k hk).symm

theorem trans {n : ℕ} {f g h : K⟦X⟧} (h₁ : AgreeBelow n f g) (h₂ : AgreeBelow n g h) :
    AgreeBelow n f h := fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem mono {n n' : ℕ} {f g : K⟦X⟧} (h : AgreeBelow n f g) (hn : n' ≤ n) : AgreeBelow n' f g :=
  fun k hk => h k (lt_of_lt_of_le hk hn)

theorem iff_dvd {n : ℕ} {f g : K⟦X⟧} : AgreeBelow n f g ↔ (X : K⟦X⟧) ^ n ∣ f - g := by
  rw [PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [map_sub, sub_eq_zero]

theorem add {n : ℕ} {f g f' g' : K⟦X⟧} (h : AgreeBelow n f f') (h' : AgreeBelow n g g') :
    AgreeBelow n (f + g) (f' + g') := fun k hk => by
  rw [map_add, map_add, h k hk, h' k hk]

theorem mul {n : ℕ} {f g f' g' : K⟦X⟧} (h : AgreeBelow n f f') (h' : AgreeBelow n g g') :
    AgreeBelow n (f * g) (f' * g') := by
  rw [iff_dvd] at h h' ⊢
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a * g + f' * b, ?_⟩
  calc f * g - f' * g' = (f - f') * g + f' * (g - g') := by ring
    _ = X ^ n * (a * g + f' * b) := by rw [ha, hb]; ring

/-- A unit and its replacement have agreeing inverses. -/
theorem inv {n : ℕ} {f g : K⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (h : AgreeBelow n f g) : AgreeBelow n f⁻¹ g⁻¹ := by
  rw [iff_dvd] at h ⊢
  obtain ⟨a, ha⟩ := h
  refine ⟨f⁻¹ * g⁻¹ * (-a), ?_⟩
  have e1 : f⁻¹ - g⁻¹ = f⁻¹ * g⁻¹ * (g - f) := by
    have h1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
    have h2 : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg
    calc f⁻¹ - g⁻¹ = f⁻¹ * (g * g⁻¹) - (f * f⁻¹) * g⁻¹ := by rw [h1, h2]; ring
      _ = f⁻¹ * g⁻¹ * (g - f) := by ring
  rw [e1]
  have : g - f = -(f - g) := by ring
  rw [this, ha]; ring

end AgreeBelow

section Expand

variable {p : ℕ}

/-- **A series is gridded below `n` exactly when it agrees below `n` with an expansion
`ρ(z^p)`.** -/
theorem griddedBelow_iff (hp : p ≠ 0) {n : ℕ} {f : K⟦X⟧} :
    GriddedBelow p n f ↔ ∃ ρ : K⟦X⟧, AgreeBelow n f (expand p hp ρ) := by
  constructor
  · intro h
    refine ⟨PowerSeries.mk fun j => coeff (j * p) f, fun k hk => ?_⟩
    rw [coeff_expand]
    split_ifs with hd
    · rw [coeff_mk, Nat.div_mul_cancel hd]
    · exact h k hk hd
  · rintro ⟨ρ, hρ⟩ k hk hd
    rw [hρ k hk, coeff_expand_of_not_dvd p hp _ hd]

theorem griddedBelow_expand (hp : p ≠ 0) (n : ℕ) (ρ : K⟦X⟧) :
    GriddedBelow p n (expand p hp ρ) :=
  (griddedBelow_iff hp).2 ⟨ρ, AgreeBelow.refl _ _⟩

/-- Expansion preserves agreement: coarse agreement below `n` gives fine agreement below `n p`. -/
theorem AgreeBelow.expand (hp : p ≠ 0) {n : ℕ} {ρ σ : K⟦X⟧} (h : AgreeBelow n ρ σ) :
    AgreeBelow (n * p) (expand p hp ρ) (expand p hp σ) := by
  intro k hk
  rw [coeff_expand, coeff_expand]
  split_ifs with hd
  · exact h _ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp)).2 hk)
  · rfl

theorem GriddedBelow.mono {n n' : ℕ} {f : K⟦X⟧} (h : GriddedBelow p n f) (hn : n' ≤ n) :
    GriddedBelow p n' f := fun k hk => h k (lt_of_lt_of_le hk hn)

theorem GriddedBelow.of_agree {n : ℕ} {f g : K⟦X⟧} (h : GriddedBelow p n g)
    (hfg : AgreeBelow n f g) : GriddedBelow p n f := fun k hk hd => by
  rw [hfg k hk]; exact h k hk hd

theorem GriddedBelow.mul (hp : p ≠ 0) {n : ℕ} {f g : K⟦X⟧} (hf : GriddedBelow p n f)
    (hg : GriddedBelow p n g) : GriddedBelow p n (f * g) := by
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp).1 hf
  obtain ⟨σ, hσ⟩ := (griddedBelow_iff hp).1 hg
  exact (griddedBelow_iff hp).2 ⟨ρ * σ, by rw [map_mul]; exact hρ.mul hσ⟩

/-- The expansion of the inverse is the inverse of the expansion. -/
theorem expand_inv (hp : p ≠ 0) (ρ : K⟦X⟧) (hρ : constantCoeff ρ ≠ 0) :
    expand p hp ρ⁻¹ = (expand p hp ρ)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [constantCoeff_expand]), ← map_mul,
    PowerSeries.inv_mul_cancel ρ hρ, map_one]

theorem GriddedBelow.inv (hp : p ≠ 0) {n : ℕ} {f : K⟦X⟧} (hf : GriddedBelow p n f)
    (h0 : constantCoeff f ≠ 0) : GriddedBelow p n f⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun k hk => absurd hk (Nat.not_lt_zero _)
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp).1 hf
  have h0' : constantCoeff (expand p hp ρ) ≠ 0 := by
    have := hρ 0 hn
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rwa [← this]
  have hρ0 : constantCoeff ρ ≠ 0 := by rwa [constantCoeff_expand] at h0'
  rw [griddedBelow_iff hp]
  exact ⟨ρ⁻¹, by rw [expand_inv hp ρ hρ0]; exact hρ.inv h0 h0'⟩

/-- The ratio of two gridded series, the denominator with nonzero constant term, is gridded. -/
theorem GriddedBelow.div (hp : p ≠ 0) {n : ℕ} {f g : K⟦X⟧} (hf : GriddedBelow p n f)
    (hg : GriddedBelow p n g) (h0 : constantCoeff g ≠ 0) : GriddedBelow p n (f * g⁻¹) :=
  hf.mul hp (hg.inv hp h0)

/-- **Cancellation of a gridded factor.**  If `f * g` and `g` are gridded below `n` and `g` has a
nonzero constant term then `f` is. -/
theorem GriddedBelow.of_mul_left (hp : p ≠ 0) {n : ℕ} {f g : K⟦X⟧}
    (hfg : GriddedBelow p n (f * g)) (hg : GriddedBelow p n g) (h0 : constantCoeff g ≠ 0) :
    GriddedBelow p n f := by
  have := hfg.div hp hg h0
  rwa [mul_assoc, PowerSeries.mul_inv_cancel g h0, mul_one] at this

end Expand

end SkewRestorationClock.Grid
