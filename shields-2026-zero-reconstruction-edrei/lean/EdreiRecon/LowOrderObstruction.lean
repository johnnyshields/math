import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The first low-order obstruction and its Edrei duality

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.5 «Low-order obstructions»
(`subsec:scalar-loworder`), display `eq:first-Schur-obstruction`, together with the
part of `prop:app-automatic-block` and `lem:app-Bernoulli` that the low-order region
figure `fig:low-order-region` draws.

The Hausdorff conditions on a probability measure on `[0,1]` bound its first two
moments by

    m₁² ≤ m₂ ≤ m₁,

and `eq:first-Schur-obstruction` adds the dual pair

    3m₁² - m₂ ≥ 0,      2 - 4m₁ + 3m₁² - m₂ ≥ 0,

which are twice the Schur determinants of the partitions `(3)` and `(1³)`.  Everything
here is a polynomial identity or inequality in `m₁` and `m₂`, so it is exact over `ℚ`
and needs none of the measure theory the surrounding results use.

Edrei reflection acts on a measure by `p ↦ 1 - p` (`cor:tau-duality`), hence on the
first two moments by `m₁ ↦ 1 - m₁`, `m₂ ↦ 1 - 2m₁ + m₂`.  The two theorems
`schur3_refl` and `schur111_refl` say that action exchanges the pair, which is why the
paper calls it dual; `variance_refl` and `hausdorff_gap_refl` say the two Hausdorff
gaps are each individually invariant, so the band is preserved.

`hausdorff_not_sufficient` exhibits `(m₁, m₂) = (1/4, 1/4)` — the Bernoulli measure
`(3/4)δ₀ + (1/4)δ₁` of `lem:app-Bernoulli` — inside the Hausdorff band and outside the
first Schur test, so the obstruction is genuinely restrictive rather than implied.

Sorry-free.
-/

namespace EdreiRecon

/-- Edrei reflection on the first moment: `m₁ ↦ 1 - m₁`. -/
def m1refl (m₁ : ℚ) : ℚ := 1 - m₁

/-- Edrei reflection on the second moment: `m₂ ↦ 1 - 2m₁ + m₂`, the second moment of
the pushforward of a measure under `p ↦ 1 - p`. -/
def m2refl (m₁ m₂ : ℚ) : ℚ := 1 - 2 * m₁ + m₂

/-- Twice the Schur determinant of the partition `(3)`; the left member of
`eq:first-Schur-obstruction`. -/
def schur3 (m₁ m₂ : ℚ) : ℚ := 3 * m₁ ^ 2 - m₂

/-- Twice the Schur determinant of the partition `(1³)`; the right member of
`eq:first-Schur-obstruction`. -/
def schur111 (m₁ m₂ : ℚ) : ℚ := 2 - 4 * m₁ + 3 * m₁ ^ 2 - m₂

/-- The moment action of Edrei reflection is an involution. -/
theorem refl_involutive (m₁ m₂ : ℚ) :
    m1refl (m1refl m₁) = m₁ ∧ m2refl (m1refl m₁) (m2refl m₁ m₂) = m₂ := by
  constructor <;> simp only [m1refl, m2refl] <;> ring

/-- Reflection carries the `(3)` test to the `(1³)` test. -/
theorem schur3_refl (m₁ m₂ : ℚ) :
    schur3 (m1refl m₁) (m2refl m₁ m₂) = schur111 m₁ m₂ := by
  simp only [schur3, schur111, m1refl, m2refl]; ring

/-- Reflection carries the `(1³)` test back to the `(3)` test, so the pair of
`eq:first-Schur-obstruction` is exchanged rather than merely permuted up to sign. -/
theorem schur111_refl (m₁ m₂ : ℚ) :
    schur111 (m1refl m₁) (m2refl m₁ m₂) = schur3 m₁ m₂ := by
  simp only [schur3, schur111, m1refl, m2refl]; ring

/-- The variance gap `m₂ - m₁²` is invariant under reflection. -/
theorem variance_refl (m₁ m₂ : ℚ) :
    m2refl m₁ m₂ - (m1refl m₁) ^ 2 = m₂ - m₁ ^ 2 := by
  simp only [m1refl, m2refl]; ring

/-- The other Hausdorff gap `m₁ - m₂` is invariant under reflection. -/
theorem hausdorff_gap_refl (m₁ m₂ : ℚ) :
    m1refl m₁ - m2refl m₁ m₂ = m₁ - m₂ := by
  simp only [m1refl, m2refl]; ring

/-- Hence the Hausdorff band `m₁² ≤ m₂ ≤ m₁` is preserved by reflection. -/
theorem hausdorff_band_refl (m₁ m₂ : ℚ) (h₁ : m₁ ^ 2 ≤ m₂) (h₂ : m₂ ≤ m₁) :
    (m1refl m₁) ^ 2 ≤ m2refl m₁ m₂ ∧ m2refl m₁ m₂ ≤ m1refl m₁ := by
  constructor
  · have := variance_refl m₁ m₂; linarith
  · have := hausdorff_gap_refl m₁ m₂; linarith

/-- On the Bernoulli family `μ_t = (1-t)δ₀ + tδ₁` of `lem:app-Bernoulli` every moment
equals `t`, and the `(3)` test reduces to `t(3t - 1)`.  The paper's `𝒮₍₃₎ = t(3t-1)/2`
is half this, the tests here being twice the Schur determinants. -/
theorem bernoulli_schur3 (t : ℚ) : schur3 t t = t * (3 * t - 1) := by
  simp only [schur3]; ring

/-- The Bernoulli family crosses the obstruction exactly at `t = 1/3`. -/
theorem bernoulli_sign (t : ℚ) (ht : 0 < t) :
    schur3 t t < 0 ↔ t < 1 / 3 := by
  rw [bernoulli_schur3]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The Schur bound is the active upper bound on `m₂` exactly below `m₁ = 1/3`, which
is where `fig:low-order-region` puts the crossing. -/
theorem schur_bound_active (m₁ : ℚ) (h : 0 < m₁) : 3 * m₁ ^ 2 < m₁ ↔ m₁ < 1 / 3 := by
  constructor
  · intro hlt; nlinarith
  · intro hlt; nlinarith

/-- `eq:first-Schur-obstruction` is not implied by the Hausdorff conditions: the
Bernoulli point `(m₁, m₂) = (1/4, 1/4)` lies in the band and fails the `(3)` test. -/
theorem hausdorff_not_sufficient :
    ∃ m₁ m₂ : ℚ, m₁ ^ 2 ≤ m₂ ∧ m₂ ≤ m₁ ∧ 0 ≤ m₁ ∧ m₁ ≤ 1 ∧ schur3 m₁ m₂ < 0 := by
  refine ⟨1 / 4, 1 / 4, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [schur3]

/-- The reflected witness fails the dual test, by `schur3_refl`. -/
theorem hausdorff_not_sufficient_dual :
    ∃ m₁ m₂ : ℚ, m₁ ^ 2 ≤ m₂ ∧ m₂ ≤ m₁ ∧ 0 ≤ m₁ ∧ m₁ ≤ 1 ∧ schur111 m₁ m₂ < 0 := by
  refine ⟨3 / 4, 3 / 4, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [schur111]

end EdreiRecon
