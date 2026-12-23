import EdreiRecon.LagrangeInversion
import EdreiRecon.LowOrderObstruction
import EdreiRecon.Rectangles

/-!
# The reconstructed coefficients at low order, and the bridge to the moment side

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, Appendix A,
`prop:app-Lagrange-coefficients`: the low-order members of `eq:app-first-coefficients`,

    dhat₀ = dhat₁ = 1,  dhat₂ = m₁,  dhat₃ = (3m₁² - m₂)/2,
    dhat₄ = (8m₁³ - 6m₁m₂ + m₃)/3,

which express the reconstructed coefficients of `eq:dhat-mu` as polynomials in the
Hausdorff moments.

**What is proved here and what is not.**  The Lagrange--Bürmann extraction
`eq:app-dhat` that produces these polynomials is proved in `LagrangeInversion`, and
`dhat2_eq`, `dhat3_eq`, `dhat4_eq` identify the closed forms below with the
coefficients it extracts.  What this module adds is the consequence the paper draws
from them, and it is the reason the module exists: the two members of
`eq:first-Schur-obstruction`, stated on the
moment side in `LowOrderObstruction`, are exactly twice the two rectangle tests
`R₁,₃` and `R₃,₁` of `Rectangles`.  That is the paper's sentence "corresponding,
respectively, to the partitions (3) and (1³)", and it joins the two modules.

A further consequence falls out: Edrei reflection exchanges those two rectangles, so at
this order it acts as the conjugate-partition duality `R_{r,k} ↦ R_{k,r}`.

Sorry-free.
-/

namespace EdreiRecon

variable (m₁ m₂ m₃ : ℚ)

/-- `dhat₂ = m₁`, from `eq:app-first-coefficients`. -/
def dhat2 : ℚ := m₁

/-- `dhat₃ = (3m₁² - m₂)/2`, from `eq:app-first-coefficients`. -/
def dhat3 : ℚ := (3 * m₁ ^ 2 - m₂) / 2

/-- `dhat₄ = (8m₁³ - 6m₁m₂ + m₃)/3`, from `eq:app-first-coefficients`. -/
def dhat4 : ℚ := (8 * m₁ ^ 3 - 6 * m₁ * m₂ + m₃) / 3

/-- `dhat₃` is half the `(3)` member of `eq:first-Schur-obstruction`. -/
theorem dhat3_eq_schur3_half : dhat3 m₁ m₂ = schur3 m₁ m₂ / 2 := by
  simp only [dhat3, schur3]

/-- **The bridge, first half.**  The rectangle `R₁,₃` is half the `(3)` test: the
partition `(3)` is the `1 × 3` rectangle. -/
theorem R_one_three_eq_schur3 :
    R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) 1 3 = schur3 m₁ m₂ / 2 := by
  rw [R_one_three, dhat3_eq_schur3_half]

/-- **The bridge, second half.**  The rectangle `R₃,₁` is half the `(1³)` test: the
partition `(1³)` is the `3 × 1` rectangle. -/
theorem R_three_one_eq_schur111 :
    R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) 3 1 = schur111 m₁ m₂ / 2 := by
  rw [R_three_one]
  simp only [dhat2, dhat3, schur111]
  ring

/-- Consequently the two obstructions of `eq:first-Schur-obstruction` hold exactly when
the two rectangles do. -/
theorem obstruction_iff_rectangles :
    (0 ≤ schur3 m₁ m₂ ∧ 0 ≤ schur111 m₁ m₂) ↔
      (0 ≤ R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) 1 3 ∧
        0 ≤ R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) 3 1) := by
  rw [R_one_three_eq_schur3, R_three_one_eq_schur111]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Edrei reflection carries `R₁,₃` to `R₃,₁`, so at this order it acts on the
rectangles as the conjugate-partition duality `R_{r,k} ↦ R_{k,r}`. -/
theorem reflection_transposes_rectangle :
    R (dhat2 (m1refl m₁)) (dhat3 (m1refl m₁) (m2refl m₁ m₂))
        (dhat4 (m1refl m₁) (m2refl m₁ m₂) m₃) 1 3
      = R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) 3 1 := by
  rw [R_one_three_eq_schur3, R_three_one_eq_schur111, schur3_refl]

section Derivation

open PowerSeries

variable {L η : ℚ⟦X⟧}

/-- `dhat₂` is what the Lagrange--Bürmann extraction of `eq:app-dhat` produces. -/
theorem dhat2_eq (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    coeff 2 (dhatSeries η) = dhat2 (momentOf L 1) := by
  simpa [dhat2] using coeff_two_dhatSeries hL hη0 hη

/-- `dhat₃` is what the Lagrange--Bürmann extraction of `eq:app-dhat` produces. -/
theorem dhat3_eq (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    coeff 3 (dhatSeries η) = dhat3 (momentOf L 1) (momentOf L 2) := by
  have h := coeff_three_dhatSeries hL hη0 hη
  rw [dhat3]
  linear_combination h / 2

/-- `dhat₄` is what the Lagrange--Bürmann extraction of `eq:app-dhat` produces. -/
theorem dhat4_eq (hL : constantCoeff L = 0) (hη0 : constantCoeff η = 0)
    (hη : η.subst (X * expOf L) = X) :
    coeff 4 (dhatSeries η)
      = dhat4 (momentOf L 1) (momentOf L 2) (momentOf L 3) := by
  have h := coeff_four_dhatSeries hL hη0 hη
  rw [dhat4]
  linear_combination h / 3

end Derivation

end EdreiRecon
