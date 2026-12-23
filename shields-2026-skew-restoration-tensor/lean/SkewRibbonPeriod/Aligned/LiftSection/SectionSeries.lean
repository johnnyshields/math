-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionSeries.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The returned section as power series

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`, `eq:positive-section`).

Over a field `K`, fix the period `q`, a lower coframe `g` and its low image `l`, and series `Y`, `S`
in the variable `z^q`.  The empty section is `G† = g - 1 + S(z^q)`, `H† = (l - 1 + Y(z^q) S(z^q)) / G†`;
the positive section with phase `τ < q` is `G† = g + g_τ z^τ (S(z^q) - 1)`,
`H† = (l + l_τ z^τ (Y(z^q) S(z^q) - 1)) / G†`.  Both are `g` and `l / g` up to a multiple of `z^q`
(the low raw labels are unchanged), and the residual series is `H† G†` exactly.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries

section

variable {K : Type*} [Field K]

/-- The empty section `G† = g - 1 + S(z^q)`. -/
noncomputable def emptySectionG (q : ℕ) (hq : q ≠ 0) (g S : K⟦X⟧) : K⟦X⟧ :=
  g - 1 + expand q hq S

/-- The empty section numerator `l - 1 + Y(z^q) S(z^q)`. -/
noncomputable def emptySectionNum (q : ℕ) (hq : q ≠ 0) (l Y S : K⟦X⟧) : K⟦X⟧ :=
  l - 1 + expand q hq Y * expand q hq S

/-- The empty section `H† = (l - 1 + Y(z^q) S(z^q)) / G†`. -/
noncomputable def emptySectionH (q : ℕ) (hq : q ≠ 0) (g l Y S : K⟦X⟧) : K⟦X⟧ :=
  emptySectionNum q hq l Y S * (emptySectionG q hq g S)⁻¹

/-- The positive section `G† = g + g_τ z^τ (S(z^q) - 1)`. -/
noncomputable def positiveSectionG (q : ℕ) (hq : q ≠ 0) (τ : ℕ) (g S : K⟦X⟧) : K⟦X⟧ :=
  g + C (coeff τ g) * X ^ τ * (expand q hq S - 1)

/-- The positive section numerator `L† = l + l_τ z^τ (Y(z^q) S(z^q) - 1)`. -/
noncomputable def positiveSectionNum (q : ℕ) (hq : q ≠ 0) (τ : ℕ) (l Y S : K⟦X⟧) : K⟦X⟧ :=
  l + C (coeff τ l) * X ^ τ * (expand q hq Y * expand q hq S - 1)

/-- The positive section `H† = L† / G†`. -/
noncomputable def positiveSectionH (q : ℕ) (hq : q ≠ 0) (τ : ℕ) (g l Y S : K⟦X⟧) : K⟦X⟧ :=
  positiveSectionNum q hq τ l Y S * (positiveSectionG q hq τ g S)⁻¹

/-- `X ^ q` divides `expand q a - expand q a` shifted by the constant coefficient:
`expand q S - 1` is divisible by `X ^ q` when `S` has constant coefficient one. -/
theorem X_pow_dvd_expand_sub_one (q : ℕ) (hq : q ≠ 0) {S : K⟦X⟧} (hS : constantCoeff S = 1) :
    X ^ q ∣ expand q hq S - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_expand]
  by_cases h : q ∣ m
  · obtain ⟨c, rfl⟩ := h
    have hc : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · exact h0
      · exfalso
        have : q ≤ q * c := Nat.le_mul_of_pos_right q h0
        omega
    subst hc
    simp [coeff_zero_eq_constantCoeff, hS]
  · rw [if_neg h, coeff_one, if_neg]
    · simp
    · rintro rfl; exact h (dvd_zero _)

variable {q : ℕ} {hq : q ≠ 0} {g l Y S : K⟦X⟧}

/-- Congruence modulo `z^q` is preserved by the quotient of two series with unit denominators. -/
theorem X_pow_dvd_div_sub {A B A' B' : K⟦X⟧} (hB : constantCoeff B ≠ 0)
    (hB' : constantCoeff B' ≠ 0) (hA : X ^ q ∣ A - A') (hBB : X ^ q ∣ B - B') :
    X ^ q ∣ A * B⁻¹ - A' * B'⁻¹ := by
  have e : A * B⁻¹ - A' * B'⁻¹ = B⁻¹ * B'⁻¹ * ((A - A') * B' - A' * (B - B')) := by
    have h1 : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hB
    have h2 : B' * B'⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hB'
    calc A * B⁻¹ - A' * B'⁻¹
        = A * B⁻¹ * (B' * B'⁻¹) - A' * B'⁻¹ * (B * B⁻¹) := by rw [h1, h2]; ring
      _ = _ := by ring
  rw [e]
  refine Dvd.dvd.mul_left ?_ _
  have : (A - A') * B' - A' * (B - B') = (A - A') * B' - A' * (B - B') := rfl
  exact dvd_sub (Dvd.dvd.mul_right hA _) (Dvd.dvd.mul_left hBB _)

/-- The empty section's residual series: `H† G† = l - 1 + Y(z^q) S(z^q)`. -/
theorem emptySectionH_mul_G (hg : constantCoeff g = 1) (hS : constantCoeff S = 1) :
    emptySectionH q hq g l Y S * emptySectionG q hq g S = emptySectionNum q hq l Y S := by
  have hG : constantCoeff (emptySectionG q hq g S) ≠ 0 := by
    simp [emptySectionG, hg, hS]
  unfold emptySectionH
  rw [mul_assoc, mul_comm _ (emptySectionG q hq g S), PowerSeries.mul_inv_cancel _ hG, mul_one]

/-- **The low raw labels are unchanged** by the empty section:
`H† ≡ l / g (mod z^q)`, when `Y` and `S` have constant coefficient one. -/
theorem emptySectionH_congr (hg : constantCoeff g = 1) (hl : constantCoeff l = 1)
    (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1) :
    X ^ q ∣ emptySectionH q hq g l Y S - l * g⁻¹ := by
  have hG : constantCoeff (emptySectionG q hq g S) ≠ 0 := by simp [emptySectionG, hg, hS]
  have hg0 : constantCoeff g ≠ 0 := by simp [hg]
  refine X_pow_dvd_div_sub hG hg0 ?_ ?_
  · have h := X_pow_dvd_expand_sub_one q hq (S := Y * S) (by simp [hY, hS])
    have e : emptySectionNum q hq l Y S - l = expand q hq (Y * S) - 1 := by
      simp only [emptySectionNum, map_mul]; ring
    rw [e]; exact h
  · have e : emptySectionG q hq g S - g = expand q hq S - 1 := by
      simp only [emptySectionG]; ring
    rw [e]; exact X_pow_dvd_expand_sub_one q hq hS

/-- `z^τ (S(z^q) - 1)` is a multiple of `z^q` for any `τ`. -/
theorem X_pow_dvd_shift (hS : constantCoeff S = 1) (τ : ℕ) (c : K) :
    X ^ q ∣ C c * X ^ τ * (expand q hq S - 1) :=
  Dvd.dvd.mul_left (X_pow_dvd_expand_sub_one q hq hS) _

/-- The positive section's residual series: `H† G† = L†`. -/
theorem positiveSectionH_mul_G (hg : constantCoeff g = 1) (τ : ℕ) (hτ : τ = 0 → False) :
    positiveSectionH q hq τ g l Y S * positiveSectionG q hq τ g S =
      positiveSectionNum q hq τ l Y S := by
  have hG : constantCoeff (positiveSectionG q hq τ g S) ≠ 0 := by
    have : τ ≠ 0 := fun h => hτ h
    simp [positiveSectionG, hg, this]
  unfold positiveSectionH
  rw [mul_assoc, mul_comm _ (positiveSectionG q hq τ g S), PowerSeries.mul_inv_cancel _ hG,
    mul_one]

/-- **The low raw labels are unchanged** by the positive section with phase `0 < τ`. -/
theorem positiveSectionH_congr (hg : constantCoeff g = 1) {τ : ℕ} (hτ : τ ≠ 0)
    (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1) :
    X ^ q ∣ positiveSectionH q hq τ g l Y S - l * g⁻¹ := by
  have hG : constantCoeff (positiveSectionG q hq τ g S) ≠ 0 := by
    simp [positiveSectionG, hg, hτ]
  have hg0 : constantCoeff g ≠ 0 := by simp [hg]
  refine X_pow_dvd_div_sub hG hg0 ?_ ?_
  · have e : positiveSectionNum q hq τ l Y S - l =
        C (coeff τ l) * X ^ τ * (expand q hq (Y * S) - 1) := by
      simp [positiveSectionNum, map_mul]
    rw [e]; exact X_pow_dvd_shift (by simp [hY, hS]) τ _
  · have e : positiveSectionG q hq τ g S - g = C (coeff τ g) * X ^ τ * (expand q hq S - 1) := by
      simp [positiveSectionG]
    rw [e]; exact X_pow_dvd_shift hS τ _

end

end SkewRibbonPeriod
