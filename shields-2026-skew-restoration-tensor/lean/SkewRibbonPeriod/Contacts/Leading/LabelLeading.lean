-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/LabelLeading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/LabelLeading.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/LabelLeading.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.LabelSystem

/-!
# One statement for both anchor cases of the contact system

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-absent-leading`, `eq:contact-own-leading`).

The anchor order `ε` is `1` when the contact column is itself an anchor row and `0` otherwise, and
the forcing coefficient is `forcingOne` or `forcingZero` accordingly.  `label_leading` states the
leading terms of the nonanchor unknowns (`ν^{ε-1}(-A_z + O(ν⁻¹))`) and of the residual at an absent
label (`ν^{ε}(A_z + O(ν⁻¹))`) once, for both cases.

**Differs from the paper's route.**  The paper treats the two anchor cases in parallel sentences;
here one dependently typed forcing coefficient covers both.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {Rw Cl : Finset ℤ} {ρ τ : ℤ}

/-- The anchor order `ε`: `1` if the contact column is an anchor row, `0` otherwise. -/
noncomputable def labelEps (Rw Cl : Finset ℤ) (ρ τ : ℤ) : ℤ := by
  classical exact if τ ∈ anchorRows Rw Cl ρ τ then 1 else 0

/-- The forcing coefficient `A_z` of the leading term, in either anchor case. -/
noncomputable def labelForcing (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ) (a : ℤ) : ℝ := by
  classical exact if hτI : τ ∈ anchorRows Rw Cl ρ τ then forcingOne g Rw Cl ρ τ Dinv hτI a
    else forcingZero g Rw Cl ρ τ Dinv a

/-- `lem:contact-leading`, both anchor cases: leading terms of the nonanchor unknowns and of the
residual at a label that is not a column. -/
theorem label_leading (g : ℤ → ℤ → ℝ) (hρ : ρ ∈ Rw) (hτ : τ ∈ Cl)
    (x : ℤ → HahnSeries ℤ ℝ) (hxτ : x τ = 1)
    (hx : ∀ a ∈ Rw, a ≠ ρ → ∑ b ∈ Cl, ent g a b * x b = 0)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ)
    (hD : Dinv * anchorBlock g Rw Cl ρ τ = 1) (a0 : ℤ) (ha0 : a0 ∉ Cl) :
    (∀ z ∈ nonanchor Rw Cl ρ τ, labelForcing g Rw Cl ρ τ Dinv z ≠ 0 →
        HasLead (x z) (labelEps Rw Cl ρ τ - 1) (-(labelForcing g Rw Cl ρ τ Dinv z))) ∧
      (labelForcing g Rw Cl ρ τ Dinv a0 ≠ 0 →
        HasLead (∑ b ∈ Cl, ent g a0 b * x b) (labelEps Rw Cl ρ τ)
          (labelForcing g Rw Cl ρ τ Dinv a0)) := by
  classical
  by_cases hτI : τ ∈ anchorRows Rw Cl ρ τ
  · obtain ⟨h1, h2⟩ := label_leading_one g hρ hτ x hxτ hx hτI Dinv hD a0 ha0
    have hε : labelEps Rw Cl ρ τ = 1 := by simp [labelEps, hτI]
    have hF : ∀ a, labelForcing g Rw Cl ρ τ Dinv a = forcingOne g Rw Cl ρ τ Dinv hτI a := by
      intro a; simp [labelForcing, hτI]
    simp only [hε, hF]
    exact ⟨fun z hz hne => by simpa using h1 z hz hne, h2⟩
  · obtain ⟨h1, h2⟩ := label_leading_zero g hρ hτ x hxτ hx hτI Dinv hD a0 ha0
    have hε : labelEps Rw Cl ρ τ = 0 := by simp [labelEps, hτI]
    have hF : ∀ a, labelForcing g Rw Cl ρ τ Dinv a = forcingZero g Rw Cl ρ τ Dinv a := by
      intro a; simp [labelForcing, hτI]
    simp only [hε, hF]
    exact ⟨fun z hz hne => by simpa using h1 z hz hne, h2⟩

end Contacts

end SkewRibbonPeriod
