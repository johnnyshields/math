-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/FreshDivides.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/FreshDivides.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/FreshDivides.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Statement
import SkewRibbonPeriod.LocalGluing

/-!
# A fresh minimum divides every displayed period

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`), the first step: compare a fresh source-minimal chart with
a displayed nonline chart at the same parent.  A supplied smaller divisor or a proper gcd chart
would improve the score, and coprimality would force a line native.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem period_toNat_pos {χ : Chart} (h : χ.IsProperLegal) : 0 < χ.period.toNat := by
  have : 0 < χ.period := h.2.2.2.period_pos
  omega

/-- **Fresh minimum versus a displayed chart.**  If `ψ` is source-minimal at `F` and `χ` is a proper
legal chart of `F` with a nonline native, then `ψ.period ∣ χ.period`. -/
theorem fresh_period_dvd {F : Diagram} {ψ χ : Chart} (hψ : ψ.IsSourceMinimal F)
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hnl : ¬ IsLine χ.ω.E) :
    ψ.period.toNat ∣ χ.period.toNat := by
  obtain ⟨hψp, hψF, hmin⟩ := hψ
  have hψ0 := period_toNat_pos hψp
  have hχ0 := period_toNat_pos hχ
  have sψ := Chart.IsProperLegal.score_eq hψp hψF
  have sχ := Chart.IsProperLegal.score_eq hχ hF
  have hle : SkewGluing.score (span F) ψ.period.toNat ≤ SkewGluing.score (span F) χ.period.toNat := by
    rw [← sψ, ← sχ]; exact hmin χ hχ hF
  by_contra hnd
  have hlg := local_gluing hψp hχ hψF hF
  by_cases hdiv : χ.period.toNat ∣ ψ.period.toNat
  · -- χ.period < ψ.period divides: strictly smaller score
    have hlt : χ.period.toNat < ψ.period.toNat := by
      refine lt_of_le_of_ne (Nat.le_of_dvd hψ0 hdiv) ?_
      intro h; exact hnd (h ▸ dvd_refl _)
    exact absurd (score_lt_of_dvd hdiv hlt) (not_lt.mpr hle)
  · by_cases hg : 1 < Nat.gcd ψ.period.toNat χ.period.toNat
    · obtain ⟨γ, hγp, hγF, hγper⟩ := hlg.2.2.1 hnd hdiv hg
      have hγ := hmin γ hγp hγF
      have sγ := Chart.IsProperLegal.score_eq hγp hγF
      have hγn : γ.period.toNat = Nat.gcd ψ.period.toNat χ.period.toNat := by
        rw [hγper]; simp
      rw [sψ, sγ, hγn] at hγ
      exact absurd (score_gcd_lt_left hψ0 hnd) (not_lt.mpr hγ)
    · have h1 : Nat.gcd ψ.period.toNat χ.period.toNat = 1 := by
        have : 0 < Nat.gcd ψ.period.toNat χ.period.toNat := Nat.gcd_pos_of_pos_left _ hψ0
        omega
      have hcop : Int.gcd ψ.period χ.period = 1 := by
        have p1 : 0 < ψ.period := hψp.2.2.2.period_pos
        have p2 : 0 < χ.period := hχ.2.2.2.period_pos
        have e1 : ψ.period.natAbs = ψ.period.toNat := by
          have := Int.natAbs_of_nonneg p1.le
          have h2 := Int.toNat_of_nonneg p1.le
          exact_mod_cast this.trans h2.symm
        have e2 : χ.period.natAbs = χ.period.toNat := by
          have := Int.natAbs_of_nonneg p2.le
          have h2 := Int.toNat_of_nonneg p2.le
          exact_mod_cast this.trans h2.symm
        unfold Int.gcd; rw [e1, e2]; exact h1
      obtain ⟨-, -, hl⟩ := hlg.2.2.2 hcop
      exact hnl (by rcases hl with ⟨-, h⟩ | ⟨-, h⟩ <;> [exact Or.inl h; exact Or.inr h])

end SkewRibbonPeriod
