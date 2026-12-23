/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateCyclic.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateDict

/-!
# `LemPrivatePeriod` from a criterion over the cyclic strip matrices

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period` consumed in the proof of
`prop:domino-minimum`, stated directly over the cyclic matrix `M = cycProj S.L jtSeries S.û` of a
strip (no one-sided projection, no prefix, no dictionary).

`CyclicCriterion Tmpl M` is exactly what is consumed, for a predicate `Tmpl` on divisors of `p`
("there is a template at `d`", for the cyclic data of the strip):

* (3) ⇒ (2) and the tail: `Tmpl d` gives period `d` of every signed level on the rows off the
  `d`-grid (`OffGridPeriodic N d M` for every `N`);
* (1) ⇒ (3) with the least clause: a joint period `D` of the levels `v ≤ D - 2` off the `g`-grid
  (`2 ≤ g ∣ D ∣ p`) gives `d` with `g ∣ d ∣ D`, `Tmpl d`, and `d ≤ c` for every joint period `c`
  (multiple of `g`) at that depth.

* `privCrit_of_cyclicCriterion`: `PrivCrit N p M`.
* `lemPrivatePeriod_of_cyclic`: `LemPrivatePeriod` from `CyclicCriterion` for the four strips of every
  `SubgroupContext` (the right gauge is `privCrit_gauge`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

/-- **The consumer interface**: the two statements about a cyclic matrix `M` that `LemPrivatePeriod`
consumes, for a template predicate `Tmpl`. -/
def CyclicCriterion (p : ℕ) (Tmpl : ℕ → Prop) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  (∀ d : ℕ, d ∣ p → Tmpl d → ∀ N : ℤ, OffGridPeriodic N d M) ∧
  ∀ g D : ℕ, 2 ≤ g → g ∣ D → D ∣ p → PrivJoint g D M ((D : ℤ) - 2) →
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ Tmpl d ∧
      ∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c M ((D : ℤ) - 2) → d ≤ c

theorem privCrit_of_cyclicCriterion {Tmpl : ℕ → Prop} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (h : CyclicCriterion p Tmpl M) (N : ℤ) : PrivCrit N p M := by
  intro g D hg hgD hDp hJ
  obtain ⟨d, hgd, hdD, hT, hmin⟩ := h.2 g D hg hgD hDp hJ
  exact ⟨d, hgd, hdD, h.1 d (dvd_trans hdD hDp) hT N, hmin⟩

/-- **`LemPrivatePeriod` from the cyclic criterion** for the four strips of every `SubgroupContext`. -/
theorem lemPrivatePeriod_of_cyclic
    (h : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
        ∀ S ∈ [S₁, S₂, S₃, S₄], ∃ Tmpl : ℕ → Prop,
          CyclicCriterion p Tmpl (cycProj S.L jtSeries S.û)) : LemPrivatePeriod :=
  lemPrivatePeriod_of_ungauged fun p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS => by
    obtain ⟨Tmpl, hT⟩ := h p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS
    exact privCrit_of_cyclicCriterion hT _

end SkewRestorationClock.Domino
