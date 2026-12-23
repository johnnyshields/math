-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupIdentity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupIdentity.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupIdentity.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.NonlineExit
import SkewGluing.Aligned

/-!
# The regrouped mark of an ordinary chart: the copy identity

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`, `eq:regroup`), the cell identity.

For an ordinary mark `ω` and a connected `V`, `regroupMark ω V` is the mark on `G = V ∘_ω E` with
displacement `L_ω(v_H(V))` (content `B p` for a `B`-cell line `V`), the same attachment case, and
lower copy `G ∩ (G - v)`.  `regroup_compose` is the identity
`ω ∘ ((∅-mark on V) ∘ D₁) = (regroupMark ω V) ∘ D₁` for every connected `D₁`.  Legality of the
regrouped mark is the remaining content of `lem:regroup`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The regrouped mark of an ordinary mark `ω` through the outer `V`. -/
def regroupMark (ω : MarkedInner) (V : Diagram) : MarkedInner where
  E := ω.compose V
  W := (ω.compose V).filter fun x => x + ω.lat (vH V) ∈ ω.compose V
  v := ω.lat (vH V)
  case := ω.case

/-- **`eq:regroup`, ordinary case.**  `ω ∘ (V ∘_∅ D₁) = (regroupMark ω V) ∘ D₁`. -/
theorem regroup_compose {ω : MarkedInner} (hω : ¬ ω.case.IsMixed) {V D₁ : Diagram}
    (hV : V.Nonempty) (hD : D₁.Nonempty) :
    ω.compose ((emptyMarkH V).compose D₁) = (regroupMark ω V).compose D₁ := by
  have hη : ¬ (regroupMark ω V).case.IsMixed := hω
  have hμ : ¬ (emptyMarkH V).case.IsMixed := by simp [emptyMarkH, AttachCase.IsMixed]
  have := compose_reassoc_ordinary (ω := ω) (μ := emptyMarkH V) (η := regroupMark ω V) hω hμ hη
    hV hD (fun d => d) rfl rfl (by
      intro d
      rw [lat_lat]
      have e1 : (emptyMarkH V).ordSign = 1 := by simp [ordSign, emptyMarkH]
      have e2 : (regroupMark ω V).ordSign = ω.ordSign := rfl
      show content d • ω.lat (vH V) + ((regroupMark ω V).ordSign * d.1) • eCell =
        content d • ω.lat (vH V) + (ω.ordSign * ((emptyMarkH V).ordSign * d.1)) • eCell
      rw [e1, e2, one_mul])
  simpa using this.symm

end SkewRibbonPeriod
