-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegalLine
import SkewRibbonPeriod.Reduction.CoprimeExit

/-!
# `lem:regroup`: the period and width of the regrouped mark

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): "legal marked presentation with width `w` and period `Bp`".

Given the legality of `regroupMark ω V` for a line `V` of `B` cells, `regroupInst_of_legal` supplies
the rest of `RegroupInst`: the period is `content (L_ω (v_H V)) = N_V p = B p`, the width follows
from the span law, and the copy identity is `regroup_compose`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem content_lat (ω : MarkedInner) (t : ℤ × ℤ) : content (ω.lat t) = content t * ω.period := by
  unfold lat
  simp only [content_add, content_smul]
  have : content (ω.ordSign * t.1 • eCell) = 0 := by simp [content, eCell]
  unfold MarkedInner.period
  simp [content, eCell]

theorem content_vH {V : Diagram} (hV : IsConnectedSkew V) : content (vH V) = (span V : ℤ) := by
  have hne := hV.2.1
  have hsp := span_eq_of_isConnectedSkew hV
  unfold vH
  rw [content_add, content_sub, content_ne hne, content_sw hne]
  simp [content]
  omega

theorem regroupInst_of_legal {ω : MarkedInner} (hω : ω.IsLegal) (hord : ¬ ω.case.IsMixed)
    {D₁ V : Diagram} (hD₁ : IsConnectedSkew D₁) (hV : IsConnectedSkew V) (hl : IsLine V) {B : ℕ}
    (hVB : V.card = B) (hleg : (regroupMark ω V).IsLegal) : RegroupInst ω D₁ V B := by
  have hspan : span V = B := by rw [← hVB]; exact (card_eq_span_of_line hl).symm
  have hper : (regroupMark ω V).period = (B : ℤ) * ω.period := by
    change content (ω.lat (vH V)) = _
    rw [content_lat, content_vH hV, hspan]
  refine ⟨regroupMark ω V, hleg, rfl, hper, ?_, regroup_compose hord hV.2.1 hD₁.2.1⟩
  have h1 := hleg.1.span_eq
  have h2 := span_compose hV hω
  have hE : (regroupMark ω V).E = ω.compose V := rfl
  rw [hE] at h1
  have hw : ((regroupMark ω V).width : ℤ) = ω.width := by
    rw [hspan] at h2
    linarith
  exact_mod_cast hw

/-- **`lem:regroup`** for a legal ordinary mark with a nonempty copy, a connected outer `D₁` and
a connected row or column `V` of `B ≥ 2` cells. -/
theorem regroupOrd : RegroupOrd := fun _ω _D₁ _V _B hω hW hord hD₁ hV hl hVB hB =>
  regroupInst_of_legal hω hord hD₁ hV hl hVB
    (regroup_isLegal_line hω hW hord hV hl hVB (by omega)).1

end SkewRibbonPeriod
