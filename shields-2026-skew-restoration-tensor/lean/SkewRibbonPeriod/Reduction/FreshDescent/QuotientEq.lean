-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/QuotientEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/QuotientEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/QuotientEq.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.FreshDivides
import SkewRibbonPeriod.Faithful.Faithful

/-!
# Equal quotient functions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`): after the same marked factor `κ` is stripped from two
Schur-equal parents, the quotient parents have equal Schur functions.  This is `lem:faithful`
applied through `κ`, with the rotation of the second parent undone by `cellSchur_rotate`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The Schur function of `κ ∘ A` or of its rotated-mark version, up to translation, is that of
`κ ∘ A` or of `κ ∘ A*`. -/
theorem cellSchur_compose_or_rotate {κ : MarkedInner} {A F : Diagram} {t : ℤ × ℤ}
    (hA : IsConnectedSkew A)
    (h : F = translate t (κ.compose A) ∨ F = translate t (κ.rotate.compose A)) :
    ∃ A' : Diagram, IsConnectedSkew A' ∧ cellSchur A' = cellSchur A ∧
      cellSchur F = cellSchur (κ.compose A') := by
  rcases h with rfl | rfl
  · exact ⟨A, hA, rfl, cellSchur_translate _ _⟩
  · refine ⟨SkewGluing.rotate A, isConnectedSkew_rotate hA, cellSchur_rotate A, ?_⟩
    have e := MarkedInner.rotate_compose (D := SkewGluing.rotate A)
      (isConnectedSkew_rotate hA).2.1 κ
    rw [SkewGluing.rotate_rotate] at e
    rw [cellSchur_translate, e, cellSchur_rotate]

/-- **Equal quotient functions.**  If the Schur-equal parents `F`, `H` are `κ ∘ A` and `κ ∘ A'`
(up to translation and rotation) for one legal marked factor `κ`, then `s_A = s_{A'}`. -/
theorem quotient_functions_eq {κ : MarkedInner} (hκ : κ.IsLegal) {A A' F H : Diagram}
    {t t' : ℤ × ℤ} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (hF : F = translate t (κ.compose A) ∨ F = translate t (κ.rotate.compose A))
    (hH : H = translate t' (κ.compose A') ∨ H = translate t' (κ.rotate.compose A'))
    (hs : cellSchur F = cellSchur H) : cellSchur A = cellSchur A' := by
  obtain ⟨B, hB, hBs, hFB⟩ := cellSchur_compose_or_rotate hA hF
  obtain ⟨B', hB', hBs', hHB⟩ := cellSchur_compose_or_rotate hA' hH
  have := faithful hκ hB hB' (by rw [← hFB, ← hHB]; exact hs)
  rw [← hBs, ← hBs']; exact this

end SkewRibbonPeriod
