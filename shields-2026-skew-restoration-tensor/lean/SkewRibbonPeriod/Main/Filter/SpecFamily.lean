-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/SpecFamily.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/SpecFamily.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/SpecFamily.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.WeakSignSpecialization
import SkewRibbonPeriod.Contacts.Leading.Sorted

/-!
# One specialization for a finite family of sorted boards

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`, `thm:end-filter`: "every nonempty summand has a
simultaneous strictly positive specialization").

For finitely many feasible pairs `(R_t, C_t)` of label sets, one ring homomorphism `Λ → ℝ`
(`h_k ↦ negative reals`) gives every sorted board determinant `sdet` the sign `(-1)^{seta}`
(`exists_spec_family`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Contacts MvPolynomial

/-- **One specialization for a finite family of sorted boards.** -/
theorem exists_spec_family {ι : Type*} [Finite ι] (R C : ι → Finset ℤ)
    (hc : ∀ t, (C t).card = (R t).card) (hF : ∀ t, Feas (R t) (C t)) :
    ∃ φ : Lambda →+* ℝ, ∀ t, 0 < (-1 : ℝ) ^ seta (R t) (C t) * sdet (fun x => φ (hh x)) (R t) (C t) := by
  obtain ⟨h, -, hs⟩ := weak_sign_simultaneous (fun t => (R t).card) (fun t => desc (R t) rfl)
    (fun t => desc (C t) (hc t)) (fun t => desc_strictAnti rfl) (fun t => desc_strictAnti (hc t))
    (fun t i => feas_le rfl (hc t) (hF t).2 i)
  refine ⟨(aeval h : Lambda →ₐ[ℚ] ℝ).toRingHom, fun t => ?_⟩
  obtain ⟨-, hpos⟩ := hs t
  have e : aeval h (jtMatrix (desc (R t) rfl) (desc (C t) (hc t))).det =
      sdet (fun x => (aeval h : Lambda →ₐ[ℚ] ℝ).toRingHom (hh x)) (R t) (C t) := by
    rw [sdet_eq _ rfl (hc t), AlgHom.map_det]
    congr 1
  rw [← e, seta_eq rfl (hc t)]
  exact hpos

end SkewRibbonPeriod.Response
