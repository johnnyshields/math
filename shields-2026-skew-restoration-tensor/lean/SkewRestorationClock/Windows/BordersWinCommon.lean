/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCommon.lean (restored clock version)
import SkewRestorationClock.Windows.BordersWinSchur
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Ribbon.Letters

/-!
# Equal Schur function gives equal intrinsic product

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "This is also the intrinsic product of each matched child by function equality."

`chi_eq_of_occ`: two profiles of the same positive span whose Schur functions are `ε₁ f` and
`ε₂ f`, `ε_i = ±1`, have the same terminal Schur complement (`χ = s / ∂ s`, `chi_value`).
`gOf_profile_eq`: profiles of the same span and the same `χ` have the same `G = U^* U` of their
proper boards through degree `m` (`Ribbon.common_G`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

theorem chi_eq_of_occ {n n' : ℕ} (Qm : Profile n) (Qs : Profile n') {f : Lambda}
    (hm : Prof.span Qm = Prof.span Qs) (hw0 : 0 < Prof.span Qs)
    (h1 : ∃ ε : ℤˣ, Qs.schur = ((ε : ℤ) : Lambda) * f)
    (h2 : ∃ ε : ℤˣ, Qm.schur = ((ε : ℤ) : Lambda) * f) :
    coeff (Prof.span Qs) (valueV (Prof.span Qs) (Prof.properPaddedInverse Qs) jtSeries) =
      coeff (Prof.span Qs) (valueV (Prof.span Qs) (hm ▸ Prof.properPaddedInverse Qm) jtSeries) := by
  rw [chi_value Qs hw0, chi_value_window Qm hm hw0]
  obtain ⟨ε₁, e₁⟩ := h1
  obtain ⟨ε₂, e₂⟩ := h2
  rw [e₁, e₂]
  have key : ∀ (q : ℕ+) (ε : ℤˣ), algebraMap Lambda LambdaField (((ε : ℤ) : Lambda) * f) /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv q (((ε : ℤ) : Lambda) * f)) =
      algebraMap Lambda LambdaField f /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv q f) := by
    intro q ε
    have hneg : MvPolynomial.pderiv q (-f) = -(MvPolynomial.pderiv q f) :=
      (MvPolynomial.pderiv q).map_neg f
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [hneg, map_neg, map_neg, neg_div_neg_eq]
  exact (key _ ε₁).trans (key _ ε₂).symm

set_option maxHeartbeats 1600000 in
theorem gOf_profile_eq {n n' : ℕ} (Qm : Profile n) (Qs : Profile n')
    (hm : Prof.span Qm = Prof.span Qs)
    (hχ : coeff (Prof.span Qs) (valueV (Prof.span Qs) (Prof.properPaddedInverse Qs) jtSeries) =
      coeff (Prof.span Qs) (valueV (Prof.span Qs) (hm ▸ Prof.properPaddedInverse Qm) jtSeries)) :
    ∀ j, j ≤ Prof.span Qs → coeff j (gOf (Prof.span Qm) jtSeries (Prof.properPaddedInverse Qm)) =
      coeff j (gOf (Prof.span Qs) jtSeries (Prof.properPaddedInverse Qs)) := by
  have hcast : ∀ m (hm : Prof.span Qm = m), ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) (hm ▸ Prof.properPaddedInverse Qm) CH IH ∧
        Fin.last m ∉ IH := by
    intro m hm
    subst hm
    exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse Qm, Prof.properPadded_last_notMem Qm⟩
  have key : ∀ m (hm : Prof.span Qm = m),
      gOf m jtSeries (hm ▸ Prof.properPaddedInverse Qm) =
        gOf (Prof.span Qm) jtSeries (Prof.properPaddedInverse Qm) := by
    intro m hm; subst hm; rfl
  obtain ⟨CH, IH, hH, hlastH⟩ := hcast _ hm
  intro j hj
  have := common_G (Prof.isPaddedInverse_properPaddedInverse Qs) hH
    (Prof.properPadded_last_notMem Qs) hlastH
    (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hχ
    (exists_letter_derivation (Prof.span Qs)) j hj
  rw [key _ hm] at this
  exact this.symm

end SkewRestorationClock.Windows
