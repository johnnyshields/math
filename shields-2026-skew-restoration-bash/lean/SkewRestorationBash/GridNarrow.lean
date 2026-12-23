/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeContact
import SkewRestorationBash.ProbeTerminalResidual
import SkewRestorationBash.ProbeNoColumn

/-!
# Row probes of a narrow legal mark

Residue-field helpers for the native row probes of a legal marked inner of attachment (a) and width
at most one.  The statement of the grid unknowns on a grid board and a larger probe board is
`Rational.grid_unknowns_general_der₀`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial Finset

namespace Rational

open PeriodicModule

/-- A short native row probe of a legal mark: its Schur function and top variable are the
row-probe data. -/
theorem native_probe_schur_top {ω : MarkedInner} (hω : ω.IsLegal) {m n : ℕ} (hm : 0 < m)
    (P : CornerGluing.Profile n) (hP : ∃ u, P.cells = CornerGluing.translate u (nativeRowProbe ω m)) :
    P.schur = (SkewRibbonPeriod.toCornerMark ω).rowSchur
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩ ∧
      (P.topVar : ℤ) = (m : ℤ) * (SkewRibbonPeriod.toCornerMark ω).period +
        (SkewRibbonPeriod.toCornerMark ω).width := by
  obtain ⟨u, hu⟩ := hP
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hD := hωc.isConnectedSkew_compose_horizontalRow_all (m := m) hm
  have hcomp : (SkewRibbonPeriod.toCornerMark ω).compose (CornerGluing.horizontalRow m) =
      nativeRowProbe ω m := by
    rw [SkewRibbonPeriod.toCornerMark_compose]; rfl
  have hv : (SkewRibbonPeriod.toCornerMark ω).compose (CornerGluing.horizontalRow (⟨m, hm⟩ : ℕ+)) =
      CornerGluing.translate (-u) P.cells := by
    rw [hu, CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero]
    exact hcomp
  have hP : P.schur = (SkewRibbonPeriod.toCornerMark ω).rowSchur hωc ⟨m, hm⟩ :=
    (CornerGluing.cellSchur_eq_profile hD P (-u) hv).symm
  refine ⟨hP, ?_⟩
  have hM := hωc.rowSchur_span ⟨m, hm⟩
  rw [← hP, CornerGluing.Profile.polynomialSpan_schur] at hM
  exact hM

end Rational

end SkewRestorationBash
