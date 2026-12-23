-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveChain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerCalibration
import SkewRibbonPeriod.Aligned.LiftSection.PositiveTransportPhase
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidualRows
import SkewRibbonPeriod.Aligned.LiftSection.PositiveCalibCofactor
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetProper
import SkewRibbonPeriod.Aligned.LiftSection.PositiveRowsIncrement

/-!
# The calibration chain of the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:phi`).

For a legal nonempty ordinary-(a) mark `η` with phases `(τ, τ)`, the contact residual
(`positive_probe_mulVec_of_mark`) and the expansion at the unsolved row (`det_eq_of_mulVec_single`)
give, for the probe matrix `M_j` of `Row_j ∘_η E` at the section `H†`,
`det M_j = (-1)^{i₀+n} l_τ Y_j det M_j'`, with `M_j'` the minor without the contact row `i₀` and
the last column.  `Φ_η(h_j) = A^{j-1} det M_j` evaluates to `ξ^j Y_j` exactly when
`(-1)^{i₀+n} A^{j-1} l_τ det M_j' = ξ^j` for a constant `ξ ≠ 0` independent of `(Y, S)` and `j`.
`PositiveContactCofactor` is that identity (`scripts/check_positive_chain.py`); everything else
is proved: `positive_calibration_of_mark`, for an arbitrary such `η` and its own inner `η.E`,
and the two instances `positiveCalibrationU_of_cofactor`, `positiveCalibrationT_of_cofactor`.

The proper determinant of `PositiveDetProper` is the minor without the top row, which is the pivot
derivative of `Φ_η(h_j)` and depends on the low labels only; the cofactor here deletes the contact
row `jq + τ` and is the quantity `PositiveContactCofactor` states.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

/-- **The contact cofactor of the row probes at the positive section** (statement;
`eq:phi`, `eq:exact-corner-transport`, `scripts/check_positive_chain.py`).  For a legal nonempty
ordinary-(a) mark with phases `(τ, τ)` there is a nonzero polynomial `D` of the labels such that, at
every `φ₀` with `φ₀(D) ≠ 0` and every native cap `(g, l)` of `η.E` with `l = [H₀ g]_{<q}`, a
nonzero constant `ξ`, independent of `Y`, `S` and `j`, satisfies
`(-1)^{i₀+n} A(H†)^{j-1} l_τ det M_j' = ξ^j`, `M_j'` the matrix of `Row_j ∘_η E` at `H†` without its
contact row `i₀` and last column. -/
def PositiveContactCofactor : Prop :=
  ∀ (η : MarkedInner), η.IsLegalNonempty → η.case = .a → ∀ τ : ℕ, η.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∀ g l : K⟦X⟧, l = sectionLow η.period.toNat (rawSeries φ₀) g →
        PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l →
        ∃ ξ : K, ξ ≠ 0 ∧ ∀ (hq : η.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 →
          constantCoeff S = 1 → ∀ (j : ℕ), 1 ≤ j →
          ∀ i₀ : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1),
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i₀ = j * η.period.toNat + τ →
            (-1 : K) ^ ((i₀ : ℕ) + (cellProfile (η.compose (rowCells 0 (j : ℤ)))).1) *
              (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S)
                (normalizerRow η)) ^ (j - 1) *
              coeff τ l *
              (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
                i₀.succAbove (Fin.last _).succAbove).det = ξ ^ j

/-- **The calibration of the positive section at an arbitrary legal ordinary-(a) mark**, against
the native data of its own inner `η.E`. -/
theorem positive_calibration_of_mark (hC : PositiveContactCofactor) {η : MarkedInner}
    (h : η.IsLegalNonempty) (hca : η.case = .a) {τ : ℕ} (hph : η.IsPhases τ τ) :
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ (g l : K⟦X⟧) (ξ : K), ξ ≠ 0 ∧
        l = sectionLow η.period.toNat (rawSeries φ₀) g ∧
        PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l ∧
        ∀ (hq : η.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 → constantCoeff S = 1 →
          ∀ j : ℕ+, evalSeries (positiveSectionH η.period.toNat hq τ g l Y S)
            (compositionMap η (X j)) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y := by
  have hpos : 0 < η.period := h.1.period_pos
  have hper : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hpos.le
  have hw := h.width_pos
  have hwq := h.width_lt_period
  have hwz : η.widthZ = (η.width : ℤ) := rfl
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hτ0 : 0 < τ := by omega
  have hτq : τ < η.period.toNat := by omega
  obtain ⟨D₀, hD₀, hcont⟩ := positive_contact_nonzero_of_inner (nativeSquare_of_legal h hper) hτ0
    hτq (phase_mem_betaY_inner h hca hph) (phase_not_mem_betaX_inner h hca hph)
    (fun x hx _ _ => hx) (fun y hy _ => hy)
  obtain ⟨D₁, hD₁, hcof⟩ := hC η h hca τ hph
  refine ⟨D₀ * D₁, mul_ne_zero hD₀ hD₁, fun K hK hCz φ₀ hφ => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨g, hg⟩ := hcont K hK hCz φ₀ (left_ne_zero_of_mul hφ)
  obtain ⟨ξ, hξ, hξ'⟩ := hcof K hK hCz φ₀ (right_ne_zero_of_mul hφ) g _ rfl hg
  refine ⟨g, _, ξ, hξ, rfl, hg, ?_⟩
  intro hq Y S hY hS j
  have hj1 : 1 ≤ (j : ℕ) := j.pos
  obtain ⟨i₀, hxi, hlast, hrows⟩ := positive_probe_mulVec_of_mark (g := g)
    (l := sectionLow η.period.toNat (rawSeries φ₀) g) (S := S) h hca hper hph hj1 hg hS Y hq
  have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hj1)
  have hconn := h.1.isConnectedSkew_compose hD
  have hdet := det_eq_of_mulVec_single
    ((jtMatrix (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi
      (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.zeta).map
      (evalSeries (positiveSectionH η.period.toNat hq τ g (sectionLow η.period.toNat
        (rawSeries φ₀) g) Y S)))
    (fun k => coeff ((cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.zeta k).toNat
      (positiveCoframe η.period.toNat hq τ g S)) hlast i₀
    (fun i hi => by rw [hrows i, if_neg hi])
  rw [hrows i₀, if_pos rfl] at hdet
  have hkey := hξ' hq Y S hY hS j hj1 i₀ hxi
  rw [compositionMap_X, modifiedGen, map_mul, map_pow, rowComposite_eq_rowCells,
    cellSchur_of_isConnectedSkew hconn, schur_eq_det_jtMatrix, RingHom.map_det]
  have hmm : ∀ {m : ℕ} (f : Lambda →+* K) (M : Matrix (Fin m) (Fin m) Lambda),
      f.mapMatrix M = M.map f := fun _ _ => rfl
  rw [hmm, hdet, ← hkey]
  ring


/-- **`PositiveCalibrationStatementU`** from the contact cofactor of the row probes, for every
ordinary-(a) coincident mark. -/
theorem positiveCalibrationU_of_cofactor (hC : PositiveContactCofactor) :
    PositiveCalibrationStatementU := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph hphase
  obtain ⟨-, hχ'p, -, -, -, -, -, -, -, -, hu', -, -⟩ := id hyp
  have hηl : χ'.ω.IsLegal := hχ'p.2.2.2
  have hW : χ'.ω.W.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hu'
    unfold MarkedInner.width at this
    rw [hne] at this
    simp [span, contents] at this
    omega
  exact positive_calibration_of_mark hC ⟨hηl, hW⟩ hca hphase

/-- **`PositiveCalibrationStatementT`** from the contact cofactor of the row probes, for every
ordinary-(a) coincident mark. -/
theorem positiveCalibrationT_of_cofactor (hC : PositiveContactCofactor) :
    PositiveCalibrationStatementT := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hνl hνp hνc hνa hνph
  obtain ⟨D, hD, h⟩ := positive_calibration_of_mark hC hνl hνa hνph
  refine ⟨D, hD, fun K hK hCz φ₀ hφ => ?_⟩
  obtain ⟨g, l, ξ, hξ, hl, hn, hcal⟩ := h K hK hCz φ₀ hφ
  have e : χ'.period.toNat = ν.period.toNat := by
    change χ'.ω.period.toNat = _
    rw [hνp]
  rw [e]
  exact ⟨g, l, ξ, hξ, hl, hn, hcal⟩

end SkewRibbonPeriod
