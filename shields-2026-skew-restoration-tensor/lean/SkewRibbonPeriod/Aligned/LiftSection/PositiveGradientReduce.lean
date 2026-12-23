-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientReduce.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientReduce.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientReduce.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveGradientTop

/-!
# The contact cofactor from the upper contact ratio

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:phi`, `eq:gradient-product`).

Write `P_j` for the top pivot derivative of `Φ_η(h_j)`, `M_j` for the evaluated probe matrix at the
positive section `H†`, and `cof_k` for the minor of `M_j` without row `k` and without its last
column.  `PositiveUpperRatio` is the identity
`l_τ (-1)^{i₀} cof_{i₀} P_1² = P_2 cof_0` (`scripts/check_positive_gradient.py`): the contact
minor is the top minor times the upper contact ratio `[z^{u-τ}] g_+`, a low quantity independent of
`Y`, `S`, `j`.  With the top corner of `positiveProperDet` and the constant row increment it gives
`PositiveContactCofactor` (`positiveContactCofactor_of_upperRatio`), with
`ξ = P_2 / P_1 = (-1)^{r_2-r_1} A B C`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

/-- **The upper contact ratio of the row probes at the positive section** (statement;
`eq:gradient-product`, `scripts/check_positive_gradient.py`).  For a legal nonempty ordinary-(a)
mark with phases `(τ, τ)` there is a nonzero `D` such that, at every `φ₀` with `φ₀(D) ≠ 0` and
every native cap `(g, l)` of `η.E` with `l = [H₀ g]_{<q}`, the contact minor `cof_{i₀}` and the top
minor `cof_0` of every probe `Row_j ∘_η E` at `H†` satisfy
`l_τ (-1)^{i₀} cof_{i₀} P_1² = P_2 cof_0`, `P_j` the top pivot derivative of `Φ_η(h_j)` at `φ₀`. -/
def PositiveUpperRatio : Prop :=
  ∀ (η : MarkedInner) (hη : η.IsLegalNonempty), η.case = .a → ∀ τ : ℕ, η.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∀ g l : K⟦X⟧, l = sectionLow η.period.toNat (rawSeries φ₀) g →
        PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l →
        ∀ (hq : η.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 →
          constantCoeff S = 1 → ∀ (j : ℕ), 1 ≤ j →
          ∀ i₀ : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1),
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i₀ = j * η.period.toNat + τ →
            coeff τ l * (((-1 : K) ^ (i₀ : ℕ)) *
              (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
                i₀.succAbove (Fin.last _).succAbove).det) *
              (φ₀ (pderiv (pv (periodPNat η hη.1) η.width 1)
                (compositionMap η (MvPolynomial.X 1)))) ^ 2 =
            φ₀ (pderiv (pv (periodPNat η hη.1) η.width 2)
                (compositionMap η (MvPolynomial.X 2))) *
              (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
                (0 : Fin _).succAbove (Fin.last _).succAbove).det

/-- The top pivot derivative of `Φ_η(h_j)` is nonzero. -/
theorem pderiv_compositionMap_X_ne_zero {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j)) ≠ 0 := by
  obtain ⟨c, d, x, hx, heq, hc0, hcb, hdb⟩ := fresh_pivot_coefficient hη j
  have hxL : x = pv (periodPNat η hη) η.width j := by
    apply PNat.coe_injective
    rw [hx]; simp [pv_coe, periodPNat_coe]
  have hd : d ∈ supported ℚ {k : ℕ+ | k ≠ x} := by
    apply mem_supported.mpr
    intro k hk hkx
    have := mem_supported.mp hdb hk
    simp only [Set.mem_ofPred_eq] at this
    subst hkx
    exact lt_irrefl _ this
  have hpx : η.period.toNat ≤ (x : ℕ) := by
    rw [hx]
    exact le_trans (Nat.le_mul_of_pos_left _ j.pos) (Nat.le_add_right _ _)
  have hcx : c ∈ supported ℚ {k : ℕ+ | k ≠ x} :=
    supported_mono (fun k hk hkx => by
      subst hkx; simp only [Set.mem_ofPred_eq] at hk; omega) hcb
  rw [← hxL, heq, map_add, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hcx),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hd), pderiv_X_self]
  simpa using hc0

theorem rowCount_pos {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    1 ≤ ((rowComposite η j).image Prod.fst).card := by
  obtain ⟨hcon, -⟩ := rowComposite_connected hη j
  exact Finset.card_pos.mpr (hcon.2.1.image _)

/-- **The row ratio of the top derivatives.**  `P_{j+1} P_1 = P_j P_2`. -/
theorem pderiv_top_succ_mul {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    pderiv (pv (periodPNat η hη) η.width (j + 1)) (compositionMap η (MvPolynomial.X (j + 1))) *
        pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1)) =
      pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j)) *
        pderiv (pv (periodPNat η hη) η.width 2) (compositionMap η (MvPolynomial.X 2)) := by
  obtain ⟨h1, -, -⟩ := positiveProperDet η hη (j + 1)
  obtain ⟨h2, -, -⟩ := positiveProperDet η hη j
  obtain ⟨h3, -, -⟩ := positiveProperDet η hη 1
  obtain ⟨h4, -, -⟩ := positiveProperDet η hη 2
  rw [h1, h2, h3, h4]
  have hinc := positiveRowIncrement hη (j := (j : ℕ)) j.pos
  have hinc2 := positiveRowIncrement_eq_second hη (j := (j : ℕ)) j.pos
  have r1 := rowCount_pos hη 1
  have r2 := rowCount_pos hη 2
  have rj := rowCount_pos hη j
  have rj1 := rowCount_pos hη (j + 1)
  simp only [PNat.add_coe, PNat.val_ofNat, PNat.one_coe] at *
  have hs : ((-1 : Lambda) ^ (((rowComposite η ((j : ℕ) + 1)).image Prod.fst).card - 1)) *
      (-1) ^ (((rowComposite η 1).image Prod.fst).card - 1) =
      (-1) ^ (((rowComposite η j).image Prod.fst).card - 1) *
      (-1) ^ (((rowComposite η 2).image Prod.fst).card - 1) := by
    rw [← pow_add, ← pow_add]
    have : (((rowComposite η ((j : ℕ) + 1)).image Prod.fst).card - 1 +
        (((rowComposite η 1).image Prod.fst).card - 1)) =
        (((rowComposite η j).image Prod.fst).card - 1 +
        (((rowComposite η 2).image Prod.fst).card - 1)) := by omega
    rw [this]
  obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  rw [hk] at hs ⊢
  simp only [Nat.add_sub_cancel, pow_one, pow_zero, one_mul, mul_one, Nat.add_one_sub_one]
  linear_combination
    (normalizerRow η ^ (k + 1) * (toCornerMark η).normalTheta (toCornerMark_isLegal hη) ^ 2 *
      (toCornerMark η).normalC (toCornerMark_isLegal hη) ^ (k + 3) *
      (toCornerMark η).normalB (toCornerMark_isLegal hη) ^ (k + 1)) * hs

/-- **Geometric progression of the top derivatives.**  `φ₀(P_j) = φ₀(P_1) ξ^{j-1}` with
`ξ = φ₀(P_2) / φ₀(P_1)`. -/
theorem pderiv_top_geometric {η : MarkedInner} (hη : η.IsLegal) {K : Type} [Field K]
    (φ₀ : Lambda →+* K)
    (h1 : φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1))) ≠ 0)
    (j : ℕ) (hj : 1 ≤ j) :
    φ₀ (pderiv (pv (periodPNat η hη) η.width ⟨j, hj⟩) (compositionMap η (MvPolynomial.X ⟨j, hj⟩))) =
      φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1))) *
        (φ₀ (pderiv (pv (periodPNat η hη) η.width 2) (compositionMap η (MvPolynomial.X 2))) /
          φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1)))) ^
          (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := congrArg φ₀ (pderiv_top_succ_mul hη ⟨n, hn⟩)
    rw [map_mul, map_mul] at this
    have e : (⟨n, hn⟩ + 1 : ℕ+) = ⟨n + 1, by omega⟩ := rfl
    rw [e] at this
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    rw [ih] at this
    refine mul_right_cancel₀ h1 ?_
    rw [this]
    field_simp

/-- **`PositiveContactCofactor` from the upper contact ratio.** -/
theorem positiveContactCofactor_of_upperRatio (hU : PositiveUpperRatio) :
    PositiveContactCofactor := by
  intro η h hca τ hph
  obtain ⟨D, hD, hUD⟩ := hU η h hca τ hph
  have hη := h.1
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hτ0 : τ ≠ 0 := by omega
  have hP1 := pderiv_compositionMap_X_ne_zero hη 1
  have hP2 := pderiv_compositionMap_X_ne_zero hη 2
  refine ⟨D * pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1)) *
    pderiv (pv (periodPNat η hη) η.width 2) (compositionMap η (MvPolynomial.X 2)),
    mul_ne_zero (mul_ne_zero hD hP1) hP2, fun K hK hCz φ₀ hφ g l hl hn => ?_⟩
  rw [map_mul, map_mul] at hφ
  have hp1 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hp2 := right_ne_zero_of_mul hφ
  have hD0 := left_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  refine ⟨_, div_ne_zero hp2 hp1, fun hq Y S hY hS j hj i₀ hxi => ?_⟩
  set Hs := positiveSectionH η.period.toNat hq τ g l Y S with hHs
  have huc := hUD K hK hCz φ₀ hD0 g l hl hn hq Y S hY hS j hj i₀ hxi
  rw [← hHs] at huc
  have htop := evalSeries_pderiv_top (K := K) hη ⟨j, hj⟩ Hs
  obtain ⟨-, -, hval⟩ := positiveProperDet η hη ⟨j, hj⟩
  have hv := hval K hK hCz φ₀ hq τ g l Y S hτ0 hn.g1 hY hS hl
  have hgeo := pderiv_top_geometric hη φ₀ hp1 j hj
  rw [hv, hgeo] at htop
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htop ⊢
  set ξ := φ₀ (pderiv (pv (periodPNat η hη) η.width 2) (compositionMap η (MvPolynomial.X 2))) /
    φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1))) with hξ
  have hp2' : φ₀ (pderiv (pv (periodPNat η hη) η.width 2) (compositionMap η (MvPolynomial.X 2))) =
      ξ * φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1))) := by
    rw [hξ]; field_simp
  rw [hp2'] at huc
  simp only [PNat.mk_coe, Nat.add_sub_cancel] at htop
  have htop' : φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1))) *
      ξ ^ k = (-1 : K) ^ (cellProfile (η.compose (rowCells 0 ((k + 1 : ℕ) : ℤ)))).1 *
        (evalSeries Hs (normalizerRow η)) ^ k *
        (((jtMatrix (cellProfile (η.compose (rowCells 0 ((k + 1 : ℕ) : ℤ)))).2.xi
            (cellProfile (η.compose (rowCells 0 ((k + 1 : ℕ) : ℤ)))).2.zeta).map
          (evalSeries Hs)).submatrix
          (0 : Fin ((cellProfile (η.compose (rowCells 0 ((k + 1 : ℕ) : ℤ)))).1 + 1)).succAbove
          (Fin.last _).succAbove).det := htop
  clear_value ξ
  clear hξ hp2'
  refine mul_right_cancel₀ (pow_ne_zero 2 hp1) ?_
  linear_combination
    ((-1 : K) ^ (cellProfile (η.compose (rowCells 0 ((k + 1 : ℕ) : ℤ)))).1 *
      (evalSeries Hs (normalizerRow η)) ^ k) * huc -
    (ξ * φ₀ (pderiv (pv (periodPNat η hη) η.width 1) (compositionMap η (MvPolynomial.X 1)))) * htop'

/-- **`PositiveCalibrationStatementU`** from the upper contact ratio. -/
theorem positiveCalibrationU_of_upperRatio (hU : PositiveUpperRatio) :
    PositiveCalibrationStatementU :=
  positiveCalibrationU_of_cofactor (positiveContactCofactor_of_upperRatio hU)

/-- **`PositiveCalibrationStatementT`** from the upper contact ratio. -/
theorem positiveCalibrationT_of_upperRatio (hU : PositiveUpperRatio) :
    PositiveCalibrationStatementT :=
  positiveCalibrationT_of_cofactor (positiveContactCofactor_of_upperRatio hU)

end SkewRibbonPeriod
