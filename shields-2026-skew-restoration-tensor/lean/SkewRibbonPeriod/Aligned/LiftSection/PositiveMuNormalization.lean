-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveMuNormalization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveMuNormalization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveMuNormalization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveGradientReduce

/-!
# The normalization of the positive calibration

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:phi`): the constant `μ` in
`Φ_η(h_j) = μ ξ^j Y_j` is one.

Write `κ` for the common value of the upper contact ratio `l_τ (-1)^{i₀} cof_{i₀} / cof_0` of the
row probes at the positive section.  `PositiveRatioIndep` is its independence of `(Y, S, j)`
(`scripts/check_positive_upper_block.py`), and `PositiveE2Vanishing` is the vanishing of
`Φ_η(e_2) = Φ_η(h_1)² - Φ_η(h_2)` at the section with `Y(z^q) S(z^q) = 1`, `S(z^q) = 1 - a z^q`
(`scripts/check_positive_mu_e2.py`): the vector `G†` is supported on the actual columns of the
two-column composition and solves all its rows.  With the top pivot `P_j = P_1 ξ^{j-1}`, the
independence gives `Φ_η(h_j) = κ P_1 ξ^{j-1} Y_j`, and the vanishing at `a = 1` gives
`κ P_1 = ξ` (`μ = κ P_1 / ξ = 1`).  Consequently `κ P_1² = P_2`, which is `PositiveUpperRatio`
(`positiveUpperRatio_of_ratio_e2`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

/-- **The upper contact ratio is a constant** (statement; `eq:gradient-product`,
`scripts/check_positive_upper_block.py`).  For a legal nonempty ordinary-(a) mark with phases
`(τ, τ)` there is a nonzero `D` such that, at every `φ₀` with `φ₀(D) ≠ 0` and every native cap
`(g, l)` of `η.E` with `l = [H₀ g]_{<q}`, there is a nonzero `κ` with
`l_τ (-1)^{i₀} cof_{i₀} = κ cof_0` for the contact minor `cof_{i₀}` and the top minor `cof_0` of
every probe `Row_j ∘_η E` at every positive section `H†`. -/
def PositiveRatioIndep : Prop :=
  ∀ (η : MarkedInner) (_ : η.IsLegalNonempty), η.case = .a → ∀ τ : ℕ, η.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∀ g l : K⟦X⟧, l = sectionLow η.period.toNat (rawSeries φ₀) g →
        PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l →
        ∃ κ : K, κ ≠ 0 ∧ ∀ (hq : η.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 →
          constantCoeff S = 1 → ∀ (j : ℕ), 1 ≤ j →
          ∀ i₀ : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1),
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i₀ = j * η.period.toNat + τ →
            coeff τ l * (((-1 : K) ^ (i₀ : ℕ)) *
              (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
                i₀.succAbove (Fin.last _).succAbove).det) =
            κ * (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
                (0 : Fin _).succAbove (Fin.last _).succAbove).det

/-- **`Φ_η(e_2)` vanishes at the calibration section** (statement;
`scripts/check_positive_mu_e2.py`).  For a legal nonempty ordinary-(a) mark with phases `(τ, τ)`
there is a nonzero `D` such that, at every `φ₀` with `φ₀(D) ≠ 0` and every native cap `(g, l)`,
the section with `Y_j = a^j` and `S(z^q) = 1 - a z^q` satisfies
`Φ_η(h_1)² = Φ_η(h_2)`: it solves every row of the two-column composition `Col_2 ∘_η E`, whose
Jacobi-Trudi determinant is `Φ_η(e_2)` up to the nonzero normalizer. -/
def PositiveE2Vanishing : Prop :=
  ∀ (η : MarkedInner) (_ : η.IsLegalNonempty), η.case = .a → ∀ τ : ℕ, η.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∀ g l : K⟦X⟧, l = sectionLow η.period.toNat (rawSeries φ₀) g →
        PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l →
        ∀ (hq : η.period.toNat ≠ 0) (a : K),
          evalSeries (positiveSectionH η.period.toNat hq τ g l
            (PowerSeries.mk fun n => a ^ n) (1 - PowerSeries.C a * PowerSeries.X))
            (compositionMap η (MvPolynomial.X 1)) ^ 2 =
          evalSeries (positiveSectionH η.period.toNat hq τ g l
            (PowerSeries.mk fun n => a ^ n) (1 - PowerSeries.C a * PowerSeries.X))
            (compositionMap η (MvPolynomial.X 2))

/-- **The image of `h_j` at the positive section in terms of the contact cofactor.**
`Φ_η(h_j) = (-1)^{i₀ + n} A^{j-1} (l_τ Y_j) cof_{i₀}` for the contact row `i₀` of `Row_j ∘_η E`. -/
theorem positive_phi_cofactor {η : MarkedInner} (h : η.IsLegalNonempty) (hca : η.case = .a)
    {τ : ℕ} (hph : η.IsPhases τ τ) {K : Type} [Field K] [CharZero K] {g l : K⟦X⟧}
    (hn : PositiveNative η.period.toNat τ (betaX η.E) (betaY η.E) g l)
    (hq : η.period.toNat ≠ 0) (Y S : K⟦X⟧) (hS : constantCoeff S = 1) (j : ℕ+) :
    ∀ i₀ : Fin ((cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).1 + 1),
      (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi i₀ = j * η.period.toNat + τ →
      evalSeries (positiveSectionH η.period.toNat hq τ g l Y S) (compositionMap η (X j)) =
        (-1 : K) ^ ((i₀ : ℕ) + (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).1) *
          (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S) (normalizerRow η)) ^
            ((j : ℕ) - 1) * (coeff τ l * coeff (j : ℕ) Y) *
          (((jtMatrix (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi
              (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.zeta).map
            (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
            i₀.succAbove (Fin.last _).succAbove).det := by
  intro i₁ hxi₁
  have hpos : 0 < η.period := h.1.period_pos
  have hper : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hpos.le
  have hj1 : 1 ≤ (j : ℕ) := j.pos
  obtain ⟨i₀, hxi, hlast, hrows⟩ := positive_probe_mulVec_of_mark (g := g) (l := l) (S := S)
    h hca hper hph hj1 hn hS Y hq
  have hii : i₁ = i₀ :=
    (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi_strictAnti.injective
      (hxi₁.trans hxi.symm)
  subst hii
  have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hj1)
  have hconn := h.1.isConnectedSkew_compose hD
  have hdet := det_eq_of_mulVec_single
    ((jtMatrix (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi
      (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.zeta).map
      (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S)))
    (fun k => coeff ((cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.zeta k).toNat
      (positiveCoframe η.period.toNat hq τ g S)) hlast i₁
    (fun i hi => by rw [hrows i, if_neg hi])
  rw [hrows i₁, if_pos rfl] at hdet
  rw [compositionMap_X, modifiedGen, map_mul, map_pow, rowComposite_eq_rowCells,
    cellSchur_of_isConnectedSkew hconn, schur_eq_det_jtMatrix, RingHom.map_det]
  have hmm : ∀ {m : ℕ} (f : Lambda →+* K) (M : Matrix (Fin m) (Fin m) Lambda),
      f.mapMatrix M = M.map f := fun _ _ => rfl
  rw [hmm, hdet]
  ring

/-- **The top pivot at the positive section** as a top minor:
`φ₀(P_j) = (-1)^n A^{j-1} cof_0`. -/
theorem positive_top_cofactor {η : MarkedInner} (hη : η.IsLegal) {K : Type} [Field K] [CharZero K]
    (φ₀ : Lambda →+* K) (hq : η.period.toNat ≠ 0) {τ : ℕ} (hτ : τ ≠ 0) {g l Y S : K⟦X⟧}
    (hg : constantCoeff g = 1) (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1)
    (hl : l = sectionLow η.period.toNat (rawSeries φ₀) g) (j : ℕ+) :
    φ₀ (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j))) =
      (-1 : K) ^ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 *
        (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S) (normalizerRow η)) ^
          ((j : ℕ) - 1) *
        (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
          (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
          (0 : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1)).succAbove
          (Fin.last _).succAbove).det := by
  obtain ⟨-, -, hval⟩ := positiveProperDet η hη j
  rw [← hval K inferInstance inferInstance φ₀ hq τ g l Y S hτ hg hY hS hl]
  exact evalSeries_pderiv_top hη j _

/-- **`μ = 1`.**  The upper contact ratio is constant and `Φ_η(e_2)` vanishes at the calibration
section, so the identity `l_τ (-1)^{i₀} cof_{i₀} P_1² = P_2 cof_0` holds for every probe. -/
theorem positiveUpperRatio_of_ratio_e2 (hR : PositiveRatioIndep) (hV : PositiveE2Vanishing) :
    PositiveUpperRatio := by
  intro η hη hca τ hph
  obtain ⟨D₁, hD₁, hR'⟩ := hR η hη hca τ hph
  obtain ⟨D₂, hD₂, hV'⟩ := hV η hη hca τ hph
  have hηl := hη.1
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hτ0 : τ ≠ 0 := by omega
  have hP1 := pderiv_compositionMap_X_ne_zero hηl 1
  have hP2 := pderiv_compositionMap_X_ne_zero hηl 2
  refine ⟨D₁ * D₂ * pderiv (pv (periodPNat η hηl) η.width 1) (compositionMap η (MvPolynomial.X 1)) *
    pderiv (pv (periodPNat η hηl) η.width 2) (compositionMap η (MvPolynomial.X 2)),
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD₁ hD₂) hP1) hP2, fun K hK hCz φ₀ hφ g l hl hn => ?_⟩
  rw [map_mul, map_mul, map_mul] at hφ
  have hp2 := right_ne_zero_of_mul hφ
  have hp1 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hd2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hφ))
  have hd1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hφ))
  obtain ⟨κ, hκ, hκ'⟩ := hR' K hK hCz φ₀ hd1 g l hl hn
  have hper : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
  -- the calibration section
  have key : ∀ hq : η.period.toNat ≠ 0, κ * φ₀ (pderiv (pv (periodPNat η hηl) η.width 1)
        (compositionMap η (MvPolynomial.X 1))) ^ 2 =
      φ₀ (pderiv (pv (periodPNat η hηl) η.width 2) (compositionMap η (MvPolynomial.X 2))) := by
    intro hq
    set Yc : K⟦X⟧ := PowerSeries.mk fun n => (1 : K) ^ n with hYc
    set Sc : K⟦X⟧ := 1 - PowerSeries.C (1 : K) * PowerSeries.X with hSc
    have hY : constantCoeff Yc = 1 := by simp [hYc]
    have hS : constantCoeff Sc = 1 := by simp [hSc]
    have hV2 := hV' K hK hCz φ₀ hd2 g l hl hn hq 1
    rw [← hYc, ← hSc] at hV2
    have hph1 : ∀ j : ℕ+, ∃ i₀ : Fin ((cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).1 + 1),
        (cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).2.xi i₀ =
          j * η.period.toNat + τ := fun j => by
      obtain ⟨i₀, hxi, -⟩ := positive_probe_mulVec_of_mark (g := g) (l := l) (S := Sc) hη hca hper
        hph j.pos hn hS Yc hq
      exact ⟨i₀, hxi⟩
    have hΦ : ∀ j : ℕ+, evalSeries (positiveSectionH η.period.toNat hq τ g l Yc Sc)
        (compositionMap η (MvPolynomial.X j)) =
        κ * φ₀ (pderiv (pv (periodPNat η hηl) η.width j) (compositionMap η (MvPolynomial.X j))) *
          coeff (j : ℕ) Yc := by
      intro j
      obtain ⟨i₀, hxi⟩ := hph1 j
      rw [positive_phi_cofactor hη hca hph hn hq Yc Sc hS j i₀ hxi,
        positive_top_cofactor hηl φ₀ hq hτ0 hn.g1 hY hS hl j]
      have := hκ' hq Yc Sc hY hS j j.pos i₀ hxi
      linear_combination
        ((-1 : K) ^ ((cellProfile (η.compose (rowCells 0 ((j : ℕ) : ℤ)))).1) *
          (evalSeries (positiveSectionH η.period.toNat hq τ g l Yc Sc) (normalizerRow η)) ^
            ((j : ℕ) - 1) * coeff (j : ℕ) Yc) * this
    have h1 := hΦ 1
    have h2 := hΦ 2
    have hc : ∀ n : ℕ, coeff n Yc = 1 := fun n => by simp [hYc]
    rw [PNat.one_coe, hc] at h1
    rw [PNat.val_ofNat, hc] at h2
    rw [mul_one] at h1 h2
    rw [h1, h2] at hV2
    have hm : κ * φ₀ (pderiv (pv (periodPNat η hηl) η.width 1)
        (compositionMap η (MvPolynomial.X 1))) ≠ 0 := mul_ne_zero hκ hp1
    refine mul_left_cancel₀ hκ ?_
    linear_combination hV2
  intro hq Y S hY hS j hj i₀ hxi
  have hk := key hq
  have h1 := hκ' hq Y S hY hS j hj i₀ hxi
  linear_combination
    (φ₀ (pderiv (pv (periodPNat η hηl) η.width 1) (compositionMap η (MvPolynomial.X 1))) ^ 2) * h1 +
    ((((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
        (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
      (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S))).submatrix
      (0 : Fin _).succAbove (Fin.last _).succAbove).det) * hk

end SkewRibbonPeriod
