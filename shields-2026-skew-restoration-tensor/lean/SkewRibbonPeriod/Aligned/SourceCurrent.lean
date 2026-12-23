-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/SourceCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/SourceCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/SourceCurrent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CurrentTools

/-!
# The source currents of a ribbon chart

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior", "Application to the original aligned comparison" (`app:cell-cut`): source covariance and
`eq:source-high-current` give, for a proper legal source `F = D ∘_ω E` with ribbon outer `D` of
`M ≥ 2` cells and period `p`,
`𝓝_ω(D) V_{(M-1)p} s_F = a (ABC)^{M-1} s_E` and `𝓝_ω(D) δ_{(M-1)p} s_F = b (ABC)^{M-1} s_E`
with rational `a ≠ 0` and `b`, where `A, B, C` are the mark, hatted-mark and hatted-middle factors
of `ω`.  In the ordinary case `a = ±(p ± θ ε_D)`, in the mixed case `a = ±(p ± ρ ε_D)` and `b = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- `ι h_1 = h_1`. -/
theorem schurInvolution_X_one : schurInvolution (X 1 : Lambda) = X 1 := by
  rw [schurInvolution_X]; exact elem_one

/-- The read map sends `h_1` to `s_E`. -/
theorem readoutMap_X_one (η : MarkedInner) : readoutMap η (X 1) = cellSchur η.E := by
  have h := compositionMap_h_one η
  rw [hPos_one] at h
  unfold readoutMap
  split_ifs
  · rw [AlgHom.comp_apply, schurInvolution_X_one, h]
  · exact h

/-- The two derivatives of a ribbon in degree `M - 1`. -/
theorem ribbon_pred_derivs {D : Diagram} (hD : Plan.IsRibbon D) (hM : 2 ≤ D.card) :
    ∃ σ τ : ℚ, (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      wDeriv (D.card - 1) (cellSchur D) = C σ * X 1 ∧
      pDeriv (D.card - 1) (cellSchur D) = C τ * X 1 := by
  obtain ⟨ε, hε, hp⟩ := pDeriv_ribbon_pred hD hM
  have hw := weightDer_cellSchur_ribbon (gaugeRibbon_of_plan hD) hM
  rw [← wDeriv_eq_weightDer (by omega)] at hw
  refine ⟨(-1) ^ (numRows D - 1), ε, neg_one_pow_eq_or ℚ _, by
    rcases hε with h | h | h <;> simp [h], ?_, ?_⟩
  · rw [hw]; simp
  · rw [hp]; simp

/-- The two derivatives of the read outer of a ribbon in degree `M - 1`. -/
theorem readout_ribbon_derivs (η : MarkedInner) {D : Diagram} (hD : Plan.IsRibbon D)
    (hM : 2 ≤ D.card) :
    ∃ σ τ : ℚ, (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      wDeriv (D.card - 1) (readoutOuter η D) = C σ * X 1 ∧
      pDeriv (D.card - 1) (readoutOuter η D) = C τ * X 1 := by
  obtain ⟨σ, τ, hσ, hτ, hw, hp⟩ := ribbon_pred_derivs hD hM
  unfold readoutOuter
  split_ifs
  · refine ⟨(-1) ^ (D.card - 1) * σ, (-1) ^ (D.card - 1 - 1) * τ, ?_, ?_, ?_, ?_⟩
    · rcases neg_one_pow_eq_or ℚ (D.card - 1) with h | h <;> rw [h] <;>
        rcases hσ with h' | h' <;> simp [h']
    · rcases neg_one_pow_eq_or ℚ (D.card - 1 - 1) with h | h <;> rw [h] <;>
        rcases hτ with h' | h' | h' <;> simp [h']
    · rw [wDeriv_schurInvolution, hw, map_mul, schurInvolution_X_one]
      have hC : schurInvolution (C σ : Lambda) = C σ := by
        rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _
      rw [hC]; simp; ring
    · rw [pDeriv_schurInvolution (by omega), hp, map_mul, schurInvolution_X_one]
      have hC : schurInvolution (C τ : Lambda) = C τ := by
        rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _
      rw [hC]; simp; ring
  · exact ⟨σ, τ, hσ, hτ, hw, hp⟩

theorem const_ne_zero_of_lt {p θ σ τ : ℚ} (hp : 0 < p) (hθ : -p < θ) (hθ' : θ < p)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 0 ∨ τ = 1 ∨ τ = -1) : p * σ + θ * τ ≠ 0 := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> intro h <;> linarith

/-- **The source currents.** -/
theorem source_currents {χ : Chart} (hχ : χ.IsProperLegal) (hrib : interior χ.D = ∅) :
    ∃ a b : ℚ, a ≠ 0 ∧
      fullNormalizer χ.ω χ.D *
          wDeriv ((χ.D.card - 1) * χ.ω.period.toNat) (cellSchur χ.parent) =
        C a * (normalizerRow χ.ω * normalizerColumn χ.ω * normalizerDiagonal χ.ω) ^
          (χ.D.card - 1) * cellSchur χ.ω.E ∧
      fullNormalizer χ.ω χ.D *
          pDeriv ((χ.D.card - 1) * χ.ω.period.toNat) (cellSchur χ.parent) =
        C b * (normalizerRow χ.ω * normalizerColumn χ.ω * normalizerDiagonal χ.ω) ^
          (χ.D.card - 1) * cellSchur χ.ω.E := by
  obtain ⟨hDc, hD2, -, hωl⟩ := hχ
  set ω := χ.ω with hωdef
  set D := χ.D with hDdef
  set M := D.card with hM
  set ABC := normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω with hABC
  have hDrib : Plan.IsRibbon D := ⟨hDc, (interior_eq_empty_iff_card_eq_span hDc.1).1 hrib⟩
  have hM1 : 0 < M - 1 := by omega
  have hp0 : 0 < ω.period := hωl.period_pos
  have hpn : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hp0.le
  have hNw : wDeriv ((M - 1) * ω.period.toNat) (fullNormalizer ω D) = 0 :=
    vKilled_fullNormalizer hωl D (M - 1) hM1
  have hNp : pDeriv ((M - 1) * ω.period.toNat) (fullNormalizer ω D) = 0 := by
    unfold fullNormalizer
    rw [Derivation.leibniz, normalization_killed hωl.readoutLegal D hM1,
      derivation_eq_zero_pow (by simp) _]
    simp
  have hNs : ∀ (Dv : Derivation ℚ Lambda Lambda), Dv (fullNormalizer ω D) = 0 →
      fullNormalizer ω D * Dv (cellSchur χ.parent) =
        Dv (fullNormalizer ω D * cellSchur χ.parent) := by
    intro Dv h0
    rw [Derivation.leibniz, h0]; simp
  by_cases hm : ω.case.IsMixed
  · -- mixed source: `δ_{(M-1)p}` kills the image, `V_{(M-1)p}` carries `χ = ± ABC`
    obtain ⟨s, t, hph, hlt⟩ := mixed_rho_exists hωl hm
    have hn := dForm_legalNonempty hωl hm
    have hst : s - t < ω.period := by
      have h1 := hn.width_lt_period
      obtain ⟨-, hs2, ht1, -, -, -⟩ := hph
      rw [dForm_period] at h1
      omega
    obtain ⟨hcovp, hcovw, -⟩ := mixed_covariance_full hωl hm hph
    have hΦ : compositionMap ω (cellSchur D) = fullNormalizer ω D * cellSchur χ.parent :=
      compositionMap_cellSchur hωl hDc
    obtain ⟨σ, τ, hσ, hτ, hw, hpd⟩ := ribbon_pred_derivs hDrib hD2
    have hχ : mixedChi ω ^ (M - 1) = C (((-1 : ℚ) ^ (-ω.v.1).toNat) ^ (M - 1)) * ABC ^ (M - 1) := by
      unfold mixedChi; rw [mul_pow, map_pow, map_pow, map_neg, map_one]
    refine ⟨((-1 : ℚ) ^ (-ω.v.1).toNat) ^ (M - 1) * (ω.period * σ + ((s - t : ℤ) : ℚ) * τ), 0,
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
        (const_ne_zero_of_lt (by exact_mod_cast hp0)
          (by have : -ω.period < s - t := by omega
              exact_mod_cast this)
          (by exact_mod_cast hst) hσ hτ), ?_, ?_⟩
    · rw [hNs _ hNw, ← hΦ, hcovw (M - 1) hM1, mixedOp_apply, hw, hpd, hχ]
      have h1 := compositionMap_h_one ω
      rw [hPos_one] at h1
      simp only [map_add, map_mul, compositionMap_C, h1, map_intCast]
      push_cast; ring
    · rw [hNs _ hNp, ← hΦ, hcovp (M - 1) hM1]; simp
  · -- ordinary source, in the read-outer convention
    have ho : ω.IsOrdinary := hm
    obtain ⟨-, hcovw, -, hθ1, hθ2⟩ := ordinary_covariance hωl ho
    have hΦ : readoutMap ω (readoutOuter ω D) = fullNormalizer ω D * cellSchur χ.parent :=
      readoutMap_outer hωl hDc
    obtain ⟨σ, τ, hσ, hτ, hw, hpd⟩ := readout_ribbon_derivs ω hDrib hD2
    have hξ : xi ω ^ (M - 1) = C ((edgeSign ω 1 : ℚ) ^ (M - 1)) * ABC ^ (M - 1) := by
      rw [xi_factor_normalizers hωl.readoutLegal ho, hABC, map_pow, map_intCast]
      ring
    refine ⟨(edgeSign ω 1 : ℚ) ^ (M - 1) * (ω.period * σ + (readoutOffset ω : ℚ) * τ),
      (edgeSign ω 1 : ℚ) ^ (M - 1) * τ, mul_ne_zero ?_
        (const_ne_zero_of_lt (by exact_mod_cast hp0) (by exact_mod_cast hθ1)
          (by exact_mod_cast hθ2) hσ hτ), ?_, ?_⟩
    · apply pow_ne_zero
      unfold edgeSign
      split <;> simp
    · rw [hNs _ hNw, ← hΦ, readout_weighted_covariance hωl ho hM1, mixedOp_apply, hw, hpd, hξ]
      simp only [map_add, map_mul, readoutMap_X_one]
      have hc : ∀ r : ℚ, readoutMap ω (C r) = C r := fun r => by
        rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _
      rw [hc, hc, hc, hc]
      push_cast; ring
    · rw [hNs _ hNp, ← hΦ, readout_hall_covariance hωl ho hM1, hpd, hξ, map_mul,
        readoutMap_X_one]
      have hc : ∀ r : ℚ, readoutMap ω (C r) = C r := fun r => by
        rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _
      rw [hc, map_mul]
      ring

end SkewRibbonPeriod
