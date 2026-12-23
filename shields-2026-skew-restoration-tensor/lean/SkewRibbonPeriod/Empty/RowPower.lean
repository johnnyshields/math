-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/RowPower.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/RowPower.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/RowPower.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonPeriod.Response.ClockCommutators
import SkewGluing.OlsonHarris.Plan.EdgeCase.Involution

/-!
# The row-power identity at an empty mark

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`): "its two row-power identities give
`𝓛_p f = 𝓛_q f = 0`".

For a connected inner `X` of span `p` and the horizontal empty composite `Row_B ∘ X` (of span
`N = B p`), composition covariance at offset `θ = 0` and `(V_1 - (B - 1) δ_1) h_B = 0` give
`𝓛_p s = (V_p - (N - p) δ_p) s = 0` for `s = s_{Row_B ∘ X}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial

theorem clockDer_eq_wDeriv_sub (q : ℕ) (hq : 0 < q) (lam : ℚ) :
    Response.clockDer q lam = SkewMarkedFactor.wDeriv q - lam • pDeriv q := by
  refine Response.derivation_ext_hh fun z => ?_
  rw [Response.clockDer_hh hq, Derivation.sub_apply, Derivation.smul_apply]
  rcases lt_or_ge z 1 with h | h
  · rcases lt_or_eq_of_le (show z ≤ 0 by omega) with h' | rfl
    · rw [hh_of_neg h', map_zero, map_zero, smul_zero, sub_zero,
        hh_of_neg (by omega : z - q < 0), smul_zero]
    · rw [hh_zero, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, smul_zero, sub_zero,
        hh_of_neg (by omega : (0 : ℤ) - q < 0), smul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, SkewMarkedFactor.wDeriv_X, pDeriv_X, ← smul_eq_C_mul, ← sub_smul]
    congr 1

/-- **The row-power identity.**  `𝓛_p s_{Row_B ∘ X} = 0` at clock `N - p`, `N = B p`. -/
theorem row_power_clock {X : Diagram} (hX : IsConnectedSkew X) {B : ℕ} (hB : 1 ≤ B) :
    Response.clockDer (span X) ((((B * span X : ℕ) : ℤ) - span X : ℤ) : ℚ)
      (cellSchur ((emptyMarkH X).compose (rowCells 0 (B : ℤ)))) = 0 := by
  set η := emptyMarkH X with hη
  have hp : 0 < span X := Finset.card_pos.mpr (hX.2.1.image _)
  have hleg : η.IsLegal := emptyMarkH_isLegal hX
  have hca : η.case = .a := rfl
  have hord : η.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hca]
  have hper : η.period.toNat = span X := by
    rw [hη, period_emptyMarkH hX]; simp
  obtain ⟨hhall, hcov, -, -⟩ := SkewMarkedFactor.ordinary_covariance hleg hord
  have hRO : SkewMarkedFactor.readoutMap η = SkewMarkedFactor.compositionMap η := by
    unfold SkewMarkedFactor.readoutMap; simp [hca]
  have hθ : SkewMarkedFactor.readoutOffset η = 0 := by
    unfold SkewMarkedFactor.readoutOffset
    simp only [hca]
    exact SkewMarkedFactor.ordTheta_eq_zero_empty ⟨hleg, rfl⟩
  have hΦ : cellSchur (η.compose (rowCells 0 (B : ℤ))) =
      SkewMarkedFactor.compositionMap η (hPos B) := by
    rw [SkewMarkedFactor.compositionMap_hPos η hB]
    simp [SkewMarkedFactor.normalizerRow, hη, emptyMarkH, cellSchur_empty]
  have h1 := hcov 1 le_rfl (hPos B)
  have h2 := hhall 1 le_rfl (hPos B)
  rw [hRO, hθ, hper, one_mul, pow_one] at h1
  rw [hRO, hper, one_mul, pow_one] at h2
  rw [hΦ, clockDer_eq_wDeriv_sub _ hp, Derivation.sub_apply, Derivation.smul_apply, h1, h2]
  have hmix : SkewMarkedFactor.mixedOp ((η.period : ℤ) : ℚ) (((0 : ℤ) : ℚ)) 1 (hPos B) =
      C (((span X : ℕ) : ℚ) * ((B : ℚ) - 1)) * hPos (B - 1) := by
    rw [SkewMarkedFactor.mixedOp_hPos _ _ one_pos, if_pos hB, hη, period_emptyMarkH hX]
    simp
  rw [hmix, pDeriv_hPos one_pos, if_pos hB, map_mul]
  have hC : ∀ a : ℚ, SkewMarkedFactor.compositionMap η (C a) = C a := by
    intro a
    simp [SkewMarkedFactor.compositionMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hC, smul_eq_C_mul]
  have : ((((B * span X : ℕ) : ℤ) - span X : ℤ) : ℚ) = ((span X : ℕ) : ℚ) * ((B : ℚ) - 1) := by
    push_cast; ring
  rw [this]
  ring

end SkewRibbonPeriod
