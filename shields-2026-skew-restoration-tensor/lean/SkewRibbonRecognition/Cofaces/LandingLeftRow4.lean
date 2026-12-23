-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow4.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow4.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow4.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingLeftRow3

/-!
# The one-period row annihilates every column of `Y_J` but `t`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a mixed landing the row
`λ = ellResp` satisfies `∑_{x ∈ X_J} λ_x h_{x - y} = 0` at every column `y ≠ t` of `Y_J`, and its
top coefficient `λ_{N_J}` is nonzero.

* `leftRow_kernel`: the column relations.
* `leftRow_top`: `λ_{N_J} = (JT(ρ, κ)⁻¹)_{σ, v} ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y)
  (h : ℤ → CohField) (hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = cohH n) {σ : Fin k}
  (hσ : κ σ = s)
include hc hph hρi hκi hρ hκ hh hσ

/-- **The one-period row annihilates every column of `Y_J` except `t`.** -/
theorem leftRow_kernel {y : ℤ} (hy : y ∈ betaY L.μ.E) (hyt : y ≠ t) :
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * cohH (x - y) = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hdet := jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hneg : ∀ n : ℤ, n < 0 → cohH n = 0 := fun n hn => cohH_neg n hn
  rw [sum_betaX_leftRow hc hph ρ κ hρi hκi hρ hκ h hh hσ (fun x => cohH (x - y))]
  by_cases hyr : y < L.μ.period
  · have hyC : y ∈ nativeCols L.μ t :=
      Finset.mem_erase.mpr ⟨hyt, Finset.mem_filter.mpr ⟨hy, hyr⟩⟩
    obtain ⟨c, hc'⟩ := (hκ y).mp hyC
    have := ell_one_rel h L.μ.period.toNat ρ κ σ hdet c
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hrz, hc']
    have e1 : h (ρ b - y) = cohH (ρ b - y) :=
      hh _ (by have := (hb1 b).2; have := (hb2 c).1; rw [← hc'] at *; omega)
    rw [e1]
    by_cases hv : ρ b ≤ L.μ.width
    · have e2 : h (L.μ.period + ρ b - y) = cohH (L.μ.period + ρ b - y) :=
        hh _ (by have := (hb2 c).1; rw [← hc'] at *; omega)
      rw [e2]
    · have hz : PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat ρ κ σ b) = 0 := by
        rw [mixedEll_coeff_zero _ _ _ _ _ _ hdet]
        exact jtG_h_inv_private_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ (by omega)
      rw [hz, zero_mul, zero_mul]
  · obtain ⟨hy1, hy2, hy3, hy4⟩ := betaY_high L.legal hc hph hy (by omega)
    have hyC : y - L.μ.period ∈ nativeCols L.μ t :=
      Finset.mem_erase.mpr ⟨hy3, Finset.mem_filter.mpr ⟨hy1, by omega⟩⟩
    obtain ⟨c, hc'⟩ := (hκ _).mp hyC
    have hz0 := ell_zero_rel h L.μ.period.toNat ρ κ σ hdet c
    have hσc : σ ≠ c := fun hsc => hy2 (by rw [← hc', ← hsc, hσ])
    rw [if_neg hσc] at hz0
    rw [← hz0]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg' : cohH (ρ b - y) = 0 := hneg _ (by have := (hb1 b).2; omega)
    have hidx : L.μ.period + ρ b - y = ρ b - κ c := by omega
    rw [hneg', mul_zero, zero_add, hidx]
    rw [hh _ (by have := (hb1 b).2; have := (hb2 c).1; omega)]

/-- **The top coefficient of the row is nonzero.** -/
theorem leftRow_top {β : Fin k} (hβ : ρ β = L.μ.width) :
    ellResp h L.μ.period.toNat ρ κ σ (span L.μ.E : ℤ) = (jtG cohH ρ κ)⁻¹ σ β ∧
      ellResp h L.μ.period.toNat ρ κ σ (span L.μ.E : ℤ) ≠ 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have e : (span L.μ.E : ℤ) = L.μ.period + ρ β := by omega
  rw [e, leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ,
    jtG_h_eq hc hph ρ κ hρi hκi hρ hκ h hh hσ]
  exact ⟨rfl, native_eta_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ hσ hβ⟩

end Landing

end SkewRibbonRecognition
