-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplLambdaOneChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplLambdaOneChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplLambdaOneChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplOrderOneBridge
import SkewRibbonRecognition.Comparison.SplLambdaOne

/-!
# The order-one extended row record of the wave-free ordinary chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at the chart letters
(not the letters of `Λ`), the first-order coefficient of the extended row record is
\([u^1]\Lambda_b = -\mathrm{cf}_b\) for every integer \(b\) (`chart_lambda_order_one`); with
\(b = i - \delta\) this is the first response \(F_{1,P_i}\) of a numerator input of the chart.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **`[u¹] Λ_b = -cf_b` at the chart letters**, for the extended row record of the wave-free
ordinary chart with contacts `(v, 0)`. -/
theorem chart_lambda_order_one {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0) (b : ℤ) :
    PowerSeries.coeff 1 (lambdaSeries
        (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) L.μ.period.toNat
        (L.μ.width : ℤ) B₀ C₀ b)
      = -cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
        (cellProfile L.μ.E).2 b := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hag : ∀ m ≤ P.xi 0, landingAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat m =
      landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat m := fun m hm =>
    landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hneg : ∀ m < 0, landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat m = 0 :=
    fun m hm => by unfold landingBaseAlphabet chartAlphabet; simp [hm]
  obtain ⟨h0f, hdetTf, hcf0f⟩ := chart_local_hyps hc hW hph B₀ C₀ hBi hCi hB hC
  have hbr : ∀ i : Fin k, B₀ i < L.μ.period := fun i =>
    ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
  have hcn : ∀ j : Fin k, 0 ≤ C₀ j := fun j =>
    ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
  have e0 : blockZero (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) B₀ C₀ =
      blockZero (landingAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) B₀ C₀ := by
    ext i j; simp only [blockZero, Matrix.of_apply]
    exact (hag _ (by have := hbr i; have := hcn j; omega)).symm
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i ≤ P.xi 0 := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have eT : jtK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) (properRows P.rotate)
      (properCols P.rotate) =
      jtK (landingAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) (properRows P.rotate)
        (properCols P.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact (hag _ (by have := hrow i; have := hcol j; omega)).symm
  exact lambda_order_one_ordinary_det _ hneg hl hW hc hph rfl rfl B₀ C₀ hBi hCi hB hC
    (by rw [e0]; exact h0f) (by rw [eT]; exact hdetTf) b

end SkewRibbonRecognition
