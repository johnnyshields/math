-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplDenominatorResp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplDenominatorResp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplDenominatorResp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplNumeratorResp
import SkewRibbonRecognition.Comparison.OrdPinTheta

/-!
# The first whole response at a denominator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at an outside
denominator input `g` of the ordinary chart with contacts `(v, 0)`, the first whole response is
\(\sum_{x \in X_J} \mathrm{cf}_x\, h_{x-(g-\delta)}\) over the chart letters
(`wholeResp_one_denominator`), the coframe-sum form of \([u^1]\Theta_{g-\delta}\).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **The first whole response at a denominator input.** -/
theorem wholeResp_one_denominator {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0)
    (g : OutsideG L.μ.E L.μ.width) :
    wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inr g)
      = ∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
          (cellProfile L.μ.E).2 x *
        landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat
          (x - (((g.val.toNat : ℕ) : ℤ) - L.δ)) := by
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
  have hcf0 : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) P
      ((L.μ.period : ℤ) + (L.μ.width : ℤ)) ≠ 0 := by
    rw [← hN, cfK_xi_zero]; exact one_ne_zero
  have h := coeff_one_thetaSeries_eq_coframe_sum
    (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) hneg hl hW hc hph rfl rfl
    B₀ C₀ hBi hCi hB hC (by rw [e0]; exact h0f) (by rw [eT]; exact hdetTf) hcf0
    (((g.val.toNat : ℕ) : ℤ) - L.δ)
  rw [← h]
  simp only [wholeResp, kindF, inKind, inPos, Sum.elim_inr, ordinaryFG, coeffZ, Nat.cast_one,
    show ¬ ((1 : ℤ) < 0) from by norm_num, if_false]
  simp only [Bool.false_eq_true, if_false]
  rfl

end SkewRibbonRecognition
