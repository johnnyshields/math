-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeUnit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionExtremeCoeff
import SkewRibbonRecognition.Completion.SourceReductionStarUnit
import SkewRibbonRecognition.Completion.SourceReductionNativeTop

/-!
# The normalized extreme coefficient is an `A`-unit

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): the leading form of `det N` for the source is `C^M B^{M+1}`
(`e_det_top`), so the extreme coefficient of `e_extreme_top` is `(C^M B^{M+1})² · L_W R_W`, and
`L_W R_W` is a unit of the local ring at `A` (`e_extreme_normalized`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section extremeUnit

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW in
/-- **The leading form of `det N` for the source.** -/
theorem e_det_top :
    ztop (pivW μ.period μ.width) 0
        (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det =
      jtDet hh (cutBm μ) (cutCm μ) ^ span V * jtDet hh (cutBp μ) (cutCp μ t) ^ (span V + 1) := by
  obtain ⟨hr, -, -⟩ := ord_bounds hl hc hph hW
  have d := ordinaryNativeData hl hc hph hW
  have hsum : ∑ a, nGamma (v := μ.width) (span V) (eCM_card hl hc hph hW V) a =
      ∑ a, nRho (v := μ.width) (span V) (rfl : (eIM μ V).card = _) a :=
    Finset.sum_congr rfl fun a _ =>
      (nRho_eq_nGamma d hr (span V) rfl (eCM_card hl hc hph hW V) a).symm
  have h1 := ztop_det_native d hr (span V) (rfl : (eIM μ V).card = _) (eCM_card hl hc hph hW V)
  rw [hsum, sub_self] at h1
  rw [h1, det_nTop_marked d hr (span V) rfl (eCM_card hl hc hph hW V),
    det_nTop_private d hr (span V) rfl (eCM_card hl hc hph hW V)]
  ring

include hl hc hph hW hV in
/-- **The normalized extreme coefficient.**  The weight-zero coefficient is
`(C^M B^{M+1})² · u` with `u = L_W R_W` a unit of the local ring at `A`. -/
theorem e_extreme_normalized {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (x y : Fin (betaX V).card)
    (hXY : (portXs V x : ℤ) - portYs V y = L0 - span V) :
    ∃ u : FractionRing Lambda,
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) =
        algebraMap Lambda (FractionRing Lambda)
            (jtDet hh (cutBm μ) (cutCm μ) ^ span V *
              jtDet hh (cutBp μ) (cutCp μ t) ^ (span V + 1)) ^ 2 * u ∧
      u ∈ localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW) ∧
      u⁻¹ ∈ localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW) := by
  obtain ⟨p, q, hp, hq, hu, hu'⟩ := ordinary_extreme_unit hl hc hph hW 1 isUnit_one 0
  refine ⟨algebraMap Lambda (FractionRing Lambda) 1 *
      markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
      markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) q /
      algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBp μ) (cutCp μ t) ^ 0), ?_, hu, hu'⟩
  rw [e_extreme_top hl hc hph hW hV hw0 hwv hL n hn x y hXY p q hp hq,
    e_det_top hl hc hph hW (V := V)]
  simp only [map_one, pow_zero, one_mul, div_one]
  ring
end extremeUnit

end SkewRibbonRecognition
