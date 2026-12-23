-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinDualTheta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinDualTheta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinDualTheta.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinThetaGen
import SkewRibbonRecognition.Comparison.OrdPinDualRows

/-!
# The order-one residual of the antitranspose as a normalized coframe sum

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:first-response`: for the
antitranspose `J†` of an ordinary finer `J` with phases `(s, t)`, read as a finer with clock
position `t` and erased column `s`, given the order-zero and order-one left records
`L0_b = -cf_{r+B_b} / cf_{r+t}` on the marked native rows and `L1_b = -cf_b / cf_{r+t}`,
`cf_{r+t} [u¹] Θ_d = ∑_{x ∈ X†} cf_x h_{x-d}`.

* `dual_coframe_sum`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem dual_coframe_sum {K : Type*} [Field K] {μ : MarkedInner} {s t : ℤ} (hμ : μ.IsLegal)
    (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t) {k : ℕ}
    (hk : ℤ → K) (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hBim : Finset.univ.image B₀ =
      (betaX (antitranspose μ.E)).filter (fun x => 0 < x ∧ x < μ.period))
    (cf : ℤ → K) (hcf : cf (μ.period + t) ≠ 0)
    (hL1 : ∀ b, PowerSeries.coeff 1 (Comparison.leftRecord hk μ.period.toNat t B₀ C₀ b) =
      -cf (B₀ b) / cf (μ.period + t))
    (hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord hk μ.period.toNat t B₀ C₀ b) =
      if B₀ b ≤ (μ.width : ℤ) then -cf (μ.period + B₀ b) / cf (μ.period + t) else 0)
    (d : ℤ) :
    cf (μ.period + t) * PowerSeries.coeff 1 (thetaSeries hk μ.period.toNat t B₀ C₀ d) =
      ∑ x ∈ betaX (antitranspose μ.E), cf x * hk (x - d) := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span hμ
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨A, B, hA, hB, hd1, hd2, hX⟩ := dual_rows_partition hμ hW hca hph
  have hAim : A = Finset.univ.image B₀ := by rw [hA, hBim]
  have := coeff_one_thetaSeries_eq_coframe_sum_gen hk μ.period.toNat t B₀ C₀ hBi cf
    (by rw [hrz]; exact hcf) (fun w => w ≤ (μ.width : ℤ))
    (by intro b; rw [hL1, hrz]) (by intro b; rw [hL0, hrz])
    A B (betaX (antitranspose μ.E)) hAim
    (by rw [hB, hrz]) hd1 (by rw [hrz]; exact hd2)
    (by rw [hrz]; exact hX) d
  rw [hrz] at this
  exact this

end SkewRibbonRecognition
