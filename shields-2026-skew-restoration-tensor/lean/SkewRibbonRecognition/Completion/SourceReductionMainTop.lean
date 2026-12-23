-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainJet
import SkewRibbonRecognition.Completion.SourceReductionTagTop
import SkewRibbonRecognition.Completion.SourceReductionMaskDirect
import SkewRibbonRecognition.Completion.SourceReductionMaskSubst

/-!
# The leading form of the compensated derivative of the cleared main channel

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): "Apply `C^d Top_D ∂_{t_*}` to the whole paired scalar".  Every coarse port
pair `(x, y)` of the cleared main channel reaches the same total weight, the coarse cofactor weight
plus the kernel weight `2(q + d)`; so the leading form of the compensated derivative of the
substituted channel is the substituted sum over all port pairs of the product of the leading form of
the coarse coefficient and that of the derivative of the kernel entry (`e_main_top`).  Pairs whose
kernel derivative has negative weight, `q < -d`, contribute `0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section mainTop

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The cleared coarse coefficient of the port pair `(x, y)`. -/
noncomputable def eCoarsePair (μ : MarkedInner) (s t : ℤ) (V : Diagram)
    (y0 x0 x y : Fin (betaX V).card) : Lambda :=
  eRl μ t V x * eSl μ t V y *
    (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      (portXs V) (portYs V))) y0 x *
    (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      (portXs V) (portYs V))) y x0

/-- The pivot weight of the coarse coefficient of the port pair `(x, y)`. -/
noncomputable def eCoarseWeight (V : Diagram) (y0 x0 x y : Fin (betaX V).card) : ℤ :=
  0 + 0 + ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y0 : ℤ))) +
        ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x0 : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y : ℤ)))

/-- The cleared main channel: the double sum over the coarse port pairs. -/
noncomputable def eMainX (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) (V : Diagram) (Q : ℤ) (y0 x0 : Fin (betaX V).card) : Lambda :=
  ∑ x, ∑ y, eCoarsePair μ s t V y0 x0 x y * eKernelNum hl hc hph hW (V := V) Q x y

set_option maxHeartbeats 1600000 in
include hl hc hph hW hV in
/-- **The leading form of the derivative of the cleared main channel.** -/
theorem e_main_top {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqt : ∀ k : Fin (span V), ZDeg (wPiv (M := span V)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    (hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V)
    (K0 : ℕ) (hK0 : (K0 : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) - 2 * (∑ b, 2 * (portYs V b : ℤ)) -
      2 * L0) :
    ztop (wPiv (M := span V)) (K0 : ℤ)
        (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
          (eMainX hl hc hph hW V (μ.period * span V + μ.width - w) y0 x0))) =
      MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) q)
        (∑ x, ∑ y, ztop (pivW μ.period μ.width) (eCoarseWeight V y0 x0 x y)
            (eCoarsePair μ s t V y0 x0 x y) *
          ztop (pivW μ.period μ.width)
            (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0)
            (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hpair : ∀ x y, Jet (pivW μ.period μ.width) (dh n) (eCoarseWeight V y0 x0 x y) (2 * L0 + 2)
      (eCoarsePair μ s t V y0 x0 x y) := fun x y =>
    e_coarse_pair_jet hl hc hph hW hw0 hwv hL n hn y0 x0 x y
  have hκ := fun x y => e_kernelNum_zdeg hl hc hph hW hV hw0 hwv.le x y
  have hκ' := fun x y => e_dh_kernelNum_zdeg hl hc hph hW hV hw0 hwv n L0 hn x y
  have hsum : ∀ x y, eCoarseWeight V y0 x0 x y +
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0) = (K0 : ℤ) := by
    intro x y
    unfold eCoarseWeight
    rw [hK0, hy0, hx0]
    simp only [Nat.cast_zero]
    ring
  have hp : ZDeg (pivW μ.period μ.width) ((K0 : ℤ) + 2 * L0)
      (eMainX hl hc hph hW V (μ.period * span V + μ.width - w) y0 x0) := by
    unfold eMainX
    refine ZDeg.sum _ _ fun x _ => ZDeg.sum _ _ fun y _ => ?_
    have := (hpair x y).1.mul (hκ x y)
    have e : eCoarseWeight V y0 x0 x y +
        (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ)) = (K0 : ℤ) + 2 * L0 := by
      have := hsum x y; omega
    rwa [e] at this
  have hdp : ZDeg (pivW μ.period μ.width) (K0 : ℤ)
      (dh n (eMainX hl hc hph hW V (μ.period * span V + μ.width - w) y0 x0)) := by
    unfold eMainX
    rw [map_sum]
    refine ZDeg.sum _ _ fun x _ => ?_
    rw [map_sum]
    refine ZDeg.sum _ _ fun y _ => ?_
    have := zdeg_dh_mul_jet (hpair x y) (hκ x y) (hκ' x y) (by omega)
    rwa [hsum x y] at this
  rw [ztop_dD_substΨ hr hv0 hv n hnpiv L0 q hqw hqt hp K0 (by omega) hdp]
  congr 1
  unfold eMainX
  have := ztop_dh_sum_jet (w := pivW μ.period μ.width) (D := dh n) (Finset.univ : Finset
    (Fin (betaX V).card × Fin (betaX V).card))
    (fun p => eCoarsePair μ s t V y0 x0 p.1 p.2)
    (fun p => eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) p.1 p.2)
    (fun p => eCoarseWeight V y0 x0 p.1 p.2)
    (fun p => 2 * (span V : ℤ) + 2 * (portXs V p.1 : ℤ) - 2 * (portYs V p.2 : ℤ))
    (fun p => 2 * (span V : ℤ) + 2 * (portXs V p.1 : ℤ) - 2 * (portYs V p.2 : ℤ) - 2 * L0)
    (2 * L0 + 2) (K0 : ℤ) (fun p _ => hpair p.1 p.2) (fun p _ => hκ p.1 p.2)
    (fun p _ => hκ' p.1 p.2) (fun p _ => by omega) (fun p _ => (hsum p.1 p.2).le)
  simp only [Fintype.sum_prod_type] at this
  rw [this]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [if_pos (hsum x y)]

end mainTop

end SkewRibbonRecognition
