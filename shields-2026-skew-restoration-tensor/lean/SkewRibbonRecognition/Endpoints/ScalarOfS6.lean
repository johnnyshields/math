-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/ScalarOfS6.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/ScalarOfS6.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/ScalarOfS6.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.LeftCoframeLowBridge
import SkewRibbonRecognition.Endpoints.SpliceTail

/-!
# The endpoint scalar from the tail identity at the contacts `(v, 0)`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`), the last paragraph of the proof: at
`s = v`, `t = 0` the small coframes of `J` are the coframes of `W` through degree `v`, so the
tail identity `[z^K] H (G_J (C_J)_{≤δ} - C_J (G_J)_{≤δ}) = 0` becomes
`[z^K] H (G_J (C_W)_{<δ} - C_J (G_W)_{<δ}) = 0`, once the degree-`δ` coefficients of the coframes
of `W` agree and the top quotients `[H G_J]_N`, `[H C_J]_N` agree.

* `scalar_swap`: the algebra of that replacement.
* `endpoint_scalar_of_tail`: the statement for an ordinary finer with contacts `(v, 0)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Polynomial SkewGluing SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe

/-- **The replacement of the `≤ δ` truncations by the `< δ` truncations.** -/
theorem scalar_swap {K : Type*} [Field K] (H : PowerSeries K) (GJ CJ GW CW : K[X]) (N d : ℕ)
    (hC : ∀ k ≤ d, CJ.coeff k = CW.coeff k) (hG : ∀ k ≤ d, GJ.coeff k = GW.coeff k)
    (hCG : CW.coeff d = GW.coeff d) (htop : coeff N (H * (GJ : PowerSeries K)) =
      coeff N (H * (CJ : PowerSeries K)))
    (h6 : coeff (N + d) (H * ((GJ * truncPoly CJ (d + 1) - CJ * truncPoly GJ (d + 1) : K[X]) :
      PowerSeries K)) = 0) :
    coeff (N + d) (H * ((GJ * truncPoly CW d - CJ * truncPoly GW d : K[X]) :
      PowerSeries K)) = 0 := by
  have eC : truncPoly CJ (d + 1) = truncPoly CW d + Polynomial.monomial d (CW.coeff d) := by
    ext n
    rw [coeff_truncPoly, Polynomial.coeff_add, coeff_truncPoly, Polynomial.coeff_monomial]
    by_cases h1 : n < d
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero, hC n (by omega)]
    · by_cases h2 : n = d
      · subst h2; rw [if_pos (by omega), if_neg (by omega), if_pos rfl, zero_add, hC n le_rfl]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega), add_zero]
  have eG : truncPoly GJ (d + 1) = truncPoly GW d + Polynomial.monomial d (GW.coeff d) := by
    ext n
    rw [coeff_truncPoly, Polynomial.coeff_add, coeff_truncPoly, Polynomial.coeff_monomial]
    by_cases h1 : n < d
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero, hG n (by omega)]
    · by_cases h2 : n = d
      · subst h2; rw [if_pos (by omega), if_neg (by omega), if_pos rfl, zero_add, hG n le_rfl]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega), add_zero]
  have e : GJ * truncPoly CJ (d + 1) - CJ * truncPoly GJ (d + 1) =
      (GJ * truncPoly CW d - CJ * truncPoly GW d) +
        Polynomial.C (GW.coeff d) * Polynomial.X ^ d * (GJ - CJ) := by
    rw [eC, eG, hCG]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
    ring
  rw [e, Polynomial.coe_add, mul_add, map_add] at h6
  have h7 : coeff (N + d) (H * (((Polynomial.C (GW.coeff d) * Polynomial.X ^ d * (GJ - CJ) :
      K[X])) : PowerSeries K)) = 0 := by
    have : H * (((Polynomial.C (GW.coeff d) * Polynomial.X ^ d * (GJ - CJ) : K[X])) :
        PowerSeries K) = PowerSeries.X ^ d * (PowerSeries.C (GW.coeff d) *
          (H * (GJ : PowerSeries K) - H * (CJ : PowerSeries K))) := by
      push_cast; ring
    rw [this, PowerSeries.coeff_X_pow_mul', if_pos (by omega), show N + d - d = N by omega,
      PowerSeries.coeff_C_mul, map_sub, htop, sub_self, mul_zero]
  rw [h7, add_zero] at h6
  exact h6


theorem coeff_zero_rightCoframe {n : ℕ} (P : Profile n) :
    (rightCoframe fracLetters P).coeff 0 = 1 := by
  unfold rightCoframe
  rw [coeff_coframeOf fracLetters]
  simp only [if_true]
  rw [Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [if_neg]
  have := colPos_pos (betaDiagramOf P) j
  omega

section Ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
  (hph : μ.IsPhases (μ.width : ℤ) 0) (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The endpoint scalar from the tail identity at the contacts `(v, 0)`.** -/
theorem endpoint_scalar_of_tail {d : ℕ} (hd : d ≤ μ.width)
    (hCG : (leftCoframe fracLetters (cellProfile μ.W).2).coeff d =
      (rightCoframe fracLetters (cellProfile μ.W).2).coeff d)
    (htop : coeff (span μ.E) (seriesOf fracLetters *
        (rightCoframe fracLetters (cellProfile μ.E).2 : PowerSeries (FractionRing Lambda))) =
      coeff (span μ.E) (seriesOf fracLetters *
        (leftCoframe fracLetters (cellProfile μ.E).2 : PowerSeries (FractionRing Lambda))))
    (h6 : coeff (span μ.E + d) (seriesOf fracLetters *
      ((rightCoframe fracLetters (cellProfile μ.E).2 *
          truncPoly (leftCoframe fracLetters (cellProfile μ.E).2) (d + 1) -
        leftCoframe fracLetters (cellProfile μ.E).2 *
          truncPoly (rightCoframe fracLetters (cellProfile μ.E).2) (d + 1) :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0) :
    coeff (span μ.E + d) (seriesOf fracLetters *
      ((rightCoframe fracLetters (cellProfile μ.E).2 *
          truncPoly (leftCoframe fracLetters (cellProfile μ.W).2) d -
        leftCoframe fracLetters (cellProfile μ.E).2 *
          truncPoly (rightCoframe fracLetters (cellProfile μ.W).2) d :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0 := by
  refine scalar_swap _ _ _ _ _ _ _ ?_ ?_ hCG htop h6
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (coeff_zero_rightCoframe _).trans (coeff_zero_rightCoframe _).symm
    · exact leftCoframe_low_eq hl hc hph hW hk0 (by omega)
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (coeff_zero_rightCoframe _).trans (coeff_zero_rightCoframe _).symm
    · exact rightCoframe_low_eq hl hc hph hW hk0 (by omega)

end Ordinary

end SkewRibbonRecognition
