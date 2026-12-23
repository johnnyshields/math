-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SecondCutoffs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SecondCutoffs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SecondCutoffs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.StationaryPrefixId
import SkewCoframeRigidity.ClippedOperator

/-!
# The first term of the second cutoffs is the clipped operator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the first term of
`ph:second-cutoffs` is `-κ [z^{M+a-1}] 𝒯(z f(H))`, and `J_b = -κ [z^{M+b-1}] D`"): for neutralized
coframes `G`, `C` of degree at most `M` and any input series `u`, the prefix sum
`∑_D C(b,D) u_{D+b-1}` of the keyed array `κ(G_k C_{M-j} - C_k G_{M-j})` is `-κ` times the
coefficient `M + b - 1` of the clipped operator `G [uC]_{<M} - C [uG]_{<M}`.

* `trunc_coe_eq`: the polynomial truncation of `SkewCoframeRigidity` is the series truncation here.
* `jPrefix_clippedOp`.
* `jPrefix_clippedOp_X_mul`: for the input `u = z f`, the sum `∑_D C(a,D) [z^{D+a-2}] f`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries

variable {R : Type*} [CommRing R]

theorem trunc_coe_eq (M : ℕ) (f : R⟦X⟧) :
    ((PowerSeries.trunc M f : Polynomial R) : R⟦X⟧) = trunc M f := by
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  simp [trunc]

/-- **`J_b = -κ [z^{M+b-1}]` of the clipped operator.** -/
theorem jPrefix_clippedOp (κ : R) (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) (G C : Polynomial R)
    (hg : ∀ k, M < k → G.coeff k = 0) (hc : ∀ k, M < k → C.coeff k = 0) (u : R⟦X⟧) :
    jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
        (fun l => PowerSeries.coeff l u) b
      = -κ * PowerSeries.coeff (M + b - 1)
        ((SkewCoframeRigidity.clippedOp M G C u : Polynomial R) : R⟦X⟧) := by
  have h := jPrefix_adjDiff_coeff κ M b hb hbM (G : R⟦X⟧) (C : R⟦X⟧) u
    (fun k hk => by rw [Polynomial.coeff_coe]; exact hg k hk)
    (fun k hk => by rw [Polynomial.coeff_coe]; exact hc k hk)
  simp only [Polynomial.coeff_coe] at h
  rw [h]
  congr 1
  unfold SkewCoframeRigidity.clippedOp
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, trunc_coe_eq, trunc_coe_eq]

/-- For the input `u = z f`, the first term of `ph:second-cutoffs`. -/
theorem jPrefix_clippedOp_X_mul (κ : R) (M a : ℕ) (ha : 1 ≤ a) (haM : a ≤ M)
    (G C : Polynomial R) (hg : ∀ k, M < k → G.coeff k = 0) (hc : ∀ k, M < k → C.coeff k = 0)
    (f : R⟦X⟧) :
    jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
        (fun l => if l = 0 then 0 else PowerSeries.coeff (l - 1) f) a
      = -κ * PowerSeries.coeff (M + a - 1)
        ((SkewCoframeRigidity.clippedOp M G C (PowerSeries.X * f) : Polynomial R) : R⟦X⟧) := by
  rw [← jPrefix_clippedOp κ M a ha haM G C hg hc]
  congr 1
  funext l
  rcases l with _ | l
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

/-- `J_1 = 0` from the order of the defect: `J_1 = -κ [z^M] 𝒯(H)` and `ord 𝒯(H) ≥ M + 1`. -/
theorem jPrefix_one_eq_zero (κ : R) (M : ℕ) (hM : 1 ≤ M) (G C : Polynomial R)
    (hg : ∀ k, M < k → G.coeff k = 0) (hc : ∀ k, M < k → C.coeff k = 0) (Hs : R⟦X⟧)
    (hD0 : ∀ n ≤ M, (SkewCoframeRigidity.clippedOp M G C Hs).coeff n = 0) :
    jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
      (fun l => PowerSeries.coeff l Hs) 1 = 0 := by
  rw [jPrefix_clippedOp κ M 1 le_rfl hM G C hg hc Hs, Polynomial.coeff_coe,
    show M + 1 - 1 = M by omega, hD0 M le_rfl]
  simp

/-- `J_M = 0` when `G_M = C_M = 0`: the coefficient `2M - 1` of the defect vanishes. -/
theorem jPrefix_top_eq_zero (κ : R) (M : ℕ) (hM : 1 ≤ M) (G C : Polynomial R)
    (hg : ∀ k, M ≤ k → G.coeff k = 0) (hc : ∀ k, M ≤ k → C.coeff k = 0) (Hs : R⟦X⟧)
    (hD : (SkewCoframeRigidity.clippedOp M G C Hs).coeff (2 * M - 1) = 0) :
    jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
      (fun l => PowerSeries.coeff l Hs) M = 0 := by
  rw [jPrefix_clippedOp κ M M hM le_rfl G C (fun k hk => hg k hk.le) (fun k hk => hc k hk.le) Hs,
    Polynomial.coeff_coe, show M + M - 1 = 2 * M - 1 by omega, hD]
  simp

end SkewRibbonRecognition
