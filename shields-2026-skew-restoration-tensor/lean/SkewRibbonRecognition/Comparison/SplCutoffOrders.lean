-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCutoffOrders.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCutoffOrders.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCutoffOrders.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCutoffSplit
import SkewRibbonRecognition.Comparison.LandingStageCWeights

/-!
# The cutoff equation by response order

The cutoff equation `CutoffEq` at cutoff `a` and input `o` is
`c_0 F_0 + c_1 F_1 + ∑_{n=2}^{M} c_n F_n + ∑_{m ≤ a} ∂_o T_m J_{a-m+1+τ} = 0` with the whole
responses `F_n = wholeResp n` (`cutoffEq_orders`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

theorem outResp_neg (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (o : OutIn L) (n : ℤ)
    (hn : n < 0) : outResp L s t r B₀ C₀ o n = 0 := by
  rcases o with p | g
  · simp [outResp, landingResp, coeffZ, hn]
  · simp [outResp, landingRespG, coeffZ, hn]

/-- **The cutoff equation grouped by response order.** -/
theorem cutoffEq_orders (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β τ a : ℕ) (hM : 1 ≤ L.M) (o : OutIn L) :
    CutoffEq L s t r B₀ C₀ β τ a o ↔
      cutoffCoeff L.M a (landingArray L s) 0 *
          wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 0 o
        + cutoffCoeff L.M a (landingArray L s) 1 *
          wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 o
        + ∑ n ∈ Finset.Icc 2 L.M, cutoffCoeff L.M a (landingArray L s) n *
          wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o
        + ∑ m ∈ Finset.range (a + 1),
          partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
            jacobiForm (landingArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  unfold CutoffEq
  have h := cutoff_regroup L.M a (landingArray L s)
    (fun n : ℤ => outResp L s t r B₀ C₀ o n) (fun n hn => outResp_neg s t r B₀ C₀ o n hn)
  rw [h]
  have hsplit : ∑ n ∈ Finset.range (L.M + 1), cutoffCoeff L.M a (landingArray L s) n *
        outResp L s t r B₀ C₀ o (n : ℤ)
      = cutoffCoeff L.M a (landingArray L s) 0 * outResp L s t r B₀ C₀ o ((0 : ℕ) : ℤ)
        + cutoffCoeff L.M a (landingArray L s) 1 * outResp L s t r B₀ C₀ o ((1 : ℕ) : ℤ)
        + ∑ n ∈ Finset.Icc 2 L.M, cutoffCoeff L.M a (landingArray L s) n *
            outResp L s t r B₀ C₀ o (n : ℤ) := by
    have : Finset.range (L.M + 1) = {0, 1} ∪ Finset.Icc 2 L.M := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [this, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega),
      Finset.sum_pair (by norm_num)]
  rw [hsplit]
  simp only [outResp_eq_wholeResp s t r hr]

end SkewRibbonRecognition.Comparison
