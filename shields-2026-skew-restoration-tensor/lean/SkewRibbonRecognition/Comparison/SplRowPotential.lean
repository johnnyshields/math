-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowPotential.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowPotential.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowPotential.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplResponseSum

/-!
# The row potential equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:row-potential`: from the cutoff equation of cutoff `a` at the row `o`, the pure `PG` cutoff
input and the adjacent prefix identity,
`d_0 J_{a+1} + d_1 J_a + ∑_{m ≤ a} ∂_o T_m J_{a-m+1+τ} = 0`
(`cutoffEq_row_potential`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

/-- **The row potential equation.** -/
theorem cutoffEq_row_potential (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β τ a : ℕ) (hM : 1 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : CutoffEq L s t r B₀ C₀ β τ a o)
    (hPG : PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : AdjacentPrefixInput L s a) :
    d₀ o * jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1)
      + d₁ o * jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      + ∑ m ∈ Finset.range (a + 1),
          partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
            jacobiForm (landingArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  have h := (cutoffEq_orders s t r hr B₀ C₀ β τ a hM o).mp hCut
  rw [cutoffCoeff_zero, cutoffCoeff_one, zero_mul, zero_mul, zero_add, zero_add] at h
  have hsplit : ∀ n ∈ Finset.Icc 2 L.M,
      cutoffCoeff L.M a (landingArray L s) n *
          wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o
        = cutoffCoeff L.M a (landingArray L s) n *
            respRest L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ n o
          + d₀ o * (cutoffCoeff L.M a (landingArray L s) n * landingR L n)
          + d₁ o * (cutoffCoeff L.M a (landingArray L s) n *
              (if 1 ≤ ((n : ℤ) - 1) then landingR L ((n : ℤ) - 1).toNat else 0)) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have h1 : PowerSeries.coeff n (clockSeries L s) = landingR L n :=
      coeff_clockSeries_pos s n (by omega) hn'.2
    have h2 : PowerSeries.coeff (n - 1) (clockSeries L s) =
        if 1 ≤ ((n : ℤ) - 1) then landingR L ((n : ℤ) - 1).toNat else 0 := by
      rw [if_pos (by omega), coeff_clockSeries_pos s (n - 1) (by omega) (by omega)]
      congr 1; omega
    unfold respRest
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hPG, hAdj] at h
  rw [cutoffCoeff_sum_shift L.M a (landingArray L s)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0)
    (fun l hl => by simp [show ¬ 1 ≤ l by omega])] at h
  · rw [zero_add] at h
    exact h

end SkewRibbonRecognition.Comparison
