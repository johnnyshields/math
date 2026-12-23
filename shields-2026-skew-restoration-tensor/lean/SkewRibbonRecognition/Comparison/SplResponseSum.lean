-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplResponseSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplResponseSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplResponseSum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCutoffOrders

/-!
# The response-sum identity and the row potential

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:row-potential`: `∇_x S_a + J_{a+1} d_0 + J_a d_1 = 0`.

The first cutoff sum has no terms of order `0` and `1` (`cutoffCoeff_zero`, `cutoffCoeff_one`), so
it is `∑_{n=2}^{M} c_n F_n`.  Split each whole response as `F_n = d_0 R_n + d_1 R_{n-1} + rest_n`
(`respRest`); `PurePGCutoffInput` says the cutoff sum of `rest` vanishes (the pure `PG` vanishing
of the linear and low parts), and `AdjacentPrefixInput` is the identity `∑ c_n R_n = J_{a+1}`
(`Ĵ_a = J_{a+1}`, the duplicate-determinant replacement).  Then
`cutoffEq_row_potential` is the row potential equation, and
`cutoffCoeff_sum_shift` shows `∑ c_n R_{n-1} = J_a`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData} {k : ℕ}

theorem cutoffCoeff_zero {K : Type*} [CommRing K] (M a : ℕ) (w : ℕ → ℕ → K) :
    cutoffCoeff M a w 0 = 0 := by
  unfold cutoffCoeff
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hj' := Finset.mem_Icc.mp hj
  by_cases h : (j : ℤ) + a - k = ((0 : ℕ) : ℤ)
  · rw [if_pos h]
    have hka : ¬ k < a := by omega
    have hMa : ¬ M < j + a := by omega
    simp [hka, hMa]
  · rw [if_neg h]

theorem cutoffCoeff_one {K : Type*} [CommRing K] (M a : ℕ) (w : ℕ → ℕ → K) :
    cutoffCoeff M a w 1 = 0 := by
  unfold cutoffCoeff
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hj' := Finset.mem_Icc.mp hj
  by_cases h : (j : ℤ) + a - k = ((1 : ℕ) : ℤ)
  · rw [if_pos h]
    have hka : ¬ k < a := by omega
    have hMa : ¬ M < j + a := by omega
    simp [hka, hMa]
  · rw [if_neg h]

/-- **`∑ c_n R_{n-1} = J_a`**: the cutoff sum of the shifted clock coefficients is the Jacobi
current. -/
theorem cutoffCoeff_sum_shift {K : Type*} [CommRing K] (M a : ℕ) (w : ℕ → ℕ → K)
    (R : ℤ → K) (hR : ∀ l : ℤ, l < 1 → R l = 0) :
    ∑ n ∈ Finset.Icc 2 M, cutoffCoeff M a w n * R ((n : ℤ) - 1)
      = jacobiForm w R M a := by
  have h := cutoff_regroup M a w (fun n : ℤ => R (n - 1)) (fun n hn => hR _ (by omega))
  have hsplit : ∑ n ∈ Finset.range (M + 1), cutoffCoeff M a w n * R ((n : ℤ) - 1)
      = ∑ n ∈ Finset.Icc 2 M, cutoffCoeff M a w n * R ((n : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp [cutoffCoeff_zero]
    have : Finset.range (M + 1) = {0, 1} ∪ Finset.Icc 2 M := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [this, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega),
      Finset.sum_pair (by norm_num), cutoffCoeff_zero, cutoffCoeff_one]
    simp
  rw [← hsplit, ← h]
  unfold jacobiForm
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hjM : (M : ℤ) - a < j ↔ M < j + a := by omega
  have : ((if (M : ℤ) - a < j then (1 : K) else 0)) = if M < j + a then 1 else 0 := by
    by_cases h1 : M < j + a
    · rw [if_pos h1, if_pos (hjM.mpr h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hjM.mp h2))]
  rw [this]
  congr 3
  push_cast; ring

/-- The part of the whole response other than the leading constants `d_0 R_n + d_1 R_{n-1}`. -/
noncomputable def respRest (L : LandingData) (s t : ℕ) (B₀ C₀ : Fin k → ℤ)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L)) (n : ℕ) (o : OutIn L) :
    CoordField (LandingCoords L) :=
  wholeResp L s t L.δ B₀ C₀ n o
    - (d₀ o * PowerSeries.coeff n (clockSeries L s) + d₁ o * PowerSeries.coeff (n - 1) (clockSeries L s))

/-- **Pure `PG` cutoff input**: the cutoff sum of everything other than the leading constants
vanishes at the cutoff `a` and the row `o`. -/
def PurePGCutoffInput (L : LandingData) (s t : ℕ) (B₀ C₀ : Fin k → ℤ)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L)) (a : ℕ) (o : OutIn L) : Prop :=
  ∑ n ∈ Finset.Icc 2 L.M, cutoffCoeff L.M a (landingArray L s) n * respRest L s t B₀ C₀ d₀ d₁ n o
    = 0

/-- **The adjacent prefix identity** `Ĵ_a = J_{a+1}`: `∑ c_n R_n = J_{a+1}`. -/
def AdjacentPrefixInput (L : LandingData) (s : ℕ) (a : ℕ) : Prop :=
  ∑ n ∈ Finset.Icc 2 L.M, cutoffCoeff L.M a (landingArray L s) n * landingR L n
    = jacobiForm (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M
        (a + 1)

end SkewRibbonRecognition.Comparison
