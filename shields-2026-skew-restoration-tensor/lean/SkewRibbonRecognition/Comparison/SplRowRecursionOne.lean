-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowRecursionOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowRecursionOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowRecursionOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplPurePG

/-!
# The row recursion at `τ = 1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: for `τ = 1` the cutoffs
`0, …, M - 1` of the row potential equation give `∇T_n + [n = 1] d_0 + [n = 2] d_1 = 0` for
`n + 1 ≤ M` (`rowRecursion_one`).  The recursion is `cutoff_recursion_one` over a general base
ring, to avoid the instance diamond of `Derivation ℤ` on the chart field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Finset

section Recursion

variable {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] [Algebra R K]

theorem splCutoffRecursionOne (D : Derivation R K K) (M : ℕ) (J T : ℕ → K) (d₀ d₁ : K)
    (hJ0 : J 0 = 0) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 2 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0) :
    ∀ n, n + 1 ≤ M →
      D (T n) + (if n = 1 then d₀ else 0) + (if n = 2 then d₁ else 0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    set c : ℕ → K := fun m =>
      D (T m) + (if m = 1 then d₀ else 0) + (if m = 2 then d₁ else 0) with hc
    have hcut : ∑ m ∈ range (n + 1), J (n + 2 - m) * c m = 0 := by
      have h := heq n (by omega)
      have hD : D (∑ m ∈ range (n + 1), J (n + 2 - m) * T m) =
          ∑ m ∈ range (n + 1), J (n + 2 - m) * D (T m) := by
        rw [map_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
      have hs : ∑ m ∈ range (n + 1), J (n + 2 - m) * c m =
          ∑ m ∈ range (n + 1), J (n + 2 - m) * D (T m) + J (n + 1) * d₀ + J n * d₁ := by
        simp only [hc, mul_add, sum_add_distrib, mul_ite, mul_zero]
        rw [sum_ite_eq' (range (n + 1)) 1, sum_ite_eq' (range (n + 1)) 2]
        simp only [mem_range]
        rcases Nat.lt_or_ge n 2 with h2 | h2
        · rcases Nat.lt_or_ge n 1 with h1 | h1
          · have : n = 0 := by omega
            subst this
            simp [hJ0, hJ1]
          · have : n = 1 := by omega
            subst this
            simp [hJ1]
        · have e1 : n + 2 - 1 = n + 1 := by omega
          have e2 : n + 2 - 2 = n := by omega
          rw [if_pos (by omega), if_pos (by omega), e1, e2]
      rw [hs, ← hD]; exact h
    rw [sum_range_succ, show n + 2 - n = 2 by omega] at hcut
    have hz : ∑ m ∈ range n, J (n + 2 - m) * c m = 0 :=
      sum_eq_zero fun m hm => by
        have hm' := mem_range.mp hm
        rw [show c m = 0 from ih m hm' (by omega), mul_zero]
    rw [hz, zero_add] at hcut
    exact (mul_eq_zero.mp hcut).resolve_left hJ2

end Recursion

variable {L : LandingData}

/-- **The row recursion at `τ = 1`.** -/
theorem rowRecursion_one (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 1 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 1 a o)
    (hPG : ∀ a, a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ0 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 0 = 0)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    ∀ n, n + 1 ≤ L.M →
      partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β n)
        + (if n = 1 then d₀ o else 0) + (if n = 2 then d₁ o else 0) = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have heq : ∀ a, a ≤ L.M - 1 →
      partialField (inCoord L o)
          (∑ m ∈ Finset.range (a + 1),
            jacobiForm (landingArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 2 - m) *
              landingRecord L s t r B₀ C₀ β m)
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1) * d₀ o
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a * d₁ o = 0 := by
    intro a ha
    have h := cutoffEq_row_potential s t r hr B₀ C₀ β 1 a hM o d₀ d₁ (hCut a ha) (hPG a ha)
      (hAdj a ha)
    rw [map_sum]
    have hD : ∀ m ∈ Finset.range (a + 1),
        partialField (inCoord L o) (jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 2 - m) *
          landingRecord L s t r B₀ C₀ β m)
        = partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
          jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + 1) := by
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [Derivation.leibniz, partialField_landingJacobi, smul_zero, add_zero, smul_eq_mul,
        mul_comm, show a - m + 1 + 1 = a + 2 - m by omega]
    rw [Finset.sum_congr rfl hD]
    linear_combination h
  have := splCutoffRecursionOne (partialField (inCoord L o)) L.M
    (fun a => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a)
    (fun m => landingRecord L s t r B₀ C₀ β m) (d₀ o) (d₁ o) hJ0 hJ1 hJ2
    (fun a => partialField_landingJacobi s o a) heq
  exact this

end SkewRibbonRecognition.Comparison
