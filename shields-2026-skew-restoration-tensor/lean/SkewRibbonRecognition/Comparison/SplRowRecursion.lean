-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowRecursion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowRecursion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowRecursion.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowPotential
import SkewRibbonRecognition.Comparison.LandingWave2Const
import SkewRibbonRecognition.Children.GradientConsumers2

/-!
# The row recursion at `τ = 0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the cutoffs
`1, …, M - 1` of the row potential equation successively give `∇T_0 + d_0 = 0`,
`∇T_1 + d_1 = 0`, and `∇T_n = 0` for `2 ≤ n ≤ M - 2` (`rowRecursion_zero`), by
`cutoff_recursion`; the terminal gradient `∇T_{M-1} = 0` follows from the gradient of the
baseline (`rowTerminal_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

section Recursion

open Finset

variable {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] [Algebra R K]

/-- The cutoff recursion of `ph:row-potential` at `τ = 0`, for a derivation over any base ring. -/
theorem splCutoffRecursion (D : Derivation R K K) (M : ℕ) (J T : ℕ → K) (d₀ d₁ : K)
    (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, 1 ≤ a → a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0) :
    ∀ n, n + 2 ≤ M → D (T n) + (if n = 0 then d₀ else 0) + (if n = 1 then d₁ else 0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    set c : ℕ → K := fun m =>
      D (T m) + (if m = 0 then d₀ else 0) + (if m = 1 then d₁ else 0) with hc
    have hcut : ∀ a, 1 ≤ a → a ≤ M - 1 → ∑ m ∈ range (a + 1), J (a + 1 - m) * c m = 0 := by
      intro a ha1 haM
      have h := heq a ha1 haM
      have hD : D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) =
          ∑ m ∈ range (a + 1), J (a + 1 - m) * D (T m) := by
        rw [map_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
      have hs : ∑ m ∈ range (a + 1), J (a + 1 - m) * c m =
          ∑ m ∈ range (a + 1), J (a + 1 - m) * D (T m) + J (a + 1) * d₀ + J a * d₁ := by
        simp only [hc, mul_add, sum_add_distrib, mul_ite, mul_zero]
        rw [sum_ite_eq' (range (a + 1)) 0, sum_ite_eq' (range (a + 1)) 1]
        simp only [mem_range, show 0 < a + 1 by omega, show 1 < a + 1 by omega, ite_true]
        have : a + 1 - 1 = a := by omega
        rw [this]; simp
      rw [hs, ← hD]; exact h
    have hrec : ∀ a, 1 ≤ a → a ≤ M - 1 → a - 1 = n → c (a - 1) = 0 := by
      intro a ha1 haM han
      have h := hcut a ha1 haM
      rw [sum_range_succ, show a + 1 - a = 1 by omega, hJ1, zero_mul, add_zero] at h
      have hmid : ∑ m ∈ range a, J (a + 1 - m) * c m =
          J (a + 1 - (a - 1)) * c (a - 1) + ∑ m ∈ range (a - 1), J (a + 1 - m) * c m := by
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ, add_comm]
      have hz : ∑ m ∈ range (a - 1), J (a + 1 - m) * c m = 0 := by
        refine sum_eq_zero fun m hm => ?_
        have hm' := mem_range.mp hm
        have := ih m (by omega) (by omega)
        have hcm : c m = 0 := this
        rw [hcm, mul_zero]
      rw [hmid, hz, add_zero, show a + 1 - (a - 1) = 2 by omega] at h
      exact (mul_eq_zero.mp h).resolve_left hJ2
    exact hrec (n + 1) (by omega) (by omega) (by omega)

end Recursion

/-- The row potential equation in the shape consumed by `cutoff_recursion` at `τ = 0`. -/
theorem rowPotential_heq (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 1 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, 1 ≤ a → a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 0 a o)
    (hPG : ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L s a) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      partialField (inCoord L o)
          (∑ m ∈ Finset.range (a + 1),
            jacobiForm (landingArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1 - m) *
              landingRecord L s t r B₀ C₀ β m)
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1) * d₀ o
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a * d₁ o = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  intro a ha1 haM
  have h := cutoffEq_row_potential s t r hr B₀ C₀ β 0 a hM o d₀ d₁ (hCut a ha1 haM)
    (hPG a ha1 haM) (hAdj a ha1 haM)
  rw [map_sum]
  have hD : ∀ m ∈ Finset.range (a + 1),
      partialField (inCoord L o) (jacobiForm (landingArray L s)
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1 - m) *
        landingRecord L s t r B₀ C₀ β m)
      = partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
        jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + 0) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [Derivation.leibniz, partialField_landingJacobi, smul_zero, add_zero, smul_eq_mul,
      mul_comm, show a - m + 1 + 0 = a + 1 - m by omega]
  rw [Finset.sum_congr rfl hD]
  linear_combination h

/-- **The row recursion at `τ = 0`.** -/
theorem rowRecursion_zero (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 1 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, 1 ≤ a → a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 0 a o)
    (hPG : ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    ∀ n, n + 2 ≤ L.M →
      partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β n)
        + (if n = 0 then d₀ o else 0) + (if n = 1 then d₁ o else 0) = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have heq := rowPotential_heq s t r hr B₀ C₀ β hM o d₀ d₁ hCut hPG hAdj
  have := splCutoffRecursion (partialField (inCoord L o)) L.M
    (fun a => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a)
    (fun m => landingRecord L s t r B₀ C₀ β m) (d₀ o) (d₁ o) hJ1 hJ2
    (fun a => by
      exact partialField_landingJacobi s o a)
    heq
  intro n hn
  have h := this n hn
  exact h

end SkewRibbonRecognition.Comparison
