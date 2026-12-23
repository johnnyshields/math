-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueWhole

/-!
# The row value at `τ = 0`, orders `0 … M - 2`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation `ph:row-value` at
`τ = 0`: `T_n = -G'_{n r + δ + t}` for `0 ≤ n ≤ M - 2`.  With `d_0`, `d_1` the outside gradients of
`G'_{δ+t}`, `G'_{r+δ+t}` (the basis vectors of the row potential), the row recursion and the
terminal gradient give the outside gradient of the whole record; the fine row value
(`fineE_eq_zero`) removes the low and clock dependence; the substitution carries the result to the
whole record.  The top order `M - 1` is the last value of the paper and is not covered here.

The inputs are the cutoff equations, `PurePGCutoffInput` and `AdjacentPrefixInput` at these `d_0`,
`d_1`, the Jacobi currents `J_1 = 0`, `J_2 ≠ 0`, the baseline identity, and the absence of outside
denominator coordinates at the positions `n r + δ + t`, `2 ≤ n ≤ M - 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSRVZ {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ}

/-- **`ph:row-value` at `τ = 0` for `0 ≤ n ≤ M - 2`.** -/
theorem landingRowValue_zero_range (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hm : FineMates L s t) (hr : 0 < L.μ.period.toNat) (hM : 3 ≤ L.M)
    (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hb0 : 0 ≤ (β : ℤ)) (hbr : (β : ℤ) < L.μ.period.toNat) (hbs : (β : ℤ) ≠ s)
    (hβ : (β : ℤ) = (s : ℤ) - δ) (hδ : 0 < δ) (hδL : δ = L.δ)
    (hGpos : ∀ n : ℕ, 2 ≤ n → n ≤ L.M - 1 → ∀ o : OutIn L,
      partialField (inFine L o) (fineGz L t ((n : ℤ) * L.μ.period.toNat + δ + t)) = 0)
    (hCut : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      CutoffEq L s t L.μ.period.toNat B₀ C₀ β 0 a o)
    (hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L t (L.μ.period.toNat + δ + t)))) a o)
    (hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L)
      (landingRecord L s t L.μ.period.toNat B₀ C₀ β) L.M 0) :
    ∀ n ≤ L.M - 2, landingRecord L s t L.μ.period.toNat B₀ C₀ β n
      = -fineMap L (fineGz L t (((n : ℤ) - (0 : ℕ)) * L.μ.period.toNat + δ + t)) := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set d₀ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))) with hd₀
  set d₁ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (L.μ.period.toNat + δ + t)))
    with hd₁
  have hWhole : ∀ m ≤ L.M - 2 + 1, ∀ o : OutIn L,
      partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
        = -fineMap L (partialField (inFine L o)
            (fineGz L t (((m : ℤ) - (0 : ℕ)) * L.μ.period.toNat + δ + t))) := by
    intro m hm o
    have hrec := rowRecursion_zero s t L.μ.period.toNat rfl B₀ C₀ β (by omega) o d₀ d₁
      (hCut o) (hPG o) hAdj hJ1 hJ2
    have hterm := rowTerminal_zero s t L.μ.period.toNat rfl B₀ C₀ β hM o d₀ d₁
      (hCut o) (hPG o) hAdj hJ1 hJ2 hBase
    by_cases hmM : m + 2 ≤ L.M
    · have h := hrec m hmM
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · have e : (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t = δ + t := by
            simp
          rw [e]
          rw [if_pos rfl, if_neg (by norm_num)] at h
          simp only [hd₀] at h
          linear_combination h
        · have e : (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
              = L.μ.period.toNat + δ + t := by simp
          rw [e]
          rw [if_neg (by norm_num), if_pos rfl] at h
          simp only [hd₁] at h
          linear_combination h
      · have h' : partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
            = 0 := by
          simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, if_false, add_zero] at h
          exact h
        have e : ((m : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
            = (m : ℤ) * L.μ.period.toNat + δ + t := by simp
        rw [h', e, hGpos m h2 (by omega) o, map_zero, neg_zero]
    · have hmeq : m = L.M - 1 := by omega
      subst hmeq
      rw [hterm]
      have := hGpos (L.M - 1) (by omega) le_rfl o
      have e : (((L.M - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
          = ((L.M - 1 : ℕ) : ℤ) * L.μ.period.toNat + δ + t := by simp
      rw [e, this, map_zero, neg_zero]
  have hOut := fineE_outside_of_whole (δ := δ) hmix hs hr.ne' B₀ C₀ β 0 (L.M - 2)
    hl hD (fun m hm o => hWhole m hm o)
  have hE := fineE_eq_zero (δ := δ) (τ := 0) hl hD hm hs hr hb0 hbr hbs
    (by simpa using hβ) (L.M - 2)
    (fun m _ => by
      have : (0 : ℤ) < (m : ℤ) * L.μ.period.toNat + δ := by positivity
      simpa using this.ne') (fun m hm j => hOut m hm j)
  intro n hn
  exact landingRecord_eq_neg_fineMap (δ := δ) hmix hs hr.ne' B₀ C₀ β 0 (L.M - 2) hl hD
    (fun m hm => hE m hm) n hn

/-- **The fine row value at `τ = 0` for `0 ≤ m ≤ M - 2`.** -/
theorem fineE_zero_range (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hm : FineMates L s t) (hr : 0 < L.μ.period.toNat) (hM : 3 ≤ L.M)
    (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hb0 : 0 ≤ (β : ℤ)) (hbr : (β : ℤ) < L.μ.period.toNat) (hbs : (β : ℤ) ≠ s)
    (hβ : (β : ℤ) = (s : ℤ) - δ) (hδ : 0 < δ) (hδL : δ = L.δ)
    (hGpos : ∀ n : ℕ, 2 ≤ n → n ≤ L.M - 1 → ∀ o : OutIn L,
      partialField (inFine L o) (fineGz L t ((n : ℤ) * L.μ.period.toNat + δ + t)) = 0)
    (hCut : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      CutoffEq L s t L.μ.period.toNat B₀ C₀ β 0 a o)
    (hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L t (L.μ.period.toNat + δ + t)))) a o)
    (hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L)
      (landingRecord L s t L.μ.period.toNat B₀ C₀ β) L.M 0) :
    ∀ m ≤ L.M - 2, fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
      (β : ℤ) 0 m = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set d₀ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))) with hd₀
  set d₁ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (L.μ.period.toNat + δ + t)))
    with hd₁
  have hWhole : ∀ m ≤ L.M - 2 + 1, ∀ o : OutIn L,
      partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
        = -fineMap L (partialField (inFine L o)
            (fineGz L t (((m : ℤ) - (0 : ℕ)) * L.μ.period.toNat + δ + t))) := by
    intro m hm o
    have hrec := rowRecursion_zero s t L.μ.period.toNat rfl B₀ C₀ β (by omega) o d₀ d₁
      (hCut o) (hPG o) hAdj hJ1 hJ2
    have hterm := rowTerminal_zero s t L.μ.period.toNat rfl B₀ C₀ β hM o d₀ d₁
      (hCut o) (hPG o) hAdj hJ1 hJ2 hBase
    by_cases hmM : m + 2 ≤ L.M
    · have h := hrec m hmM
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · have e : (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t = δ + t := by
            simp
          rw [e]
          rw [if_pos rfl, if_neg (by norm_num)] at h
          simp only [hd₀] at h
          linear_combination h
        · have e : (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
              = L.μ.period.toNat + δ + t := by simp
          rw [e]
          rw [if_neg (by norm_num), if_pos rfl] at h
          simp only [hd₁] at h
          linear_combination h
      · have h' : partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
            = 0 := by
          simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, if_false, add_zero] at h
          exact h
        have e : ((m : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
            = (m : ℤ) * L.μ.period.toNat + δ + t := by simp
        rw [h', e, hGpos m h2 (by omega) o, map_zero, neg_zero]
    · have hmeq : m = L.M - 1 := by omega
      subst hmeq
      rw [hterm]
      have := hGpos (L.M - 1) (by omega) le_rfl o
      have e : (((L.M - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
          = ((L.M - 1 : ℕ) : ℤ) * L.μ.period.toNat + δ + t := by simp
      rw [e, this, map_zero, neg_zero]
  have hOut := fineE_outside_of_whole (δ := δ) hmix hs hr.ne' B₀ C₀ β 0 (L.M - 2)
    hl hD (fun m hm o => hWhole m hm o)
  have hE := fineE_eq_zero (δ := δ) (τ := 0) hl hD hm hs hr hb0 hbr hbs
    (by simpa using hβ) (L.M - 2)
    (fun m _ => by
      have : (0 : ℤ) < (m : ℤ) * L.μ.period.toNat + δ := by positivity
      simpa using this.ne') (fun m hm j => hOut m hm j)
  exact hE

/-- **The top value** `T_{M-1} = -G'_{(M-1)r+δ+t}` at `τ = 0`, in the fine field: the last value of
`ph:row-value`.  The alias argument stops one order short: the low partials of `E_{M-1}` equal the
outside partials of `E_M`, and no cutoff equation constrains `∇T_M` (at `a = M` every current
`J_b`, `b ≥ M`, vanishes, and `J_1 = 0` removes `T_M`).  The paper obtains the value from the
first graded part of the splice. -/
def RowTopValue (L : LandingData) (t s : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (β : ℤ) : Prop :=
  fineE L t L.μ.period.toNat s δ B₀ C₀ β 0 (L.M - 1) = 0

/-- **`ph:row-value` at `τ = 0` for all `0 ≤ n ≤ M - 1`**, given the top value. -/
theorem landingRowValue_zero_full (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : 0 < L.μ.period.toNat) (hM : 3 ≤ L.M)
    (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hE : ∀ m ≤ L.M - 2, fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) (β : ℤ) 0 m = 0)
    (htop : RowTopValue L t s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)) :
    ∀ n ≤ L.M - 1, landingRecord L s t L.μ.period.toNat B₀ C₀ β n
      = -fineMap L (fineGz L t (((n : ℤ) - (0 : ℕ)) * L.μ.period.toNat + δ + t)) := by
  intro n hn
  refine landingRecord_eq_neg_fineMap (δ := δ) hmix hs hr.ne' B₀ C₀ β 0 (L.M - 1) hl hD ?_ n hn
  intro m hm
  by_cases h : m ≤ L.M - 2
  · exact hE m h
  · have : m = L.M - 1 := by omega
    subst this
    exact htop

end SkewRibbonRecognition.Comparison
