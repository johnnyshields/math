-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueZero

/-!
# The row value at `τ = 1`, orders `0 … M - 1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation `ph:row-value` at
`τ = 1`: `T_n = -G'_{(n-1) r + δ + t}` for `0 ≤ n ≤ M - 1`, with `G'` at a negative index zero.
`d_0`, `d_1` are the outside gradients of `G'_{δ+t}`, `G'_{r+δ+t}`.  The top order `M` is the
named `RowTopValueOne`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSRVO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ}

/-- **The fine row value at `τ = 1` for `0 ≤ m ≤ M - 1`.** -/
theorem fineE_zero_range_one (hs : s ∈ lowPPositions L)
    (hm : FineMates L s t) (hr : 0 < L.μ.period.toNat) (hM : 3 ≤ L.M)
    (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hb0 : 0 ≤ (β : ℤ)) (hbr : (β : ℤ) < L.μ.period.toNat) (hbs : (β : ℤ) ≠ s)
    (hβ : (β : ℤ) = (s : ℤ) - δ + L.μ.period.toNat)
    (hw : ∀ m ≤ L.M - 1, ((m : ℤ) - 1) * L.μ.period.toNat + δ ≠ 0)
    (hmix : ¬ L.μ.case.IsMixed)
    (hGpos : ∀ n : ℕ, (n = 0 ∨ 3 ≤ n) → n ≤ L.M → ∀ o : OutIn L,
      partialField (inFine L o) (fineGz L t (((n : ℤ) - 1) * L.μ.period.toNat + δ + t)) = 0)
    (hCut : ∀ o : OutIn L, ∀ a, a ≤ L.M - 1 →
      CutoffEq L s t L.μ.period.toNat B₀ C₀ β 1 a o)
    (hPG : ∀ o : OutIn L, ∀ a, a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L t (L.μ.period.toNat + δ + t)))) a o)
    (hAdj : ∀ a, a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ0 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 0 = 0)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L)
      (landingRecord L s t L.μ.period.toNat B₀ C₀ β) L.M 1) :
    ∀ m ≤ L.M - 1, fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
      (β : ℤ) 1 m = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set d₀ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (δ + t))) with hd₀
  set d₁ : OutIn L → CoordField (LandingCoords L) :=
    fun o => fineMap L (partialField (inFine L o) (fineGz L t (L.μ.period.toNat + δ + t)))
    with hd₁
  have hWhole : ∀ m ≤ L.M - 1 + 1, ∀ o : OutIn L,
      partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
        = -fineMap L (partialField (inFine L o)
            (fineGz L t (((m : ℤ) - (1 : ℕ)) * L.μ.period.toNat + δ + t))) := by
    intro m hm o
    have hrec := rowRecursion_one s t L.μ.period.toNat rfl B₀ C₀ β (by omega) o d₀ d₁
      (hCut o) (hPG o) hAdj hJ0 hJ1 hJ2
    have hterm := rowTerminal_one s t L.μ.period.toNat rfl B₀ C₀ β hM o d₀ d₁
      (hCut o) (hPG o) hAdj hJ0 hJ1 hJ2 hBase
    by_cases hmM : m + 1 ≤ L.M
    · have h := hrec m hmM
      have hm3 : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
      rcases hm3 with rfl | rfl | rfl | h3
      · rw [if_neg (by norm_num), if_neg (by norm_num), add_zero, add_zero] at h
        have := hGpos 0 (Or.inl rfl) (by omega) o
        rw [h]
        simp only [Nat.cast_zero, Nat.cast_one] at this ⊢
        rw [this, map_zero, neg_zero]
      · have e : (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t = δ + t := by
          simp
        rw [e]
        rw [if_pos rfl, if_neg (by norm_num)] at h
        simp only [hd₀] at h
        linear_combination h
      · have e : (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
            = L.μ.period.toNat + δ + t := by simp
        rw [e]
        rw [if_neg (by norm_num), if_pos rfl] at h
        simp only [hd₁] at h
        linear_combination h
      · have h' : partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
            = 0 := by
          rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero] at h
          exact h
        have e : ((m : ℤ) - ((1 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
            = ((m : ℤ) - 1) * L.μ.period.toNat + δ + t := by simp
        rw [h', e, hGpos m (Or.inr h3) (by omega) o, map_zero, neg_zero]
    · have hmeq : m = L.M := by omega
      subst hmeq
      rw [hterm]
      have := hGpos L.M (Or.inr (by omega)) le_rfl o
      have e : (((L.M : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * (L.μ.period.toNat : ℤ) + δ + t
          = ((L.M : ℤ) - 1) * L.μ.period.toNat + δ + t := by simp
      rw [e, this, map_zero, neg_zero]
  have hOut := fineE_outside_of_whole (δ := δ) hmix hs hr.ne' B₀ C₀ β 1 (L.M - 1)
    hl hD (fun m hm o => hWhole m hm o)
  exact fineE_eq_zero (δ := δ) (τ := 1) hl hD hm hs hr hb0 hbr hbs
    (by simpa using hβ) (L.M - 1) hw (fun m hm j => hOut m hm j)

/-- The top value `T_M = -G'_{(M-1)r+δ+t}` at `τ = 1`: the paper's last value, from the first
graded part.  The alias argument stops one order short for the same reason as at `τ = 0`. -/
def RowTopValueOne (L : LandingData) (t s : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (β : ℤ) :
    Prop :=
  fineE L t L.μ.period.toNat s δ B₀ C₀ β 1 L.M = 0

/-- **`ph:row-value` at `τ = 1` for all `0 ≤ n ≤ M`**, given the top value. -/
theorem landingRowValue_one_full (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : 0 < L.μ.period.toNat) (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hE : ∀ m ≤ L.M - 1, fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) (β : ℤ) 1 m = 0)
    (htop : RowTopValueOne L t s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)) :
    ∀ n ≤ L.M, landingRecord L s t L.μ.period.toNat B₀ C₀ β n
      = -fineMap L (fineGz L t (((n : ℤ) - (1 : ℕ)) * L.μ.period.toNat + δ + t)) := by
  intro n hn
  refine landingRecord_eq_neg_fineMap (δ := δ) hmix hs hr.ne' B₀ C₀ β 1 L.M hl hD ?_ n hn
  intro m hm
  by_cases h : m ≤ L.M - 1
  · exact hE m h
  · have : m = L.M := by omega
    subst this
    exact htop

end SkewRibbonRecognition.Comparison
