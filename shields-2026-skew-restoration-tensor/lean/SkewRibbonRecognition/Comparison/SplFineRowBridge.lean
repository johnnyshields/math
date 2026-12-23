-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineRowBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineRowBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineRowBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineRowValue2

/-!
# From the whole row gradient to the fine outside gradient

The recursion gives the outside gradient of the whole record `T_m(H_R)`.  Through
`landingRecord_eq_twist`, the outside gradient of `E_m = T_m + G'_{(m-τ)r+δ+t}` in the fine field
follows by induction on `m`: the lower orders contribute the constants `∂G' ∈ {0, 1}`, which
the substitution leaves untouched in positive degree, and the order-zero coefficient of the
substitution is `fineMap` (`fineE_outside_of_whole`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFRB {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ}

theorem partialField_inFine_fineGz_01 (o : OutIn L) (z : ℤ) :
    partialField (inFine L o) (fineGz L t z) = 0 ∨ partialField (inFine L o) (fineGz L t z) = 1 := by
  rcases o with p | g
  · left
    exact partialField_fineGz_nonG _ (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) z
  · have := partialField_fineGz_outG (L := L) (t := t) g z
    by_cases h : z = (g.val.toNat : ℤ)
    · right; rw [show inFine L (.inr g) = (outGC g : FineCoords L) from rfl, this, if_pos h]
    · left; rw [show inFine L (.inr g) = (outGC g : FineCoords L) from rfl, this, if_neg h]

/-- **The fine outside gradient of `E_m` from the whole row gradient.** -/
theorem fineE_outside_of_whole (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr0 : L.μ.period.toNat ≠ 0) (B₀ C₀ : Fin k → ℕ) (β τ N : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hWhole : ∀ m ≤ N + 1, ∀ o : OutIn L,
      partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B₀ C₀ β m)
        = -fineMap L (partialField (inFine L o)
            (fineGz L t (((m : ℤ) - τ) * L.μ.period.toNat + δ + t)))) :
    ∀ m ≤ N + 1, ∀ o : OutIn L, partialField (inFine L o)
      (fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ) τ m)
        = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm o
    have htw := landingRecord_eq_twist s t hmix hs hr0 B₀ C₀ β hl hD m
    have hd := congrArg (partialField (inCoord L o)) htw
    rw [hWhole m hm o, map_sum] at hd
    simp only [der_coeff_wholeTwistMap] at hd
    rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_wholeTwistMap] at hd
    have hlow : ∑ m' ∈ Finset.range m, PowerSeries.coeff (m - m') (wholeTwistMap L s
        (partialField (inFine L o) (PowerSeries.coeff m' (rowRecordAt (alphabet (fineH L t))
          L.μ.period.toNat (s : ℤ) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))))) = 0 := by
      refine Finset.sum_eq_zero fun m' hm' => ?_
      have hm'm := Finset.mem_range.mp hm'
      have h1 := ih m' hm'm (by omega) o
      unfold fineE fineRec at h1
      rw [map_add] at h1
      have h2 : partialField (inFine L o) (PowerSeries.coeff m' (rowRecordAt (alphabet (fineH L t))
          L.μ.period.toNat (s : ℤ) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)))
          = -partialField (inFine L o) (fineGz L t (((m' : ℤ) - τ) * L.μ.period.toNat + δ + t)) :=
        eq_neg_of_add_eq_zero_left h1
      rw [h2]
      rcases partialField_inFine_fineGz_01 (t := t) o
          (((m' : ℤ) - τ) * L.μ.period.toNat + δ + t) with h3 | h3
      · rw [h3]; simp
      · rw [h3]
        simp only [map_neg, map_one]
        simp [PowerSeries.coeff_one, show m - m' ≠ 0 by omega]
    rw [hlow, zero_add] at hd
    have hinj := fineMap_injective (L := L)
    unfold fineE fineRec
    rw [map_add]
    apply hinj
    rw [map_add, map_zero]
    rw [← hd]
    ring

end SkewRibbonRecognition.Comparison
