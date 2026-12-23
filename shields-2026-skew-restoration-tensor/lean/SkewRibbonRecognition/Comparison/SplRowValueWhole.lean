-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueWhole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueWhole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueWhole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineRowBridge

/-!
# The whole row value from the fine row value

If `T_m = -G'_{(m-τ)r+δ+t}` in the fine field for `m ≤ N`, then the same holds for the whole
record `T_n(H_R)` of the chart (`landingRecord_eq_neg_fineMap`): the denominator coefficients do
not involve the clock, so the substitution `ψ` fixes them in degree zero and the coefficient
`[u^{n-m}]` kills every lower order.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSRW {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ}

theorem wholeTwistMap_fineGz (s : ℕ) (z : ℤ) :
    wholeTwistMap L s (fineGz L t z) = PowerSeries.C (fineMap L (fineGz L t z)) := by
  let S : Subring (CoordField (FineCoords L)) :=
    RingHom.eqLocus (wholeTwistMap L s) ((PowerSeries.C).comp (fineMap L))
  have key : ∀ c : FineCoords L, c ≠ clockCoord L s → (coordElt c : CoordField (FineCoords L)) ∈ S :=
    fun c hc => by
      show wholeTwistMap L s (coordElt c) = PowerSeries.C (fineMap L (coordElt c))
      rw [wholeTwistMap_coordElt, wholeCoord, if_neg hc, add_zero, fineMap_coordElt]
  have hmem : fineGz L t z ∈ S := by
    unfold fineGz
    split_ifs with hz
    · rw [coeff_fineBaseG]
      refine S.add_mem (S.add_mem ?_ (S.sum_mem fun k _ => ?_)) (S.sum_mem fun g _ => ?_)
      · split_ifs
        · exact S.one_mem
        · exact S.zero_mem
      · split_ifs
        · exact key _ (by simp [lowGC, clockCoord])
        · exact S.zero_mem
      · split_ifs
        · exact key _ (by simp [outGC, clockCoord])
        · exact S.zero_mem
    · exact S.zero_mem
  exact hmem

/-- **The whole row value from the fine row value.** -/
theorem landingRecord_eq_neg_fineMap (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr0 : L.μ.period.toNat ≠ 0) (B₀ C₀ : Fin k → ℕ) (β τ N : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hE : ∀ m ≤ N, fineE L t L.μ.period.toNat s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
      (β : ℤ) τ m = 0) (n : ℕ) (hn : n ≤ N) :
    landingRecord L s t L.μ.period.toNat B₀ C₀ β n
      = -fineMap L (fineGz L t (((n : ℤ) - τ) * L.μ.period.toNat + δ + t)) := by
  rw [landingRecord_eq_twist s t hmix hs hr0 B₀ C₀ β hl hD n]
  have hT : ∀ m ≤ n, PowerSeries.coeff m (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat
      (s : ℤ) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))
      = -fineGz L t (((m : ℤ) - τ) * L.μ.period.toNat + δ + t) := fun m hm => by
    have := hE m (by omega)
    unfold fineE fineRec at this
    exact eq_neg_of_add_eq_zero_left this
  rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_wholeTwistMap, hT n le_rfl, map_neg]
  have hz : ∑ m ∈ Finset.range n, PowerSeries.coeff (n - m) (wholeTwistMap L s
      (PowerSeries.coeff m (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ)
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [hT m (by omega), map_neg, wholeTwistMap_fineGz, map_neg, PowerSeries.coeff_C,
      if_neg (by omega), neg_zero]
  rw [hz, zero_add]

end SkewRibbonRecognition.Comparison
