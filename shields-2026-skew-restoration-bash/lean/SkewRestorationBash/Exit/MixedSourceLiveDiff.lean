/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPairBandGradient
import SkewRestorationBash.Exit.MixedLinkFlags
import SkewRestorationBash.Exit.MixedFirstCapSurgery

/-!
# The difference of two heads read against one cap

`same_cap_diff_entries`: for two heads `Za`, `Zb` that each contain a cap that omits column zero,
read in the gauge of that cap, the difference of their normalized inverses is a first-row matrix
whose first row is the logarithmic gradient of the ratio of the two head determinants.
`reflected_det_eq`: boards with reflected flags have the same coherent determinant, so two such
differences for a pair of reflected readings agree.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Diff

variable {w : ℕ}

/-- The inclusion of a cap in a head, from the integer images of the flags. -/
theorem incl_of_img (C Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : C.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) ⊆
      Z.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)))
    (hc : ∀ z ∈ Z.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)), z ≠ 0 →
      z ∈ C.cols.image (fun i : Fin (w + 1) => (i.val : ℤ))) :
    C.rows ⊆ Z.rows ∧ ∀ i ∈ Z.cols, i ≠ 0 → i ∈ C.cols := by
  refine ⟨fin_sub_of_img hr, fun i hi hne => ?_⟩
  refine fin_mem_img.mp (hc _ (fin_mem_img.mpr hi) (fun h => hne ?_))
  have h' : i.val = 0 := by exact_mod_cast h
  exact Fin.ext (by simpa using h')

/-- Boards with reflected flags have the same coherent determinant. -/
theorem reflected_det_eq (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrow : ∀ i, i ∈ B.rows ↔ i.rev ∈ A.cols) (hcol : ∀ i, i ∈ B.cols ↔ i.rev ∈ A.rows) :
    B.toBias.coherentDet = A.toBias.coherentDet := by
  have hrk := gapBoard_rank_eq_of_reflect A B hrow
  exact coherentDet_eq_of_reflected A.toBias B.toBias hrk
    (fun i => OrdinaryGapBoard.rowEmb_reflect A B hrk hrow i)
    (fun i => OrdinaryGapBoard.colEmb_reflect A B hrk hcol i)

/-- The difference of two heads read against one cap, entry by entry. -/
theorem same_cap_diff_entries (g : (PowerSeries CohField)ˣ)
    (C Za Zb : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hcr : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0 : (0 : Fin (w + 1)) ∉ C.cols)
    (hra : C.rows ⊆ Za.rows) (hca : ∀ i ∈ Za.cols, i ≠ 0 → i ∈ C.cols)
    (hrb : C.rows ⊆ Zb.rows) (hcb : ∀ i ∈ Zb.cols, i ≠ 0 → i ∈ C.cols) (i q : Fin (w + 1)) :
    (normalizedInverse (capSeriesGauge w g) Za.physicalInverse -
        normalizedInverse (capSeriesGauge w g) Zb.physicalInverse) i q =
      if i = 0 then
        biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
          Zb.toBias.coherentDet Za.toBias.coherentDet q
      else 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl, Matrix.sub_apply]
    exact same_cap_band_gradient g C Za Zb hcr h0 hra hca hrb hcb q
  · rw [ite_eq_right hi]
    have sa := mixed_first_cap_surgery_explicit C Za g hcr h0 hra (fun x hx => by
      by_cases hx0 : x = 0
      · exact hx0 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hca x hx hx0))
    have sb := mixed_first_cap_surgery_explicit C Zb g hcr h0 hrb (fun x hx => by
      by_cases hx0 : x = 0
      · exact hx0 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hcb x hx hx0))
    have e : normalizedInverse (capSeriesGauge w g) Za.physicalInverse -
        normalizedInverse (capSeriesGauge w g) Zb.physicalInverse =
        (normalizedInverse (capSeriesGauge w g) Za.physicalInverse -
          normalizedInverse (capSeriesGauge w g) C.physicalInverse) -
        (normalizedInverse (capSeriesGauge w g) Zb.physicalInverse -
          normalizedInverse (capSeriesGauge w g) C.physicalInverse) := by abel
    rw [e, sa, sb]
    simp [Matrix.vecMulVec_apply, hi]

end Diff

end SkewRestorationBash
