/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateBandsFormulas.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.PrivateBands

/-!
# `LocalRowsAgree` from the two formulas

`localRowsAgree_of_formulas`: the agreement of the positive local rows of the first principal head
block of `P` and `𝒦` on the mate with those of the trial, from the formulas
`P_H = M_{1/R} P_T M_R`, `𝒦_H = M_{1/R} 𝒦_T M_{1/R'}` on each whole large interval taken as separate
hypotheses (`hproj`, `hkern`), rather than through `PrivateReturn`, whose `firstRows` field is this
conclusion.  `Grid.localRowsAgree_of_strip` is the case `hPR.projection`, `hPR.kernel`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

section FirstHead

variable {H UH UT UH' UT' R R' : K⟦X⟧} {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {p w M : ℕ} {large : ℕ → ℕ → Prop}

theorem localRowsAgree_of_formulas (hm : m = M * p + w) (hp : p ≠ 0) (hw : w < p)
    (hproj : ∀ a l, large a l → a * p + (l * p + w + 1) ≤ m + 1 →
      blk (projOpOf LH H UH) (a * p) (a * p) (l * p + w + 1) =
        mulMat (l * p + w) R⁻¹ * blk (projOpOf LT H UT) (a * p) (a * p) (l * p + w + 1) *
          mulMat (l * p + w) R)
    (hkern : ∀ a l, large a l → a * p + (l * p + w + 1) ≤ m + 1 →
      blk (kOp LH UH UH') (a * p) (a * p) (l * p + w + 1) =
        mulMat (l * p + w) R⁻¹ * blk (kOp LT UT UT') (a * p) (a * p) (l * p + w + 1) *
          mulMat (l * p + w) R'⁻¹)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M) {a l : ℕ} (hl : large a l)
    (haM : a < M) (hwin : a * p + (l * p + w + 1) ≤ m + 1) (hR : AgreeBelow p R 1)
    (hR' : AgreeBelow p R' 1) :
    LocalRowsAgree (projOpOf LH H UH) (projOpOf LT H UT) (kOp LH UH UH') (kOp LT UT UT')
      (a * p) w := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨hi0, hid⟩ := inv_agree_one hR hpos
  obtain ⟨hr0, hrd⟩ := inv_agree_one hR' hpos
  have hR0 : constantCoeff R = 1 := by
    have := hR 0 hpos
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
  have hR'0 : constantCoeff R' = 1 := by
    have := hR' 0 hpos
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
  have hRd : ∀ d, 0 < d → d < p → coeff d R = 0 := fun d hd hdp => by
    rw [hR d hdp, coeff_one, if_neg (by omega)]
  have hR'd : ∀ d, 0 < d → d < p → coeff d R' = 0 := fun d hd hdp => by
    rw [hR' d hdp, coeff_one, if_neg (by omega)]
  have hproj := hproj a l hl hwin
  have hkern := hkern a l hl hwin
  have hws : w < l * p + w + 1 := by omega
  intro i j hi
  have hi2 := i.2
  have hj2 := j.2
  have hiw : (i : ℕ) < p := by omega
  constructor
  · have e := congrFun (congrFun hproj ⟨i, by omega⟩ ) ⟨j, by omega⟩
    have h1 := entry_eq_of_firstBand (s := l * p + w) hi0 hR0 hid hRd
      (blk (projOpOf LT H UT) (a * p) (a * p) (l * p + w + 1)) ⟨i, by omega⟩ ⟨j, by omega⟩
      hiw (fun j' hj' => local_rowP hp hS a _ p (by nlinarith) ⟨i, by omega⟩ j' hiw
        (fun h => by
          have h' : p ∣ (i : ℕ) := h
          have := Nat.le_of_dvd (by omega) h'
          omega)
        (by rw [Nat.div_eq_of_lt hiw]; simpa using hj'))
    rw [← e] at h1
    exact h1
  · have e := congrFun (congrFun hkern ⟨i, by omega⟩ ) ⟨j, by omega⟩
    have h1 := entry_eq_of_firstBand (s := l * p + w) hi0 hr0 hid hrd
      (blk (kOp LT UT UT') (a * p) (a * p) (l * p + w + 1)) ⟨i, by omega⟩ ⟨j, by omega⟩
      hiw (fun j' hj' => local_rowK hp hS a _ p (by nlinarith) ⟨i, by omega⟩ j' hiw
        (fun h => by
          have h' : p ∣ (i : ℕ) := h
          have := Nat.le_of_dvd (by omega) h'
          omega)
        (by rw [Nat.div_eq_of_lt hiw]; simpa using hj'))
    rw [← e] at h1
    exact h1


end FirstHead

end SkewRestorationClock.Grid
