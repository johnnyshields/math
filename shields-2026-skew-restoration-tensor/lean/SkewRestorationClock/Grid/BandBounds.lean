/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BandBounds.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Grid.Gridded
import SkewRestorationClock.Operators.Truncated

/-!
# Band restrictions survive a gridded conjugation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A grid shift preserves the nongrid row and nonpivot column
restrictions of `lem:strip`.  On a principal band a positive grid shift of a tested row or column
gives zero by these restrictions."

For `T` a matrix on `Fin (s + 1)` and series `ri`, `rr` the product `M_{ri} T M_{rr}` (the shape of
both formulas of `lem:private-return`) is computed entrywise:

* `rowBand_zero`: if `T` has no entry from a nongrid row to a later band, and `ri` is gridded
  below `N`, then every nongrid row `k < N` of `M_{ri} T M_{rr}` has no entry in a later band;
* `colBand_zero`: if `T` has no entry from an earlier band to a column of phase `≠ w`, and `rr` is
  gridded below `N`, the same holds for every column `l` with `s - l < N`;
* `entry_eq_of_firstBand`: for a row `k < p` of the first band, series with no terms of degree
  `1, …, p - 1` do not change the entries `T k l`, `l < p`, when the row has no entry beyond the
  first band.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {s p : ℕ}

/-- The entry of `M_{ri} T M_{rr}` as a double sum. -/
theorem conj_apply (ri rr : K⟦X⟧) (T : Matrix (Fin (s + 1)) (Fin (s + 1)) K)
    (k l : Fin (s + 1)) :
    (mulMat s ri * T * mulMat s rr) k l =
      ∑ j : Fin (s + 1), (∑ i : Fin (s + 1), mulMat s ri k i * T i j) * mulMat s rr j l := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

/-- **Nongrid rows keep their band.**  If every nongrid row `< N` of `T` has no entry in a later band and
`ri` is gridded below `N`, then every nongrid row `k < N` of `M_{ri} T M_{rr}` has none either. -/
theorem rowBand_zero {N : ℕ} {ri rr : K⟦X⟧} (hri : GriddedBelow p N ri)
    (T : Matrix (Fin (s + 1)) (Fin (s + 1)) K)
    (hT : ∀ k l : Fin (s + 1), (k : ℕ) < N → ¬ p ∣ (k : ℕ) →
      ((k : ℕ) / p + 1) * p ≤ (l : ℕ) → T k l = 0)
    (k l : Fin (s + 1)) (hk : (k : ℕ) < N) (hkp : ¬ p ∣ (k : ℕ))
    (hl : ((k : ℕ) / p + 1) * p ≤ (l : ℕ)) :
    (mulMat s ri * T * mulMat s rr) k l = 0 := by
  rw [conj_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hlj : (l : ℕ) ≤ j
  · have : ∑ i : Fin (s + 1), mulMat s ri k i * T i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hik : (i : ℕ) ≤ k
      · by_cases hd : p ∣ (k : ℕ) - i
        · have hip : ¬ p ∣ (i : ℕ) := by
            intro h
            apply hkp
            have := dvd_add hd h
            rwa [Nat.sub_add_cancel hik] at this
          have hdiv : (i : ℕ) / p ≤ (k : ℕ) / p := Nat.div_le_div_right hik
          have hmul : ((i : ℕ) / p + 1) * p ≤ ((k : ℕ) / p + 1) * p :=
            Nat.mul_le_mul_right p (by omega)
          rw [hT i j (by omega) hip (by omega), mul_zero]
        · rw [mulMat_apply, if_pos hik, hri _ (by omega) hd, zero_mul]
      · rw [mulMat_apply, if_neg hik, zero_mul]
    rw [this, zero_mul]
  · rw [mulMat_apply, if_neg hlj, mul_zero]

/-- **Columns of phase `≠ w` keep their band.**  If every column `l > w` of phase `≠ w` of `T` with `s - l < N` has
no entry from an earlier band, and `rr` is gridded below `N`, then every such column `l` with
`s - l < N` of `M_{ri} T M_{rr}` has none either. -/
theorem colBand_zero {N w : ℕ} {ri rr : K⟦X⟧} (hrr : GriddedBelow p N rr)
    (T : Matrix (Fin (s + 1)) (Fin (s + 1)) K)
    (hT : ∀ k l : Fin (s + 1), s - (l : ℕ) < N → w < (l : ℕ) → (l : ℕ) % p ≠ w →
      (k : ℕ) < (l : ℕ) / p * p → T k l = 0)
    (k l : Fin (s + 1)) (hl : w < (l : ℕ)) (hlw : (l : ℕ) % p ≠ w) (hN : s - (l : ℕ) < N)
    (hk : (k : ℕ) < (l : ℕ) / p * p) :
    (mulMat s ri * T * mulMat s rr) k l = 0 := by
  rw [conj_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hlj : (l : ℕ) ≤ j
  · by_cases hd : p ∣ (j : ℕ) - l
    · have hphase : (j : ℕ) % p = (l : ℕ) % p := by
        obtain ⟨c, hc⟩ := hd
        have : (j : ℕ) = l + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left]
      have hdiv : (l : ℕ) / p ≤ (j : ℕ) / p := Nat.div_le_div_right hlj
      have : ∑ i : Fin (s + 1), mulMat s ri k i * T i j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hik : (i : ℕ) ≤ k
        · rw [hT i j (by omega) (by omega) (by rw [hphase]; exact hlw)
            (lt_of_le_of_lt hik (lt_of_lt_of_le hk (Nat.mul_le_mul_right p hdiv))), mul_zero]
        · rw [mulMat_apply, if_neg hik, zero_mul]
      rw [this, zero_mul]
    · have : coeff ((j : ℕ) - l) rr = 0 := hrr _ (by have := j.2; omega) hd
      rw [mulMat_apply, if_pos hlj, this, mul_zero]
  · rw [mulMat_apply (m := s) rr j l, if_neg hlj, mul_zero]

/-- **The first band is unchanged.**  Let `ri`, `rr` have constant term one and no terms of degree
`1, …, p - 1`.  If the row `k < p` of `T` has no entry at columns `≥ p`, then
`(M_{ri} T M_{rr}) k l = T k l` for every `l`. -/
theorem entry_eq_of_firstBand {ri rr : K⟦X⟧} (hri0 : constantCoeff ri = 1)
    (hrr0 : constantCoeff rr = 1) (hri : ∀ d, 0 < d → d < p → coeff d ri = 0)
    (hrr : ∀ d, 0 < d → d < p → coeff d rr = 0) (T : Matrix (Fin (s + 1)) (Fin (s + 1)) K)
    (k l : Fin (s + 1)) (hkp : (k : ℕ) < p) (hT : ∀ j : Fin (s + 1), p ≤ (j : ℕ) → T k j = 0) :
    (mulMat s ri * T * mulMat s rr) k l = T k l := by
  rw [conj_apply]
  have hinner : ∀ j : Fin (s + 1), ∑ i : Fin (s + 1), mulMat s ri k i * T i j = T k j := by
    intro j
    rw [Finset.sum_eq_single k]
    · rw [mulMat_apply, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hri0,
        one_mul]
    · intro i _ hik
      by_cases hle : (i : ℕ) ≤ k
      · rw [mulMat_apply, if_pos hle, hri _ (by have := Fin.val_ne_of_ne hik; omega)
          (by omega), zero_mul]
      · rw [mulMat_apply, if_neg hle, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp only [hinner]
  rw [Finset.sum_eq_single l]
  · rw [mulMat_apply, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hrr0,
      mul_one]
  · intro j _ hjl
    by_cases hle : (l : ℕ) ≤ j
    · by_cases hjp : p ≤ (j : ℕ)
      · rw [hT j hjp, zero_mul]
      · rw [mulMat_apply, if_pos hle, hrr _ (by have := Fin.val_ne_of_ne hjl; omega)
          (by omega), mul_zero]
    · rw [mulMat_apply, if_neg hle, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h

end SkewRestorationClock.Grid
