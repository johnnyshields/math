-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCutoffSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCutoffSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCutoffSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Cutoff

/-!
# The first sum of the cutoff equation grouped by response order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-gradient`:
`∑_D C_{a,D} F_{D+a,i}`.  The first sum of `CutoffEq` equals `∑_{n=0}^{M} c_n F_n` with the
cutoff coefficient `c_n = ∑_{j-k = n-a} Δ(j,k) ([k<a] - [j>M-a])` (`cutoffCoeff`), because the
response vanishes at negative order and the weight vanishes above order `M`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

/-- The cutoff coefficient `c_n = C_{a, n-a}` of an array `w`. -/
def cutoffCoeff {K : Type*} [CommRing K] (M a : ℕ) (w : ℕ → ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    if (j : ℤ) + a - k = n then
      w j k * ((if k < a then 1 else 0) - (if M < j + a then 1 else 0)) else 0

/-- **Regrouping of the first cutoff sum by order.** -/
theorem cutoff_regroup {K : Type*} [CommRing K] (M a : ℕ) (w : ℕ → ℕ → K) (f : ℤ → K)
    (hf : ∀ n : ℤ, n < 0 → f n = 0) :
    ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      w j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0)) * f ((j : ℤ) + a - k))
      = ∑ n ∈ Finset.range (M + 1), cutoffCoeff M a w n * f n := by
  unfold cutoffCoeff
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  by_cases hneg : (j : ℤ) + a - k < 0
  · rw [hf _ hneg, mul_zero, mul_zero]
    refine (Finset.sum_eq_zero fun n _ => ?_).symm
    have : ¬ ((j : ℤ) + a - k = n) := by omega
    rw [if_neg this]; simp
  by_cases hbig : (M : ℤ) < (j : ℤ) + a - k
  · have h1 : ¬ (k < a) ∨ True := Or.inr trivial
    have hMa : M < j + a := by omega
    have hka : k < a := by omega
    simp only [if_pos hMa, if_pos hka, sub_self, zero_mul, mul_zero]
    refine (Finset.sum_eq_zero fun n _ => ?_).symm
    split_ifs <;> simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (j : ℤ) + a - k := ⟨((j : ℤ) + a - k).toNat, by omega⟩
    rw [← hn, Finset.sum_eq_single n]
    · simp only [if_true]; ring
    · intro b _ hb
      rw [if_neg (by intro h; apply hb; omega)]; simp
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

end SkewRibbonRecognition.Comparison
