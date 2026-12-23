/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.Polyphase
import SkewRibbonRecognition.Comparison.RowRecordSection

/-!
# Polyphase matrices of reciprocal series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for power series `f g` with
`f * g = 1`, the alphabets of `f` and `g` are convolution inverses, so their polyphase matrices are
inverse (`polyphase_alphabet_mul`).  With `g = 𝓘(f)` this is the dual alphabet's polyphase matrix.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {K : Type*} [CommRing K]

theorem alphabet_conv (f g : K⟦X⟧) (hfg : f * g = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), alphabet f i * alphabet g ((n : ℤ) - i)
      = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) hfg
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [alphabet, if_pos (Int.natCast_nonneg i), if_pos (show (0 : ℤ) ≤ n - i by omega)]
  congr 3 <;> omega

theorem polyphase_alphabet_mul {r : ℕ} (hr : 0 < r) (f g : K⟦X⟧) (hfg : f * g = 1) :
    polyphase (alphabet f) r * polyphase (alphabet g) r = 1 :=
  polyphase_mul hr _ _ (fun n hn => alphabet_neg f hn) (fun n hn => alphabet_neg g hn)
    (alphabet_conv f g hfg)

end SkewRibbonRecognition.Comparison
