/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroResidue

/-!
# The residue of the zero band lives on the first row

The live-minus-zero gap of a reading of the source is a multiple of the common tensor
`coframeTensor w 1 B`, whose rows other than the first vanish, because the column of the unit series
is the first basis vector.  The live band is regular at the root of the zero board, so the residue of
the zero band is minus the residue of the gap, and its rows other than the first vanish.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

section ZeroSupport

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)

/-- **Rows other than the first of the zero residue vanish.** -/
theorem tts_zero_residue_row_zero {M : Type*} [Field M] (e : L[X] →+* K)
    (he : Function.Injective e) (ι₀ : K →+* M) (hι : Function.Injective ι₀) (α : L)
    {PF PZ : Matrix Seat Seat K} {VZ : Matrix Seat Seat L}
    (hF : HasClearedLiveMatrix e α PF 0) (hZ : HasClearedLiveMatrix e α PZ VZ)
    (T : Matrix Seat Seat M) (c : M) (hT : ∀ i j, i ≠ 0 → T i j = 0)
    (hg : (PF - PZ).map ι₀ = c • T) :
    ∀ i j, i ≠ 0 → VZ i j = 0 := by
  have h1 : HasClearedLiveMatrix e α (PF - PZ) (0 - VZ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have := cleared_live_matrix_add e α hF (tts_cleared_neg e α hZ)
    simpa using this
  obtain ⟨N, d, hd, he₁, hρ⟩ := h1
  intro i j hi
  have hQ : (PF - PZ) i j = 0 := by
    apply hι
    have := congrArg (fun A : Matrix Seat Seat M => A i j) hg
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, hT i j hi, mul_zero, map_zero]
  have hN : N i j = 0 := by
    apply he
    have := congrArg (fun A : Matrix Seat Seat K => A i j) he₁
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, hQ]; simp
  have hr := congrArg (fun A : Matrix Seat Seat L => A i j) hρ
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hN, eval_zero, Matrix.sub_apply,
    Matrix.zero_apply, zero_sub, Matrix.neg_apply, map_zero] at hr
  have : d.eval α * VZ i j = 0 := by linear_combination hr
  exact (mul_eq_zero.mp this).resolve_left hd

end ZeroSupport

end SkewRestorationBash
