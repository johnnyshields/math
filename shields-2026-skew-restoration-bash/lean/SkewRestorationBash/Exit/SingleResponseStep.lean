/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulTail
import SkewRestorationBash.Exit.SingleDiffLower

/-!
# The response step

Two parents with the same whole have the same paired coframe product below the top label.  When
every coefficient strictly below degree `t` of the four coframes lies in the field of the raws of
`S`, the difference of the sums of their degree-`t` coefficients does too.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response Hprod

/-- **The response step.** -/
theorem response_step {r s : ℕ} (A : Profile r) (B : Profile s) (N : ℕ+)
    (hA : ((N : ℕ) : ℤ) = A.xi 0) (hB : ((N : ℕ) : ℤ) = B.xi 0) (h : A.schur = B.schur)
    {S : Finset ℕ+} {t : ℕ} (ht0 : 0 < t) (htN : t < (N : ℕ))
    (hmid : ∀ a, 0 < a → a < t →
      InVars S ((profileForwardCoframe A).coeff a) ∧
        InVars S ((profileReflectedCoframe A).coeff a) ∧
        InVars S ((profileForwardCoframe B).coeff a) ∧
        InVars S ((profileReflectedCoframe B).coeff a)) :
    InVars S (((profileForwardCoframe A).coeff t + (profileReflectedCoframe A).coeff t) -
      ((profileForwardCoframe B).coeff t + (profileReflectedCoframe B).coeff t)) :=
  response_sum_diff_inVars _ _ _ _ (forward_coeff_zero A) (forward_coeff_zero A.rotate)
    (forward_coeff_zero B) (forward_coeff_zero B.rotate) ht0
    (profile_paired_product_coeff_eq A B N hA hB h ⟨t, htN⟩) hmid

end Bridge

end SkewRestorationBash
