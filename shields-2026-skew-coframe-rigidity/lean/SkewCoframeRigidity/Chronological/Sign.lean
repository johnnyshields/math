/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Compound.Forward

/-!
# The Laplace signs of two Schur-equal flag pairs agree

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): the signs `ε_A`, `ε_B` of the target coordinates agree.  In the
proof of the ordinary parity-word criterion, coherent Toeplitz substitution gives equality up to
this fixed sign ratio on every uncolored two-shear word, and a nonzero positive history excludes a
minus sign.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N r : ℕ}

/-- Two flag pairs of a common frame and row count with the same skew determinant have the same
Laplace sign `ε`.

**Differs from the paper's route.**  The paper substitutes coherent Toeplitz columns; here the
parameters of the two-shear products are nilpotent (`hyp_of_eq`), the chronological coefficient of
a word with a positive history is extracted (`hyp_to_vec`, `cw_stT`), and the positive count
excludes a minus sign. -/
theorem eps_eq_of_s_eq (F F' : FlagPair N r) (h : F.s = F'.s) : F.eps = F'.eps := by
  obtain ⟨w0, hw0⟩ := F.exists_hist
  have hb := (F.bidegree w0 hw0.ne').2
  have h0 := hyp_to_vec w0 (lamFF F F') (hyp_of_eq F F' h w0)
  have hsum : ∑ S, ((lamFF F F' S : ℤ) : ℚ) * cw w0 S =
      (F'.eps : ℚ) * cw w0 F.stT - (F.eps : ℚ) * cw w0 F'.stT := by
    simp [lamFF, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, cw_stT F w0 hb, cw_stT F' w0 hb, ← parity_forward F F' h w0] at h0
  have hc : (0 : ℚ) < (F.C w0 : ℚ) := by exact_mod_cast hw0
  have h1 : ((F'.eps : ℚ) - F.eps) * (F.C w0 : ℚ) = 0 := by linarith
  have h2 : (F'.eps : ℚ) = F.eps := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · linarith
    · exact absurd h3 hc.ne'
  exact_mod_cast h2.symm

end SkewCoframeRigidity.Chronological
