/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionLfExtend.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyScaled
import SkewRestorationClock.Compensation.Comp2HeadDlog

/-!
# A linear identity on `R_0` needs only the letter-free test vectors

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "The free block, the neutral block and the test basis use only letters
through `w < S`, so the equality lifts off the normal and extends by linearity to every `v ∈ R_0`."

`Compensation.hsum_of_lamVec` reduces an identity on `R_0` to vectors with entries in `Λ`, with no
restriction on the letter `h_S`.  A hypothesis such as "the entries of the head vector are free of
`h_S`" is then required of vectors that involve `h_S` (multiply a test vector by `h_S`), and for
those it is equivalent to the identity itself.  `hsum_of_lamVec_lf` needs the identity only on the
vectors of `Λ^{w+1} ∩ R_0` with entries free of `h_S`: when the ratios `ρ_j / ρ_w` are free of
`h_S`, the basis `e_j - (ρ_j / ρ_w) e_w` of `R_0` is a letter-free vector with a letter-free common
denominator (`Cell.exists_letterFree_integral_multiple`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation
  SkewRestorationClock.Cell PowerSeries Matrix

/-- **The vectors `e_j - (ρ_j / ρ_w) e_w` have letter-free entries** when the ratios do. -/
theorem r0Basis_letterFree {S : ℕ+} {w : ℕ} {W : LambdaField⟦X⟧}
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w))) (j i : Fin (w + 1)) :
    LetterFree S (r0Basis w W j i) := by
  simp only [r0Basis, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  refine LetterFree.sub ?_ (LetterFree.mul (hρ j) ?_) <;> split_ifs
  · exact LetterFree.one
  · exact LetterFree.zero
  · exact LetterFree.one
  · exact LetterFree.zero

/-- **A linear map that kills every letter-free vector of `Λ^{w+1} ∩ R_0` kills `R_0`.**  `T` is any
matrix over `Frac Λ`; `hρ`: the ratios `ρ_j / ρ_w` are free of `h_S`; `hW`: `ρ_w ≠ 0`. -/
theorem mulVec_eq_zero_of_letterFree_lamVec {S : ℕ+} {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0)
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 → T *ᵥ lamVec x = 0) :
    ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → T *ᵥ v = 0 := by
  intro v hv
  have hρw : rhoRow w W (Fin.last w) ≠ 0 := by simpa [rhoRow] using hW
  have hbasis : ∀ j, T *ᵥ r0Basis w W j = 0 := by
    intro j
    obtain ⟨den, hden, hdenS, b', hb', hb'S⟩ :=
      exists_letterFree_integral_multiple (r0Basis w W j) (r0Basis_letterFree hρ j)
    have hlam : lamVec b' = algebraMap Lambda LambdaField den • r0Basis w W j := by
      funext i
      simp only [lamVec, Pi.smul_apply, smul_eq_mul]
      exact hb' i
    have hρb : rhoRow w W ⬝ᵥ r0Basis w W j = 0 := by
      simp only [r0Basis, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one,
        smul_eq_mul]
      field_simp
      simp
    have h1 := h b' hb'S (by rw [hlam, dotProduct_smul, hρb, smul_zero])
    rw [hlam, Matrix.mulVec_smul] at h1
    have hd : algebraMap Lambda LambdaField den ≠ 0 := fun h0 =>
      hden ((IsFractionRing.injective Lambda LambdaField) (by rw [h0, map_zero]))
    exact (smul_eq_zero.1 h1).resolve_left hd
  rw [eq_sum_r0Basis hW hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hbasis, smul_zero, Finset.sum_const_zero]

end SkewRestorationClock.Grid
