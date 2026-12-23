-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceSolveUnique.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceSolveUnique.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceSolveUnique.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# A solution of the row equations of a profile is its right coframe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`: at a
point of a field `K` where the proper matrix of a profile `P` is invertible, a vector `g` on the
columns of `P` with `∑_y g_y h_{x - y} = 0` at every row `x ≠ ξ_0` and with `g_0 ≠ 0` is a multiple
of the right coframe: `cofaceGK hk P j = g(ζ_j) / g(0)`.

* `cofaceGK_eq_of_solve`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ}

/-- **A solution of the row equations is the right coframe, up to the normalizer.** -/
theorem cofaceGK_eq_of_solve (P : Profile n)
    (hdet : (jtK hk (properRows P) (properCols P)).det ≠ 0) (g : Fin (n + 1) → K)
    (hg : ∀ i : Fin n, ∑ j : Fin (n + 1), g j * hk (P.xi i.succ - P.zeta j) = 0)
    (h0 : g (Fin.last n) ≠ 0) (j : Fin n) :
    cofaceGK hk P j = g j.castSucc / g (Fin.last n) := by
  set u : Fin n → K := fun j => g j.castSucc / g (Fin.last n) with hu
  have hT : (jtK hk (properRows P) (properCols P)) *ᵥ u = -(fun i => hk (properRows P i)) := by
    ext i
    have h := hg i
    rw [Fin.sum_univ_castSucc, Profile.zeta_last, sub_zero] at h
    simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply, Pi.neg_apply, hu, properRows,
      properCols]
    have h1 : ∑ j : Fin n, hk (P.xi i.succ - P.zeta j.castSucc) * (g j.castSucc / g (Fin.last n)) =
        (∑ j : Fin n, g j.castSucc * hk (P.xi i.succ - P.zeta j.castSucc)) / g (Fin.last n) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    field_simp
    linear_combination h
  have hunit : IsUnit (jtK hk (properRows P) (properCols P)).det := isUnit_iff_ne_zero.mpr hdet
  have : u = -((jtK hk (properRows P) (properCols P))⁻¹ *ᵥ fun i => hk (properRows P i)) := by
    have := congrArg (fun v => (jtK hk (properRows P) (properCols P))⁻¹ *ᵥ v) hT
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_neg] at this
    exact this
  unfold cofaceGK
  exact (congrFun this j).symm

end SkewRibbonRecognition
