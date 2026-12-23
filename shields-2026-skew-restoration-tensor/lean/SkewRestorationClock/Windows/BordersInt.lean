/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersInt.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.BordersLoc
import SkewRestorationClock.Windows.BordersBoard

/-!
# The end inputs of a border board are integral at `f`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the division chain divides by series of constant coefficient `1` over the
localization of `Λ` at the prime `f`.

For a selection `(u, v)` of `M_H`, `H = jtSeries`, whose proper square is the image of a matrix over
`Λ` of determinant prime to `f`, the padded inverse has entries in `Sloc` (`fLoc_paddedInv`), hence
so have the coefficients of the forward input `unitU L` and the turned input `unitU (antiT L)`
(`fLoc_unitU`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Matrix PowerSeries

variable {f : Lambda} (hf : Prime f)

include hf in
/-- **The coefficients of `unitU L` are integral when the entries of `L` are.** -/
theorem fLoc_unitU_of_entries {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hL : ∀ i j, FLoc f (L i j)) (k : ℕ) : FLoc f (coeff k (unitU m L jtSeries)) := by
  unfold unitU
  rw [map_sub]
  refine (Sloc hf).sub_mem ?_ ?_
  · rw [coeff_one]
    split_ifs
    · exact FLoc.one hf
    · exact FLoc.zero hf
  · by_cases hk : k < m + 1
    · rw [coeff_ofVec_of_lt _ hk]
      simp only [Matrix.mulVec, dotProduct]
      refine (Sloc hf).sum_mem fun c _ => (Sloc hf).mul_mem (hL _ _) ?_
      change FLoc f (coeff c jtSeries)
      simp only [jtSeries, coeff_mk]
      exact FLoc.algebraMap' hf _
    · rw [coeff_ofVec_of_not_lt _ hk]
      exact FLoc.zero hf

include hf in
/-- The padded inverse of a selection with proper square prime to `f` has entries in `Sloc`. -/
theorem fLoc_paddedInv {m n : ℕ} (u v : Fin n → Fin (m + 1)) (hu : Function.Injective u)
    (hv : Function.Injective v) (A : Matrix (Fin n) (Fin n) Lambda)
    (hAmap : properSel u v = A.map (algebraMap Lambda LambdaField)) (hA : A.det ∉ Ideal.span {f})
    (c i : Fin (m + 1)) :
    FLoc f (paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv) c i) := by
  by_cases hc : c ∈ Finset.univ.image v
  · by_cases hi : i ∈ Finset.univ.image u
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.1 hi
      rw [paddedInv_apply_select (mulMat m jtSeries) u v hu hv j i']
      have : (Matrix.of fun i j => mulMat m jtSeries (u i) (v j)) =
          A.map (algebraMap Lambda LambdaField) := hAmap
      rw [this]
      exact fLoc_inv A hA j i'
    · have hsq : (squareOf (mulMat m jtSeries) (selectEquiv u v hu hv)).det ≠ 0 := by
        rw [det_squareOf_selectEquiv]
        change (properSel u v).det ≠ 0
        rw [hAmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact fun h => hA (by
          have : A.det = 0 := (IsFractionRing.injective Lambda LambdaField)
            (h.trans (map_zero _).symm)
          rw [this]; exact Ideal.zero_mem _)
      have := (isPaddedInverse_paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv)
        hsq).col_eq_zero c i hi
      rw [this]; exact FLoc.zero hf
  · have hsq : (squareOf (mulMat m jtSeries) (selectEquiv u v hu hv)).det ≠ 0 := by
      rw [det_squareOf_selectEquiv]
      change (properSel u v).det ≠ 0
      rw [hAmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h => hA (by
        have : A.det = 0 := (IsFractionRing.injective Lambda LambdaField)
          (h.trans (map_zero _).symm)
        rw [this]; exact Ideal.zero_mem _)
    have := (isPaddedInverse_paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv) hsq).row_eq_zero
      c hc i
    rw [this]; exact FLoc.zero hf

include hf in
/-- **The forward and the turned input of a selection are integral at `f`.** -/
theorem fLoc_unitU {m n : ℕ} (u v : Fin n → Fin (m + 1)) (hu : Function.Injective u)
    (hv : Function.Injective v) (A : Matrix (Fin n) (Fin n) Lambda)
    (hAmap : properSel u v = A.map (algebraMap Lambda LambdaField)) (hA : A.det ∉ Ideal.span {f})
    (k : ℕ) :
    FLoc f (coeff k (unitU m (paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv)) jtSeries)) ∧
    FLoc f (coeff k (unitU m (antiT (paddedInv (mulMat m jtSeries) (selectEquiv u v hu hv)))
      jtSeries)) :=
  ⟨fLoc_unitU_of_entries hf _ (fLoc_paddedInv hf u v hu hv A hAmap hA) k,
    fLoc_unitU_of_entries hf _ (fun _ _ => fLoc_paddedInv hf u v hu hv A hAmap hA _ _) k⟩

end SkewRestorationClock.Windows
