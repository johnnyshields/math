/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PaddedMem.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.PaddedEval

/-!
# A padded inverse lies in any subfield containing the matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the padded proper inverse of the heat matrix has entries that are
rational functions of the letters occurring in the matrix.

If `L` is a padded inverse on `(C, I)` of a matrix `M` over `LambdaField` whose entries lie in a
subfield `F`, then every entry of `L` lies in `F` (`paddedInverse_mem`): the selected square is
invertible, its inverse is the adjugate over the determinant, and both are computed in `F`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators Finset

theorem paddedInverse_mem {n : ℕ} {M L : Matrix (Fin n) (Fin n) LambdaField}
    {C I : Finset (Fin n)} (hL : IsPaddedInverse M L C I) (F : Subfield LambdaField)
    (hM : ∀ i c, M i c ∈ F) (c i : Fin n) : L c i ∈ F := by
  classical
  by_cases hc : c ∈ C
  swap
  · rw [hL.row_eq_zero c hc i]; exact F.zero_mem
  by_cases hi : i ∈ I
  swap
  · rw [hL.col_eq_zero c i hi]; exact F.zero_mem
  have hcard : I.card = C.card := SkewRestorationClock.Domino.IsPaddedInverse.card_eq hL
  set k := C.card with hk
  let iEmb := I.orderEmbOfFin hcard
  let cEmb := C.orderEmbOfFin (rfl : C.card = k)
  let N : Matrix (Fin k) (Fin k) LambdaField := Matrix.of fun u v => M (iEmb u) (cEmb v)
  let Lm : Matrix (Fin k) (Fin k) LambdaField := Matrix.of fun v u => L (cEmb v) (iEmb u)
  have himg : C = Finset.univ.image cEmb := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      have : x ∈ Set.range cEmb := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
    · rintro ⟨v, rfl⟩; exact Finset.orderEmbOfFin_mem C rfl v
  have hNL : N * Lm = 1 := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi : iEmb u ∈ I := Finset.orderEmbOfFin_mem I hcard u
    have hi' : iEmb u' ∈ I := Finset.orderEmbOfFin_mem I hcard u'
    have := hL.right (iEmb u) hi (iEmb u') hi'
    rw [himg, Finset.sum_image (fun a _ b _ h => cEmb.injective h)] at this
    simp only [N, Lm, Matrix.of_apply]
    rw [this]
    simp [iEmb.injective.eq_iff]
  let Y : Matrix (Fin k) (Fin k) F := Matrix.of fun u v => ⟨N u v, hM _ _⟩
  have hY : Y.map F.subtype = N := by ext u v; rfl
  obtain ⟨u, hu⟩ : ∃ u, cEmb u = c := by
    have : c ∈ Set.range cEmb := by rw [Finset.range_orderEmbOfFin]; exact hc
    exact this
  obtain ⟨v, hv⟩ : ∃ v, iEmb v = i := by
    have : i ∈ Set.range iEmb := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  have hinv : Lm = N⁻¹ := (Matrix.inv_eq_right_inv hNL).symm
  have e : Lm u v = L c i := by simp only [Lm, Matrix.of_apply, hu, hv]
  have hLmuv : Lm u v = (N.det)⁻¹ * N.adjugate u v := by
    rw [hinv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hdet : N.det = F.subtype Y.det := by
    rw [← hY]; exact (RingHom.map_det F.subtype Y).symm
  have hadj : N.adjugate u v = F.subtype (Y.adjugate u v) := by
    rw [← hY]
    have := congrFun (congrFun (RingHom.map_adjugate F.subtype Y) u) v
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [← e, hLmuv, hdet, hadj]
  exact F.mul_mem (F.inv_mem (Subtype.property _)) (Subtype.property _)

end SkewRestorationClock.Domino
