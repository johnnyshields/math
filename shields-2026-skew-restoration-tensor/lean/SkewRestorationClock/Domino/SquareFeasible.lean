/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SquareFeasible.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.ZeroBlock
import SkewRestorationClock.Domino.SquareExp
import SkewRestorationClock.Operators.Projection

/-!
# The selected square of a padded inverse is sorted

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "All feasible sorted minors are nonzero there."

`sorted_le_of_paddedInverse`: if `L` is a padded inverse of a lower triangular matrix `M` for the
selections `(C, I)` with `|I| = |C|`, the sorted enumerations satisfy `c_a ≤ i_a` (a zero block
would make the selected square singular).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Finset

theorem sorted_le_of_paddedInverse {K : Type*} [Field K] {p : ℕ}
    {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)} (hL : IsPaddedInverse M L C I)
    (hM : ∀ i c : Fin p, i < c → M i c = 0) (hcard : I.card = C.card) :
    ∀ a : Fin C.card, C.orderEmbOfFin rfl a ≤ I.orderEmbOfFin hcard a := by
  classical
  set m := C.card with hm
  let iEmb := I.orderEmbOfFin hcard
  let cEmb := C.orderEmbOfFin (rfl : C.card = m)
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun u v => M (iEmb u) (cEmb v)
  let Lm : Matrix (Fin m) (Fin m) K := Matrix.of fun v u => L (cEmb v) (iEmb u)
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
  have hdet : N.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hNL
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  intro a
  by_contra hlt
  push Not at hlt
  refine hdet (det_eq_zero_of_zero_block N a fun u v hu hv => ?_)
  simp only [N, Matrix.of_apply]
  exact hM _ _ (lt_of_le_of_lt (iEmb.monotone hu) (lt_of_lt_of_le hlt (cEmb.monotone hv)))

end SkewRestorationClock.Domino
