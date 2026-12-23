/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/AdjointStrip.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumWrapper

/-!
# The adjoint of a strip projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`: "each opposite projection is adjoint for its own pairing
`[z^w] W x y`").

Over a field `F` into which `K⟦t⟧` maps with `t ≠ 0` (`ι`), let `T†` be the adjoint for the
pairing `B(x, y) = [z^w] x y` (`dag`, `dag_phaseMat`: multiplication is self-adjoint).  The adjoint
for `B_W(x, y) = [z^w] W x y` is `M_{1/W} T† M_W`.  For `P = M_{1/u} L M_{𝓗 u}` and
`W = 𝓗 u u'`, `adjoint_cycProj` shows that it is `P' = M_{1/u'} L' M_{𝓗 u'}` when `L† = L'`:
the projection of the opposite reading, with the turned signal `u'`.
`dag_eq_of_selection` gives `L† = L'` for the padded inverse `L'` of the reflected, swapped
selections.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries

variable {K : Type*} [Field K] {p w : ℕ}

/-- **The adjoint of a strip projection for the pairing `[z^w] W x y` is the opposite
projection.** -/
theorem adjoint_cycProj {F : Type*} [Field F] (ι : K⟦X⟧ →+* F) (hX : ι X ≠ 0) (hw : w < p)
    {H u u' : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hu : constantCoeff u ≠ 0)
    (hu' : constantCoeff u' ≠ 0) {L L' : Matrix (Fin p) (Fin p) K⟦X⟧}
    (hLL' : dag (reflect p w hw)
        (fun i => Units.mk0 (ι X ^ carry w i) (pow_ne_zero _ hX)) (L.map ι) = L'.map ι) :
    (phaseMat p (H * (u * u'))⁻¹).map ι *
        dag (reflect p w hw) (fun i => Units.mk0 (ι X ^ carry w i) (pow_ne_zero _ hX))
          ((cycProj L H u).map ι) * (phaseMat p (H * (u * u'))).map ι =
      (cycProj L' H u').map ι := by
  have hW : constantCoeff (H * (u * u')) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero hH (mul_ne_zero hu hu')
  have e1 : (H * (u * u'))⁻¹ * (H * u) = u'⁻¹ := by
    have h1 : ((H * (u * u'))⁻¹ * (H * u)) * u' = 1 := by
      calc ((H * (u * u'))⁻¹ * (H * u)) * u' = (H * (u * u'))⁻¹ * (H * (u * u')) := by ring
        _ = 1 := PowerSeries.inv_mul_cancel _ hW
    calc (H * (u * u'))⁻¹ * (H * u) = (((H * (u * u'))⁻¹ * (H * u)) * u') * u'⁻¹ := by
          rw [mul_assoc, PowerSeries.mul_inv_cancel _ hu', mul_one]
      _ = u'⁻¹ := by rw [h1, one_mul]
  have e2 : u⁻¹ * (H * (u * u')) = H * u' := by
    calc u⁻¹ * (H * (u * u')) = (u⁻¹ * u) * (H * u') := by ring
      _ = H * u' := by rw [PowerSeries.inv_mul_cancel _ hu, one_mul]
  unfold cycProj
  have hmap : ∀ A B C : Matrix (Fin p) (Fin p) K⟦X⟧,
      (A * B * C).map ι = A.map ι * B.map ι * C.map ι := by
    intro A B C
    simp [Matrix.map_mul]
  rw [hmap, dag_mul, dag_mul, dag_phaseMat ι hX hw, dag_phaseMat ι hX hw, hLL']
  have m1 : (phaseMat p (H * (u * u'))⁻¹).map ι * (phaseMat p (H * u)).map ι =
      (phaseMat p ((H * (u * u'))⁻¹ * (H * u))).map ι := by
    rw [← Matrix.map_mul, ← phaseMat_mul]
  have m2 : (phaseMat p u⁻¹).map ι * (phaseMat p (H * (u * u'))).map ι =
      (phaseMat p (u⁻¹ * (H * (u * u')))).map ι := by
    rw [← Matrix.map_mul, ← phaseMat_mul]
  calc (phaseMat p (H * (u * u'))⁻¹).map ι * ((phaseMat p (H * u)).map ι *
          (L'.map ι * (phaseMat p u⁻¹).map ι)) * (phaseMat p (H * (u * u'))).map ι
      = ((phaseMat p (H * (u * u'))⁻¹).map ι * (phaseMat p (H * u)).map ι) * L'.map ι *
          ((phaseMat p u⁻¹).map ι * (phaseMat p (H * (u * u'))).map ι) := by
        simp only [Matrix.mul_assoc]
    _ = (phaseMat p ((H * (u * u'))⁻¹ * (H * u))).map ι * L'.map ι *
          (phaseMat p (u⁻¹ * (H * (u * u')))).map ι := by
        rw [m1, m2]
    _ = (phaseMat p u'⁻¹ * L' * phaseMat p (H * u')).map ι := by
        rw [e1, e2]
        simp only [Matrix.map_mul]

/-- The adjoint of a padded inverse is the padded inverse of the reflected, swapped selections
(uniqueness over `F`). -/
theorem dag_eq_of_selection {F : Type*} [Field F] (ι : K⟦X⟧ →+* F) (hX : ι X ≠ 0)
    (hw : w < p) {H : K⟦X⟧} {L L' : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p H) L C I)
    (hL' : IsPaddedInverse ((phaseMat p H).map ι) (L'.map ι)
      (I.map (reflect p w hw).toEmbedding) (C.map (reflect p w hw).toEmbedding)) :
    dag (reflect p w hw) (fun i => Units.mk0 (ι X ^ carry w i) (pow_ne_zero _ hX))
      (L.map ι) = L'.map ι := by
  have h1 := isPaddedInverse_dag (dag_phaseMat ι hX hw H) (isPaddedInverse_map ι hL)
  exact h1.unique hL'

end SkewRestorationClock.Domino
