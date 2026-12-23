/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PaddedMinor.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.PrefixKernel
import SkewRestorationClock.Ribbon.SortedPairing

/-!
# The sorted minor of a padded inverse's selection is nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`: the selected square of `M_𝓗` is invertible).

For a padded inverse `L` of `M_𝓗` with selection `(C, I)`, the sorted minor `bd toep` of the position
sets of `I` (rows) and `C` (columns) is nonzero (`bd_ne_zero_of_padded`): it is a signed
determinant of the invertible selected square.  With `bd_below_ne_zero` this gives the nonzero
prefix minors needed for `hker_of_prefix` at any balanced cut of any board, including the
reversed selection of a turned board.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- The position set of a selection. -/
def valSet {m : ℕ} (S : Finset (Fin (m + 1))) : Finset ℕ := S.image fun x : Fin (m + 1) => (x : ℕ)

theorem mem_valSet {m : ℕ} (S : Finset (Fin (m + 1))) (c : ℕ) :
    c ∈ valSet S ↔ c ∈ posSet S := by
  unfold valSet posSet
  simp only [Finset.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨⟨c, h⟩, hx, rfl⟩

theorem card_valSet {m : ℕ} (S : Finset (Fin (m + 1))) : (valSet S).card = S.card :=
  Finset.card_image_of_injective _ (fun x y h => Fin.ext h)

/-- **The sorted minor of the selection of a padded inverse is nonzero.** -/
theorem bd_ne_zero_of_padded {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    bd toep (valSet I) (valSet C) ≠ 0 := by
  classical
  have hcard : Fintype.card C = Fintype.card I := by
    simp [padded_card_eq hL]
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  obtain ⟨σ, hσ⟩ := bd_eq_sign_mul_det toep (valSet I) (valSet C)
    (fun c : C => ((e c : I) : Fin (m + 1)).val) (fun c : C => ((c : Fin (m + 1)) : ℕ))
    (fun a b h => e.injective (Subtype.ext (Fin.ext h))) (fun a b h => Subtype.ext (Fin.ext h))
    (fun c => by rw [mem_valSet]; exact ⟨((e c : I) : Fin (m + 1)).2, (e c).2⟩)
    (fun c => by rw [mem_valSet]; exact ⟨(c : Fin (m + 1)).2, c.2⟩)
    (by rw [card_valSet, ← padded_card_eq hL, Fintype.card_coe])
    (by rw [card_valSet, Fintype.card_coe])
  intro h0
  rw [hσ] at h0
  have hdet := det_square_ne_zero hL e
  have hmap : (squareOf (mulMat m jtSeries) e) =
      (algebraMap Lambda LambdaField).mapMatrix
        (Matrix.of fun (i j : C) => toep (((e i : I) : Fin (m + 1)) : ℕ) ((j : Fin (m + 1)) : ℕ)) := by
    ext i j
    simp only [squareOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, mulMat_jt_apply,
      toep]
  have hdm : algebraMap Lambda LambdaField
      (Matrix.of fun (i j : C) => toep (((e i : I) : Fin (m + 1)) : ℕ) ((j : Fin (m + 1)) : ℕ)).det
      = (squareOf (mulMat m jtSeries) e).det := by
    rw [hmap, RingHom.map_det]
  have h1 := congrArg (algebraMap Lambda LambdaField) h0
  rw [map_mul, hdm, map_zero] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · have hσ0 : ((σ : ℤ) : Lambda) ≠ 0 := by exact_mod_cast σ.ne_zero
    have : ((σ : ℤ) : Lambda) = 0 :=
      (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
    exact hσ0 this
  · exact hdet h

end SkewRestorationClock.Grid
