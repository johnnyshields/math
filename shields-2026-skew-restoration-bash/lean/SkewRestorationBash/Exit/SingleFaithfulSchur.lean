/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.DiagramSchur
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# The whole of a list board is the Schur function of its diagram

The whole of a board of complete lists `(X, Y)` is the determinant of `(h_{x - y})` over the sorted
lists.  For the flag lists of a profile `P` this is the Jacobi--Trudi determinant of the profile, so
the whole of a connected diagram is its Schur function, which is irreducible.
-/

namespace SkewRestorationBash

namespace Faithful

open CornerGluing

/-- The whole of a board of complete lists of size `m` over `Λ = ℚ[h_1, h_2, …]`: the determinant of
`(h_{x-y})` over the sorted lists. -/
noncomputable def wholeL {m : ℕ} (X Y : Finset ℤ) (hX : X.card = m) (hY : Y.card = m) : Lambda :=
  (PeriodBand.rawMatrix hh (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)).det

private theorem orderEmb_image_of_strictAnti {m : ℕ} (f : Fin m → ℤ) (hf : StrictAnti f)
    (hc : (Finset.univ.image f).card = m) :
    ⇑((Finset.univ.image f).orderEmbOfFin hc) = fun i => f (Fin.rev i) := by
  symm
  apply Finset.orderEmbOfFin_unique hc
  · intro i
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro i i' h
    exact hf (Fin.rev_lt_rev.mpr h)

/-- The whole of the flag lists of a profile is its Jacobi--Trudi determinant. -/
theorem wholeL_profile {n : ℕ} (P : Profile n) (hX : (Finset.univ.image P.xi).card = n + 1)
    (hY : (Finset.univ.image P.zeta).card = n + 1) :
    wholeL (Finset.univ.image P.xi) (Finset.univ.image P.zeta) hX hY = P.schur := by
  have e1 := orderEmb_image_of_strictAnti P.xi P.xi_strictAnti hX
  have e2 := orderEmb_image_of_strictAnti P.zeta P.zeta_strictAnti hY
  unfold wholeL Profile.schur
  have : PeriodBand.rawMatrix hh ((Finset.univ.image P.xi).orderEmbOfFin hX)
      ((Finset.univ.image P.zeta).orderEmbOfFin hY) =
      (Matrix.of fun i j : Fin (n + 1) => hh (P.xi i - P.zeta j)).submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [PeriodBand.rawMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    rw [e1, e2]
  rw [this]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm _

/-- The whole of the flag lists of a connected diagram's profile is irreducible. -/
theorem irreducible_wholeL {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (h : D = translate v P.cells) (hX : (Finset.univ.image P.xi).card = n + 1)
    (hY : (Finset.univ.image P.zeta).card = n + 1) :
    Irreducible (wholeL (Finset.univ.image P.xi) (Finset.univ.image P.zeta) hX hY) := by
  rw [wholeL_profile P hX hY, ← cellSchur_eq_profile hD P v h]
  exact irreducible_cellSchur hD

end Faithful

end SkewRestorationBash
