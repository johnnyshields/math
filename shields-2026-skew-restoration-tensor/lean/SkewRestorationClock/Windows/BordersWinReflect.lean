/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinReflect.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersMates

/-!
# Reflection of the Toeplitz minors

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the half-turn reflects the rows and columns of the Jacobi–Trudi boards.

`toep (N - c) (N - r) = toep r c` for `c, r ≤ N`, and so the sorted minor with the reflected and
exchanged sets is the minor itself:
`bd toep (T.image (N - ·)) (S.image (N - ·)) = bd toep S T` for `S, T ⊆ [0, N]`
(`bd_toep_reflect`): the matrix is transposed and both its rows and its columns are reversed.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing Finset

theorem toep_reflect {N c r : ℕ} (hc : c ≤ N) (hr : r ≤ N) : toep (N - c) (N - r) = toep r c := by
  unfold toep
  congr 1
  push_cast [Nat.cast_sub hc, Nat.cast_sub hr]
  ring

theorem card_image_reflect {N : ℕ} (T : Finset ℕ) (hT : ∀ x ∈ T, x ≤ N) :
    (T.image (fun x => N - x)).card = T.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have := hT x hx
  have := hT y hy
  have hxy' : N - x = N - y := hxy
  omega

theorem orderEmbOfFin_reflect {N k : ℕ} (T : Finset ℕ) (hT : ∀ x ∈ T, x ≤ N) (hk : T.card = k)
    (hk' : (T.image (fun x => N - x)).card = k) (i : Fin k) :
    (T.image (fun x => N - x)).orderEmbOfFin hk' i = N - T.orderEmbOfFin hk i.rev := by
  have := Finset.orderEmbOfFin_unique (s := T.image (fun x => N - x)) hk'
    (f := fun i : Fin k => N - T.orderEmbOfFin hk i.rev) (fun i => ?_) (fun i j hij => ?_)
  · exact (congrFun this i).symm
  · refine Finset.mem_image.2 ⟨_, Finset.orderEmbOfFin_mem T hk _, rfl⟩
  · have h1 := (T.orderEmbOfFin hk).strictMono (Fin.rev_lt_rev.2 hij)
    have h2 := hT _ (Finset.orderEmbOfFin_mem T hk i.rev)
    have h3 := hT _ (Finset.orderEmbOfFin_mem T hk j.rev)
    simp only
    omega

/-- **Reflection of the sorted Toeplitz minor.** -/
theorem bd_toep_reflect {N : ℕ} (S T : Finset ℕ) (hS : ∀ x ∈ S, x ≤ N) (hT : ∀ x ∈ T, x ≤ N) :
    bd toep (T.image (fun x => N - x)) (S.image (fun x => N - x)) = bd toep S T := by
  have cS := card_image_reflect (N := N) S hS
  have cT := card_image_reflect (N := N) T hT
  by_cases hc : S.card = T.card
  · have h' : (T.image (fun x => N - x)).card = (S.image (fun x => N - x)).card := by
      rw [cS, cT, hc]
    rw [bd_eq_det toep (n := S.card) (by rw [cT, hc]) (by rw [cS]),
      bd_eq_det toep (n := S.card) rfl hc.symm]
    have hkT : T.card = S.card := hc.symm
    have e : (Matrix.of fun (i j : Fin S.card) =>
        toep ((T.image (fun x => N - x)).orderEmbOfFin (by rw [cT, hc]) i)
          ((S.image (fun x => N - x)).orderEmbOfFin (by rw [cS]) j)) =
        (Matrix.of fun (i j : Fin S.card) =>
          toep (S.orderEmbOfFin rfl i) (T.orderEmbOfFin hc.symm j)).transpose.submatrix
          Fin.revPerm Fin.revPerm := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply]
      rw [orderEmbOfFin_reflect T hT hkT (by rw [cT, hc]) i,
        orderEmbOfFin_reflect S hS rfl (by rw [cS]) j]
      exact toep_reflect (hT _ (Finset.orderEmbOfFin_mem T hkT _))
        (hS _ (Finset.orderEmbOfFin_mem S rfl _))
    rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  · have h' : ¬ (T.image (fun x => N - x)).card = (S.image (fun x => N - x)).card := by
      rw [cS, cT]; exact fun h => hc h.symm
    unfold bd
    rw [dif_neg hc, dif_neg h']

end SkewRestorationClock.Windows
