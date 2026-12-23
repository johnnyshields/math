/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SortedPairings.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.PrivateReturn

/-!
# Sorted pairings of the proper rows and columns of a profile

Producer of the pairings `eH`, `heH`, `eH'`, `heH'` of the proper board in
`shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:private-return`):
the proper columns and the proper rows of a profile are sets of the same size, and the sorted
bijection between two finite sets of the same size is order preserving.  The reflected version is
the same statement for the images under `Fin.revPerm`.

* `exists_sorted_pairing`: two finsets of `Fin N` of equal cardinality admit a strictly monotone
  bijection.
* `Prof.exists_sorted_pairings`: the two pairings of a profile.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators

/-- **A sorted pairing**: finsets of `Fin N` of the same size admit a strictly monotone bijection. -/
theorem exists_sorted_pairing {N : ℕ} (C I : Finset (Fin N)) (h : C.card = I.card) :
    ∃ e : C ≃ I, ∀ c d : C, ((c : Fin N) : ℕ) < ((d : Fin N) : ℕ) →
      ((e c : Fin N) : ℕ) < ((e d : Fin N) : ℕ) := by
  let eC := C.orderIsoOfFin rfl
  let eI := I.orderIsoOfFin h.symm
  refine ⟨eC.symm.toEquiv.trans eI.toEquiv, fun c d hcd => ?_⟩
  have h1 : eC.symm c < eC.symm d := by
    rw [eC.symm.lt_iff_lt]
    exact hcd
  have h2 := eI.strictMono h1
  simpa using h2

/-- **The two sorted pairings of a profile**: proper columns to proper rows, and the reflected
proper rows to the reflected proper columns. -/
theorem exists_sorted_pairings {n : ℕ} (P : Profile n) :
    (∃ e : (Finset.univ.image (Prof.properCol P)) ≃ (Finset.univ.image (Prof.properRow P)),
      ∀ c d : (Finset.univ.image (Prof.properCol P)),
        ((c : Fin (Prof.span P + 1)) : ℕ) < (d : Fin (Prof.span P + 1)) →
          ((e c : Fin (Prof.span P + 1)) : ℕ) < ((e d : Fin (Prof.span P + 1)) : ℕ)) ∧
    (∃ e : (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding ≃
        (Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding,
      ∀ c d : (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span P + 1)) : ℕ) < (d : Fin (Prof.span P + 1)) →
          ((e c : Fin (Prof.span P + 1)) : ℕ) < ((e d : Fin (Prof.span P + 1)) : ℕ)) := by
  have hc : (Finset.univ.image (Prof.properCol P)).card = n := by
    rw [Finset.card_image_of_injective _ (Prof.properCol_injective P)]; simp
  have hr : (Finset.univ.image (Prof.properRow P)).card = n := by
    rw [Finset.card_image_of_injective _ (Prof.properRow_injective P)]; simp
  have h1 : (Finset.univ.image (Prof.properCol P)).card =
      (Finset.univ.image (Prof.properRow P)).card := hc.trans hr.symm
  have h2 : ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding).card =
      ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding).card := by
    rw [Finset.card_map, Finset.card_map, hc, hr]
  exact ⟨exists_sorted_pairing (N := Prof.span P + 1) _ _ h1,
    exists_sorted_pairing (N := Prof.span P + 1) _ _ h2⟩

end SkewRestorationClock.Grid
