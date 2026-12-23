/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyInputs

/-!
# The turned input of a balanced board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`, `eq:free-first`): the matrices and the basis use only letters through
`w < S`.

The turned read of a padded inverse `L` on `C × I` is the padded inverse `antiT L` on
`I.map rev × C.map rev`.  `lowCoeffs_turned_of_bal` is `lowCoeffs_unitU_of_bal` for `antiT L`: if
the reversed selections are balanced at `p`, `w < p ≤ S`, the coefficients of `1 - (antiT L) H`
through `w` are free of `h_S`.  `lowCoeffs_turned_of_top` states the balance on the last `p`
positions: `C` and `I` have equally many elements among the positions `≥ m + 1 - p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Domino Matrix PowerSeries Finset

/-- The positions of a reversed selection below `p` correspond to the selection's positions among
the last `p`. -/
theorem card_below_rev {m : ℕ} (C : Finset (Fin (m + 1))) (p : ℕ) :
    (below (valSet (C.map Fin.revPerm.toEmbedding)) p).card =
      (C.filter fun c : Fin (m + 1) => m + 1 ≤ (c : ℕ) + p).card := by
  symm
  refine Finset.card_nbij (fun c => m - (c : ℕ)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    have hcm := c.2
    rw [Finset.mem_coe]
    simp only [below, Finset.mem_filter, valSet, Finset.mem_image, Finset.mem_map]
    refine ⟨⟨Fin.rev c, ⟨c, hc.1, rfl⟩, ?_⟩, by omega⟩
    simp [Fin.val_rev]
  · intro a _ b _ hab
    have ha' := a.2
    have hb' := b.2
    apply Fin.ext
    simp only at hab
    omega
  · intro x hx
    rw [Finset.mem_coe] at hx
    simp only [below, Finset.mem_filter, valSet, Finset.mem_image, Finset.mem_map] at hx
    obtain ⟨⟨a, ⟨c, hc, hca⟩, hax⟩, hxp⟩ := hx
    have hcm := c.2
    have h1 : (a : ℕ) = m - c := by
      rw [← hca]
      simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hc, by omega⟩
    · change m - (c : ℕ) = x
      omega

/-- **`lowCoeffs_unitU_of_bal` for the turned read.** -/
theorem lowCoeffs_turned_of_bal {S : ℕ+} {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hlast : Fin.last m ∉ I) {p w : ℕ}
    (hp0 : 0 < p) (hp : p ≤ m + 1)
    (hbal : Bal (valSet (C.map Fin.revPerm.toEmbedding)) (valSet (I.map Fin.revPerm.toEmbedding)) p)
    (hpS : p ≤ (S : ℕ)) (hw : w < p) : LowCoeffs S w (unitU m (antiT L) jtSeries) := by
  have hinv : IsPaddedInverse (mulMat m jtSeries) (antiT L) (I.map Fin.revPerm.toEmbedding)
      (C.map Fin.revPerm.toEmbedding) := by
    have := hL.antiT
    rw [← toep_eq_mulMat_gen, antiT_toep, toep_eq_mulMat_gen] at this
    exact this
  have h0 : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    intro hm
    obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
    apply hlast
    have : a = Fin.last m := by
      have h1 : Fin.rev a = 0 := hav
      calc a = Fin.rev (Fin.rev a) := (Fin.rev_rev a).symm
        _ = Fin.rev 0 := by rw [h1]
        _ = Fin.last m := Fin.rev_zero m
    rwa [this] at ha
  exact lowCoeffs_unitU_of_bal hinv h0 hp0 hp hbal hpS hw

/-- **The turned input from a balance on the last `p` positions.** -/
theorem lowCoeffs_turned_of_top {S : ℕ+} {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hlast : Fin.last m ∉ I) {p w : ℕ}
    (hp0 : 0 < p) (hp : p ≤ m + 1)
    (hbal : (C.filter fun c : Fin (m + 1) => m + 1 ≤ (c : ℕ) + p).card =
      (I.filter fun c : Fin (m + 1) => m + 1 ≤ (c : ℕ) + p).card)
    (hpS : p ≤ (S : ℕ)) (hw : w < p) : LowCoeffs S w (unitU m (antiT L) jtSeries) :=
  lowCoeffs_turned_of_bal hL hlast hp0 hp
    (by unfold Bal; rw [card_below_rev, card_below_rev]; exact hbal) hpS hw

end SkewRestorationClock.Cell
