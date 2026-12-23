-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/HeightsBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/HeightsBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/HeightsBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Feasible
import SkewJacobiNegative.RestorationGeometry
import SkewJacobiNegative.FirstVariations

/-!
# The height data of a connected normalized beta diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, the standing hypothesis that `V` is a connected zero-free diagram of span `m`).

A connected beta diagram whose last column beta is `0` has row set `X ⊆ [1, m]` with `m` its
first row beta, column set `Y ⊆ [0, m]`, and `#{y ∈ Y : y ≥ x} + 1 ≤ #{i ∈ X : i ≥ x}` for
`1 ≤ x ≤ m`: each column at least `x` is followed by a row at least `x` by adjacent overlap.
This is `Heights`; zero-freeness is `Disjoint X Y`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewJacobiNegative

namespace Contacts

theorem heights_of_connected {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (h0 : D.col (Fin.last n) = 0) : Heights D.rowSet D.colSet (D.row 0) := by
  classical
  have hrow := D.row_strictAnti
  have hcol := D.col_strictAnti
  have hlt := D.row_nonempty
  have hcl : ∀ j : Fin (n + 1), 0 ≤ D.col j := fun j => by
    have := hcol.antitone (Fin.le_last j)
    omega
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have := hrow.antitone (Fin.zero_le i)
    have := hlt i
    have := hcl i
    omega
  · intro y hy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have := hrow.antitone (Fin.zero_le j)
    have := hlt j
    have := hcl j
    omega
  · intro x hx1 hxm
    have cY : cnt D.colSet x = (univ.filter fun j : Fin (n + 1) => x ≤ D.col j).card := by
      unfold cnt BetaDiagram.colSet
      rw [Finset.filter_image, card_image_of_injective _ hcol.injective]
    have cX : cnt D.rowSet x = (univ.filter fun i : Fin (n + 1) => x ≤ D.row i).card := by
      unfold cnt BetaDiagram.rowSet
      rw [Finset.filter_image, card_image_of_injective _ hrow.injective]
    rw [cY, cX]
    have hmem0 : (0 : Fin (n + 1)) ∈ univ.filter fun i : Fin (n + 1) => x ≤ D.row i := by
      simp [hxm]
    have hsub : (univ.filter fun j : Fin (n + 1) => x ≤ D.col j).card ≤
        ((univ.filter fun i : Fin (n + 1) => x ≤ D.row i).erase 0).card := by
      refine card_le_card_of_injOn (fun j => if hj : j.val + 1 < n + 1 then
        (⟨j.val + 1, hj⟩ : Fin (n + 1)) else 0) ?_ ?_
      · intro j hj
        have hxj : x ≤ D.col j := by simpa using hj
        have hjn : j.val + 1 < n + 1 := by
          by_contra hh
          have : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
          rw [this, h0] at hxj
          omega
        simp only [hjn, dif_pos]
        have hover := hD.2 ⟨j.val, by omega⟩ (by simpa using hjn)
        simp only [coe_erase, Set.mem_diff, mem_coe, mem_filter, mem_univ, true_and,
          Set.mem_singleton_iff]
        refine ⟨le_trans hxj hover, fun h => ?_⟩
        have := congrArg Fin.val h
        simp at this
      · intro a ha b hb hab
        have hna : a.val + 1 < n + 1 := by
          by_contra hh
          have hxa : x ≤ D.col a := by simpa using ha
          have : a = Fin.last n := Fin.ext (by have := a.isLt; simp; omega)
          rw [this, h0] at hxa
          omega
        have hnb : b.val + 1 < n + 1 := by
          by_contra hh
          have hxb : x ≤ D.col b := by simpa using hb
          have : b = Fin.last n := Fin.ext (by have := b.isLt; simp; omega)
          rw [this, h0] at hxb
          omega
        simp only [hna, hnb, dif_pos] at hab
        exact Fin.ext (by have := congrArg Fin.val hab; simpa using this)
    rw [card_erase_of_mem hmem0] at hsub
    have := card_pos.mpr ⟨0, hmem0⟩
    omega

theorem disjoint_of_zeroFree {n : ℕ} (D : BetaDiagram n) (hz : D.ZeroFree) :
    Disjoint D.rowSet D.colSet := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨j, -, hj⟩ := mem_image.mp hb
  exact hz i j hj.symm

end Contacts

end SkewRibbonPeriod
