/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLegalityHeights
import SkewRestorationBash.Exit.AsymHeightCap
import SkewRibbonPeriod.Aligned.Lift.Lists

/-!
# The connected diagram of the extended board

The board of a connected head \(Z'\) with one row \(s'\) and one column \(t'\) added, whose prefix
charge is at least one below the top, is the pair of beta lists of a connected diagram of the same
span.

The paper (`rs:spanning-zero`): "Put \(X_U=X_{Z'}\cup\{s'\}\), \(Y_U=Y_{Z'}\cup\{t'\}\) with the
same true extremes. [...] Hence \(U\) is connected in both tail orders."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewGluing
open SkewRibbonPeriod (betaX betaY)

section Extended

variable {n : ℕ}

/-- The row positions of a board are positive. -/
theorem Xpos_pos (U : BetaDiagram (n + 1)) {x : ℤ} (hx : x ∈ Xpos U) : 0 < x := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 := U.col_strictAnti.antitone (Fin.le_last i)
  have h2 := U.row_nonempty i
  omega

/-- Adding a row subtracts its contribution from the prefix charge. -/
theorem height_row_insert (X Y : Finset ℤ) {u : ℤ} (hu : u ∉ X) (k : ℤ) :
    SkewRibbonPeriod.height (insert u X) Y k =
      SkewRibbonPeriod.height X Y k - (if u ≤ k then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [Finset.filter_insert]
  by_cases h : u ≤ k
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [hu]), ite_eq_left h]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right h]; ring

/-- **The extended board is the pair of beta lists of a connected diagram.** -/
theorem exists_extended_diagram (U : BetaDiagram (n + 1)) {w : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) {sx tx : ℕ}
    (hsx : (sx : ℤ) ∉ Xpos U) (htx : (tx : ℤ) ∉ Ypos U) (hs0 : 0 < sx) (hsw : sx < w)
    (hlegal : ∀ k : ℕ, k < w → 1 ≤ heightU U k + (if tx ≤ k then 1 else 0) -
      (if sx ≤ k then 1 else 0)) :
    ∃ V : Diagram, IsConnectedSkew V ∧ span V = w ∧
      betaX V = insert (sx : ℤ) (Xpos U) ∧ betaY V = insert (tx : ℤ) (Ypos U) := by
  classical
  have hXc : (insert (sx : ℤ) (Xpos U)).card = (n + 1) + 1 := by
    rw [Finset.card_insert_of_notMem hsx, card_Xpos]
  have hYc : (insert (tx : ℤ) (Ypos U)).card = (n + 1) + 1 := by
    rw [Finset.card_insert_of_notMem htx, card_Ypos]
  obtain ⟨P, hPX, hPY, hP0⟩ := SkewRibbonPeriod.exists_profile_of_height (n := n + 1)
    (X := insert (sx : ℤ) (Xpos U)) (Y := insert (tx : ℤ) (Ypos U)) hXc hYc
    (Finset.mem_insert_of_mem (zero_mem_Ypos U))
    (by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; positivity
      · exact (mem_Ypos_le U h).1)
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact_mod_cast hs0
      · exact Xpos_pos U h)
    (R := (w : ℤ)) (Finset.mem_insert_of_mem (by rw [hw]; exact top_mem_Xpos U))
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact_mod_cast hsw.le
      · rw [hw]; exact (mem_Xpos_le U h).2)
    (by
      intro j hj0 hjw
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      have hk : k < w := by exact_mod_cast hjw
      rw [height_row_insert _ _ hsx, height_col_insert _ _ htx, ← heightU_eq]
      have e1 : ((sx : ℤ) ≤ (k : ℤ)) ↔ sx ≤ k := by exact_mod_cast Iff.rfl
      have e2 : ((tx : ℤ) ≤ (k : ℤ)) ↔ tx ≤ k := by exact_mod_cast Iff.rfl
      have := hlegal k hk
      by_cases h1 : sx ≤ k <;> by_cases h2 : tx ≤ k <;> simp [h1, h2, e1, e2] at this ⊢ <;> omega)
  refine ⟨P.cells, Profile.isConnectedSkew_cells P, ?_, ?_, ?_⟩
  · have := Profile.span_cells P
    rw [hP0] at this
    exact_mod_cast this
  · rw [SkewRibbonPeriod.betaX_cells, hPX]
  · rw [SkewRibbonPeriod.betaY_cells, hPY]

end Extended

end SkewRestorationBash
