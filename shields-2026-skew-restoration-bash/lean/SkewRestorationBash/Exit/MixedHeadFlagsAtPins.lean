/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedHeadFlagsUnique
import SkewRestorationBash.OrdinaryOneTailCapFlags
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The head flags of the mate at two live pins

`mixed_live_head_flags_two_pins` applies `mixed_head_flags_unique` to the caps and heads of two live
pins.  The heads are described as in `mixed_live_caps_at_pin`, by the beta diagrams `E σ`, `E' σ`
with the cap shape of the two mate caps, together with the dictionary between their closed flags and
the flags of the window components `U' σ`, `U'' σ`, which have the Schur function of the mark.  The
dictionary gives the area of each head as the cell count of its window component
(`mixed_closed_flags_area`), so the four areas agree.

Sorry-free.
-/

open scoped BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowSet colSet span)
open SkewCofactorIndependence (BetaDiagram)

/-- **The area of a head from the dictionary.**  If the closed flags `X, Y` (naturals) of a head are
the flags `betaX U`, `betaY U` of a connected diagram `U` of span `w`, then `Σ X - Σ Y` is the cell
count of `U`. -/
theorem mixed_closed_flags_area {w : ℕ} {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (X Y : Finset ℕ)
    (hXd : ∀ x : ℕ, x ∈ X ↔ (x : ℤ) ∈ betaX U) (hYd : ∀ y : ℕ, y ∈ Y ↔ (y : ℤ) ∈ betaY U) :
    (∑ x ∈ X, (x : ℤ)) - ∑ y ∈ Y, (y : ℤ) = (U.card : ℤ) := by
  classical
  let I := OneTailClosedFlags.ofSpan U hU hUw
  have hmem : ∀ (S : Finset (Fin (w + 1))) (k : ℕ), (k : ℤ) ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔
      ∃ i ∈ S, i.val = k := by
    intro S k
    constructor
    · intro h
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      exact ⟨i, hi, by exact_mod_cast e⟩
    · rintro ⟨i, hi, e⟩
      exact Finset.mem_image.mpr ⟨i, hi, by exact_mod_cast e⟩
  have hXI : X = I.rows.map Fin.valEmbedding := by
    ext x
    rw [hXd, ← I.row_labels, hmem, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, e⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, e⟩
  have hYI : Y = I.cols.map Fin.valEmbedding := by
    ext y
    rw [hYd, ← I.col_labels, hmem, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, e⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, e⟩
  have h := I.weight_eq_area hU
  unfold oneTailFlagWeight at h
  rw [hXI, hYI, Finset.sum_map, Finset.sum_map]
  exact h

/-- **The head flags of the mate agree at two live pins.** -/
theorem mixed_live_head_flags_two_pins {w r : ℕ} {W : Diagram} (hWc : IsConnectedSkew W)
    (Cc rc : Bool → Finset ℕ) (h0Cc : ∀ σ, 0 ∉ Cc σ)
    (E E' : Bool → BetaDiagram (r + 1)) (hEw : ∀ σ, span (E σ) = w)
    (hEw' : ∀ σ, span (E' σ) = w)
    (U U' : Bool → Diagram) (hU : ∀ σ, IsConnectedSkew (U σ)) (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hUw : ∀ σ, span (U σ) = w) (hUw' : ∀ σ, span (U' σ) = w)
    (hS : ∀ σ, cellSchur (U σ) = cellSchur W) (hS' : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hdX : ∀ (σ : Bool) (x : ℕ), x ∈ insert w (rowSet (E σ)) ↔ (x : ℤ) ∈ betaX (U σ))
    (hdY : ∀ (σ : Bool) (y : ℕ), y ∈ insert 0 (colSet (E σ)) ↔ (y : ℤ) ∈ betaY (U σ))
    (hdX' : ∀ (σ : Bool) (x : ℕ), x ∈ insert w (rowSet (E' σ)) ↔ (x : ℤ) ∈ betaX (U' σ))
    (hdY' : ∀ (σ : Bool) (y : ℕ), y ∈ insert 0 (colSet (E' σ)) ↔ (y : ℤ) ∈ betaY (U' σ))
    (hcaps : ∃ τ : Bool,
      (Cc τ = colSet (E τ) ∧ ∃ a ∈ insert w (rowSet (E τ)), a ∉ rc τ ∧
        rc τ = (insert w (rowSet (E τ))).erase a) ∧
      (∃ u, u ∉ colSet (E (!τ)) ∧ Cc (!τ) = insert u (colSet (E (!τ))) ∧
        rc (!τ) = insert w (rowSet (E (!τ)))))
    (hcaps' : ∃ τ : Bool,
      (Cc τ = colSet (E' τ) ∧ ∃ a ∈ insert w (rowSet (E' τ)), a ∉ rc τ ∧
        rc τ = (insert w (rowSet (E' τ))).erase a) ∧
      (∃ u, u ∉ colSet (E' (!τ)) ∧ Cc (!τ) = insert u (colSet (E' (!τ))) ∧
        rc (!τ) = insert w (rowSet (E' (!τ))))) :
    ∀ σ, rowSet (E σ) = rowSet (E' σ) ∧ colSet (E σ) = colSet (E' σ) := by
  classical
  have hw0 : ∀ (F : BetaDiagram (r + 1)), span F = w → w ∉ rowSet F := by
    intro F hF h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt := SkewCoframeRigidity.Coframe.rowPos_lt_span F j
    rw [hF, hj] at hlt
    exact (lt_irrefl _) hlt
  have h00 : ∀ (F : BetaDiagram (r + 1)), 0 ∉ colSet F := by
    intro F h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have := SkewCoframeRigidity.Coframe.colPos_pos F j
    omega
  have hcX : ∀ (F : BetaDiagram (r + 1)), span F = w → (insert w (rowSet F)).card = r + 1 := by
    intro F hF
    rw [Finset.card_insert_of_notMem (hw0 F hF), SkewCoframeRigidity.Coframe.card_rowSet]
  have hcY : ∀ (F : BetaDiagram (r + 1)), (insert 0 (colSet F)).card = r + 1 := by
    intro F
    rw [Finset.card_insert_of_notMem (h00 F), SkewCoframeRigidity.Coframe.card_colSet]
  have harea : ∀ σ, (∑ x ∈ insert w (rowSet (E σ)), (x : ℤ)) - ∑ y ∈ insert 0 (colSet (E σ)), (y : ℤ)
      = (∑ x ∈ insert w (rowSet (E' σ)), (x : ℤ)) - ∑ y ∈ insert 0 (colSet (E' σ)), (y : ℤ) := by
    intro σ
    rw [mixed_closed_flags_area (hU σ) (hUw σ) _ _ (hdX σ) (hdY σ),
      mixed_closed_flags_area (hU' σ) (hUw' σ) _ _ (hdX' σ) (hdY' σ),
      card_eq_of_cellSchur_eq (hU σ) (hU' σ) ((hS σ).trans (hS' σ).symm)]
  have key := mixed_head_flags_unique (r := r) Cc rc (fun σ => insert w (rowSet (E σ)))
    (fun σ => insert 0 (colSet (E σ))) (fun σ => insert w (rowSet (E' σ)))
    (fun σ => insert 0 (colSet (E' σ))) (fun σ => hcX _ (hEw σ)) (fun σ => hcY _)
    (fun σ => hcX _ (hEw' σ)) (fun σ => hcY _) (fun σ => Finset.mem_insert_self _ _)
    (fun σ => Finset.mem_insert_self _ _) harea ?_ ?_
  · intro σ
    obtain ⟨hx, hy⟩ := key σ
    refine ⟨?_, ?_⟩
    · have := congrArg (fun S => S.erase w) hx
      simpa [Finset.erase_insert (hw0 _ (hEw σ)), Finset.erase_insert (hw0 _ (hEw' σ))] using this
    · have := congrArg (fun S => S.erase 0) hy
      simpa [Finset.erase_insert (h00 (E σ)), Finset.erase_insert (h00 (E' σ))] using this
  · obtain ⟨τ, ⟨hc1, a, haX, hanr, hr1⟩, ⟨u, huY, hc2, hr2⟩⟩ := hcaps
    refine ⟨τ, ⟨?_, a, haX, hanr, hr1⟩, ⟨u, ?_, ?_, hr2⟩⟩
    · simp only [Finset.erase_insert (h00 (E τ))]; exact hc1
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact h0Cc (!τ) (by rw [hc2, ← h]; exact Finset.mem_insert_self _ _)
      · exact huY h
    · simp only [Finset.erase_insert (h00 (E (!τ)))]; exact hc2
  · obtain ⟨τ, ⟨hc1, a, haX, hanr, hr1⟩, ⟨u, huY, hc2, hr2⟩⟩ := hcaps'
    refine ⟨τ, ⟨?_, a, haX, hanr, hr1⟩, ⟨u, ?_, ?_, hr2⟩⟩
    · simp only [Finset.erase_insert (h00 (E' τ))]; exact hc1
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact h0Cc (!τ) (by rw [hc2, ← h]; exact Finset.mem_insert_self _ _)
      · exact huY h
    · simp only [Finset.erase_insert (h00 (E' (!τ)))]; exact hc2

end SkewRestorationBash
