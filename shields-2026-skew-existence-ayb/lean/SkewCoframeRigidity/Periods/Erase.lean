/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Erase.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.StrictRows

/-!
# Erasing common flags from a diagram

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`sc:componentwise-erasure`, the first sentence): erasing a set `J` of positions common to the
row and column flag lists of a normalized connected diagram, away from the two caps, leaves a
normalized connected diagram of the same span and occupied weight whose boundary heights are
unchanged.

One common flag at a time: the row and the column carrying the label `j` are deleted.  The
column index is below the row index, because the column is below its own row and rows decrease.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe

/-- The row flags `X_D` as labels. -/
def rowFlags {m : ℕ} (D : BetaDiagram m) : Finset ℤ := Finset.univ.image D.row

/-- The column flags `Y_D` as labels. -/
def colFlags {m : ℕ} (D : BetaDiagram m) : Finset ℤ := Finset.univ.image D.col

/-- The boundary height at `k`: `#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}`. -/
def boundaryHeight {m : ℕ} (D : BetaDiagram m) (k : ℤ) : ℤ :=
  ((Finset.univ.filter fun j => D.col j ≤ k).card : ℤ) -
    ((Finset.univ.filter fun i => D.row i ≤ k).card : ℤ)

section One

variable {n : ℕ}

/-- Delete the row `ri` and the column `ci`, which carry the same label. -/
def eraseOne (D : BetaDiagram (n + 1)) (ri ci : Fin (n + 1)) (hci : ci < ri)
    (hrc : D.row ri = D.col ci) : BetaDiagram n where
  row := D.row ∘ ri.succAbove
  col := D.col ∘ ci.succAbove
  row_strictAnti := D.row_strictAnti.comp_strictMono ri.strictMono_succAbove
  col_strictAnti := D.col_strictAnti.comp_strictMono ci.strictMono_succAbove
  row_nonempty := fun i => by
    simp only [Function.comp_apply]
    by_cases h1 : (i : Fin n).castSucc < ci
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_trans h1 hci), Fin.succAbove_of_castSucc_lt _ _ h1]
      exact D.row_nonempty _
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h1)]
      by_cases h2 : (i : Fin n).castSucc < ri
      · rw [Fin.succAbove_of_castSucc_lt _ _ h2]
        exact lt_trans (D.col_strictAnti Fin.castSucc_lt_succ) (D.row_nonempty _)
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h2)]
        exact D.row_nonempty _

variable (D : BetaDiagram (n + 1)) (ri ci : Fin (n + 1)) (hci : ci < ri) (hrc : D.row ri = D.col ci)

theorem eraseOne_row_apply (i : Fin n) : (eraseOne D ri ci hci hrc).row i = D.row (ri.succAbove i) :=
  rfl

theorem eraseOne_col_apply (i : Fin n) : (eraseOne D ri ci hci hrc).col i = D.col (ci.succAbove i) :=
  rfl

theorem rowFlags_eraseOne :
    rowFlags (eraseOne D ri ci hci hrc) = rowFlags D \ {D.row ri} := by
  ext x
  simp only [rowFlags, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_singleton, eraseOne_row_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => ri.succAbove_ne i (D.row_strictAnti.injective h)⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    have : i ≠ ri := fun h' => h (h' ▸ rfl)
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq this
    exact ⟨i', rfl⟩

theorem colFlags_eraseOne :
    colFlags (eraseOne D ri ci hci hrc) = colFlags D \ {D.col ci} := by
  ext x
  simp only [colFlags, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_singleton, eraseOne_col_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => ci.succAbove_ne i (D.col_strictAnti.injective h)⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    have : i ≠ ci := fun h' => h (h' ▸ rfl)
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq this
    exact ⟨i', rfl⟩

theorem occupiedWeight_eraseOne : occupiedWeight (eraseOne D ri ci hci hrc) = occupiedWeight D := by
  unfold occupiedWeight
  have h1 := Fin.sum_univ_succAbove D.row ri
  have h2 := Fin.sum_univ_succAbove D.col ci
  simp only [eraseOne_row_apply, eraseOne_col_apply]
  rw [h1, h2, hrc]
  ring

theorem card_filter_succAbove {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P] (a : Fin (m + 1)) :
    (Finset.univ.filter P).card =
      (if P a then 1 else 0) + (Finset.univ.filter fun i : Fin m => P (a.succAbove i)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ a]

theorem boundaryHeight_eraseOne (k : ℤ) :
    boundaryHeight (eraseOne D ri ci hci hrc) k = boundaryHeight D k := by
  unfold boundaryHeight
  have e1 := card_filter_succAbove (fun j => D.col j ≤ k) ci
  have e2 := card_filter_succAbove (fun j => D.row j ≤ k) ri
  have hite : (if D.row ri ≤ k then 1 else 0 : ℕ) = (if D.col ci ≤ k then 1 else 0) := by
    rw [hrc]
  show ((Finset.univ.filter fun j : Fin n => D.col (ci.succAbove j) ≤ k).card : ℤ) -
      ((Finset.univ.filter fun i : Fin n => D.row (ri.succAbove i) ≤ k).card : ℤ) = _
  omega

theorem succAbove_val (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, Fin.val_succ]
  split_ifs <;> simp

theorem connected_eraseOne (hD : D.Connected) (hn : 0 < n) :
    (eraseOne D ri ci hci hrc).Connected := by
  refine ⟨hn, fun i hi => ?_⟩
  have hcon : ∀ a b : Fin (n + 1), a.val + 1 = b.val → D.col a ≤ D.row b := by
    intro a b hab
    have := hD.2 a (by omega)
    have e : (⟨a.val + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext hab
    rwa [e] at this
  have hdiag : ∀ a : Fin (n + 1), D.col a ≤ D.row a := fun a => (D.row_nonempty a).le
  show D.col (ci.succAbove i) ≤ D.row (ri.succAbove ⟨i.val + 1, hi⟩)
  have h1 := succAbove_val ci i
  have h2 := succAbove_val ri ⟨i.val + 1, hi⟩
  have h3 := Fin.lt_def.1 hci
  simp only at h2
  by_cases hb : (ri.succAbove ⟨i.val + 1, hi⟩).val = (ci.succAbove i).val + 1
  · exact hcon _ _ hb.symm
  · have : ri.succAbove ⟨i.val + 1, hi⟩ = ci.succAbove i := by
      apply Fin.ext
      split_ifs at h1 h2 <;> omega
    rw [this]
    exact hdiag _

end One

section Top

variable {m : ℕ} (D : BetaDiagram (m + 2)) (ri ci : Fin (m + 2)) (hci : ci < ri)
  (hrc : D.row ri = D.col ci)

theorem col_last_eraseOne (hN : D.col (Fin.last (m + 1)) = 0) :
    (eraseOne D ri ci hci hrc).col (Fin.last m) = 0 := by
  show D.col (ci.succAbove (Fin.last m)) = 0
  have : ci ≤ (Fin.last m).castSucc := by
    rw [Fin.le_def]
    have := Fin.lt_def.1 hci
    have := ri.isLt
    simp only [Fin.coe_castSucc, Fin.val_last]
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ this, Fin.succ_last]
  exact hN

theorem row_zero_eraseOne (h : 0 < ri) : (eraseOne D ri ci hci hrc).row 0 = D.row 0 := by
  show D.row (ri.succAbove 0) = D.row 0
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h)]
  rfl

end Top



/-- Erasing a set `J` of labels common to the row and column flags of a normalized connected
diagram, with `J` avoiding the top row, gives a normalized connected diagram with the flags
`X ∖ J`, `Y ∖ J`, the same top row (span), the same occupied weight and the same boundary heights.

**Differs from the paper's route.**  The paper reads the board off its unchanged heights, flag
counts and caps.  Here one common flag is deleted at a time (its row and column indices are
ordered, so the remaining lists are again a diagram), and the properties are carried through the
induction on `|J|`. -/
theorem exists_erase {J : Finset ℤ} : ∀ (n : ℕ) (D : BetaDiagram (n + 1)), D.Connected →
    D.col (Fin.last n) = 0 → J ⊆ rowFlags D → J ⊆ colFlags D → D.row 0 ∉ J →
    ∃ (m : ℕ) (D' : BetaDiagram (m + 1)), rowFlags D' = rowFlags D \ J ∧
      colFlags D' = colFlags D \ J ∧ D'.Connected ∧ D'.col (Fin.last m) = 0 ∧
      D'.row 0 = D.row 0 ∧ occupiedWeight D' = occupiedWeight D ∧
      ∀ k, boundaryHeight D' k = boundaryHeight D k := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro n D hC hN _ _ _
    exact ⟨n, D, by simp, by simp, hC, hN, rfl, rfl, fun _ => rfl⟩
  | insert j J' hj ih =>
    intro n D hC hN hJr hJc hJ0
    have hjr : j ∈ rowFlags D := hJr (Finset.mem_insert_self _ _)
    have hjc : j ∈ colFlags D := hJc (Finset.mem_insert_self _ _)
    obtain ⟨ri, hri⟩ := Finset.mem_image.1 hjr |>.imp fun _ h => h.2
    obtain ⟨ci, hci⟩ := Finset.mem_image.1 hjc |>.imp fun _ h => h.2
    have hrc : D.row ri = D.col ci := hri.trans hci.symm
    have hrne : ri ≠ 0 := by
      rintro rfl
      exact hJ0 (Finset.mem_insert.2 (Or.inl hri))
    have hcr : ci < ri := by
      by_contra hnot
      have hle : ri ≤ ci := not_lt.1 hnot
      have h1 : D.col ci < D.row ci := D.row_nonempty ci
      have h2 : D.row ci ≤ D.row ri := D.row_strictAnti.antitone hle
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero =>
        exfalso
        exact hrne (Fin.ext (by have := ri.isLt; simp only [Fin.val_zero]; omega))
      | succ m => exact ⟨m, rfl⟩
    have hri0 : 0 < ri := Fin.pos_iff_ne_zero.2 hrne
    set D1 := eraseOne D ri ci hcr hrc with hD1
    have hrow1 : rowFlags D1 = rowFlags D \ {j} := by
      rw [hD1, rowFlags_eraseOne, hri]
    have hcol1 : colFlags D1 = colFlags D \ {j} := by
      rw [hD1, colFlags_eraseOne, hci]
    have hC1 : D1.Connected := connected_eraseOne D ri ci hcr hrc hC (by omega)
    have hN1 : D1.col (Fin.last m) = 0 := col_last_eraseOne D ri ci hcr hrc hN
    have h01 : D1.row 0 = D.row 0 := row_zero_eraseOne D ri ci hcr hrc hri0
    have hsub : ∀ x ∈ J', x ≠ j := fun x hx h => hj (h ▸ hx)
    obtain ⟨m', D', hr', hc', hC', hN', h0', hw', hh'⟩ := ih m D1 hC1 hN1
      (by
        intro x hx
        rw [hrow1]
        exact Finset.mem_sdiff.2 ⟨hJr (Finset.mem_insert_of_mem hx), by simpa using hsub x hx⟩)
      (by
        intro x hx
        rw [hcol1]
        exact Finset.mem_sdiff.2 ⟨hJc (Finset.mem_insert_of_mem hx), by simpa using hsub x hx⟩)
      (by
        rw [h01]
        intro h
        exact hJ0 (Finset.mem_insert_of_mem h))
    refine ⟨m', D', ?_, ?_, hC', hN', ?_, ?_, ?_⟩
    · rw [hr', hrow1]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [hc', hcol1]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [h0', h01]
    · rw [hw', hD1, occupiedWeight_eraseOne]
    · intro k
      rw [hh' k, hD1, boundaryHeight_eraseOne]

end SkewCoframeRigidity.Periods
