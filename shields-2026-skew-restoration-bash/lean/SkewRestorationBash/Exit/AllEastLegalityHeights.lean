/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymReflect
import SkewRestorationBash.Exit.AsymHeightCap
import SkewRestorationBash.Exit.MateFlagsRotate

/-!
# Prefix charge of a cap with one extra column

A true cap of the all-east mate has the row positions of a connected board \(V\) and its column
positions with column zero deleted and one extra column \(u\) inserted.  Its prefix charge is the
charge of \(V\), plus one from \(u\) on, minus one from column zero.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewRibbonPeriod (betaX betaY)
open SkewGluing

section Charge

/-- Deleting a column deletes its contribution to the prefix charge. -/
theorem height_col_erase (X Y : Finset ℤ) {b : ℤ} (hb : b ∈ Y) (k : ℤ) :
    SkewRibbonPeriod.height X (Y.erase b) k =
      SkewRibbonPeriod.height X Y k - (if b ≤ k then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [card_filter_erase_le Y hb]
  ring

/-- Inserting a new column adds its contribution to the prefix charge. -/
theorem height_col_insert (X Y : Finset ℤ) {u : ℤ} (hu : u ∉ Y) (k : ℤ) :
    SkewRibbonPeriod.height X (insert u Y) k =
      SkewRibbonPeriod.height X Y k + (if u ≤ k then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [Finset.filter_insert]
  by_cases h : u ≤ k
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [hu]), ite_eq_left h]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right h]; ring

variable {n : ℕ}

/-- **The prefix charge of a cap with one extra column.** -/
theorem cap_height_extra (U : BetaDiagram (n + 1)) {u : ℕ} (hu : (u : ℤ) ∉ Ypos U)
    (k : ℕ) :
    SkewRibbonPeriod.height (Xpos U) ((insert (u : ℤ) (Ypos U)).erase 0) (k : ℤ) =
      heightU U k + (if u ≤ k then 1 else 0) - 1 := by
  have h0 : (0 : ℤ) ∈ insert (u : ℤ) (Ypos U) :=
    Finset.mem_insert_of_mem (zero_mem_Ypos U)
  rw [height_col_erase _ _ h0, height_col_insert _ _ hu, ← heightU_eq]
  have e1 : ((0 : ℤ) ≤ (k : ℤ)) := by positivity
  have e2 : ((u : ℤ) ≤ (k : ℤ)) ↔ u ≤ k := by exact_mod_cast Iff.rfl
  rw [ite_eq_left e1]
  by_cases h : u ≤ k
  · rw [ite_eq_left (e2.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e2.mp h')), ite_eq_right h]

/-- Below the top label a connected board has charge one at the last position. -/
theorem heightU_pred_top (U : BetaDiagram (n + 1)) {w : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hw0 : 0 < w) : heightU U (w - 1) = 1 := by
  have hstep := height_step (Xpos U) (Ypos U) (w : ℤ)
  have hbig := height_big U (l := (w : ℤ)) (by omega)
  have hX : (w : ℤ) ∈ Xpos U := by rw [hw]; exact top_mem_Xpos U
  have hY : (w : ℤ) ∉ Ypos U := fun h => by
    have := (mem_Ypos_le U h).2
    omega
  unfold SkewRibbonPeriod.indicator at hstep
  rw [ite_eq_left hX, ite_eq_right hY, hbig] at hstep
  rw [heightU_eq]
  have e : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by omega
  rw [e]
  omega

/-- The row positions of the board of a turned head are those of the rotation of the board. -/
theorem Xpos_eq_rotate {m₀ m₁ w : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (_hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) =
      cellProfile (betaRealize U₀.rotation hU₀.rotation)) :
    Xpos U₁ = Xpos U₀.rotation := by
  have e : betaX (betaRealize U₁ hU₁) = betaX (betaRealize U₀.rotation hU₀.rotation) := by
    unfold betaX; rw [hprof]
  ext x
  have h1 : x ∈ Xpos U₁ ↔ x ∈ betaX (betaRealize U₁ hU₁) := by
    rw [betaRealize_mem_betaX]
    unfold Xpos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have h2 : x ∈ Xpos U₀.rotation ↔ x ∈ betaX (betaRealize U₀.rotation hU₀.rotation) := by
    rw [betaRealize_mem_betaX]
    unfold Xpos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [h1, h2, e]

/-- The column positions of the board of a turned head are those of the rotation of the board. -/
theorem Ypos_eq_rotate {m₀ m₁ w : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (_hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) =
      cellProfile (betaRealize U₀.rotation hU₀.rotation)) :
    Ypos U₁ = Ypos U₀.rotation := by
  have e : betaY (betaRealize U₁ hU₁) = betaY (betaRealize U₀.rotation hU₀.rotation) := by
    unfold betaY; rw [hprof]
  ext x
  have h1 : x ∈ Ypos U₁ ↔ x ∈ betaY (betaRealize U₁ hU₁) := by
    rw [betaRealize_mem_betaY]
    unfold Ypos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have h2 : x ∈ Ypos U₀.rotation ↔ x ∈ betaY (betaRealize U₀.rotation hU₀.rotation) := by
    rw [betaRealize_mem_betaY]
    unfold Ypos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [h1, h2, e]

/-- The charge of a turned head is the reflected charge of the board. -/
theorem heightU_turned {m₀ m₁ w : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) =
      cellProfile (betaRealize U₀.rotation hU₀.rotation))
    {k : ℕ} (hk : k < w) : heightU U₁ k = heightU U₀ (w - 1 - k) := by
  have hw := hw_of_span U₀ hUs
  rw [heightU_eq, Xpos_eq_rotate U₀ U₁ hU₀ hU₁ hUs hprof, Ypos_eq_rotate U₀ U₁ hU₀ hU₁ hUs hprof,
    ← heightU_eq, heightU_rotation U₀ hw hk]

end Charge

end SkewRestorationBash
