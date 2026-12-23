/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadHeadWindow
import SkewRestorationBash.Exit.CellsSeamsOccupied
import SkewRestorationBash.Exit.CellsEndWords
import SkewRestorationBash.Exit.StraightHeadSlotCount

/-!
# The closed words on a placed child block

On the closed block `[c, c + p + w]` of a placed positive component of the pure-cell mate, the
closed words of the mate are those of an interior component `Y` carrying the source's whole,
including both endpoints.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem placed_child_words {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n : ℕ} (hspan : span H = n + 1) {c : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + (η.period.toNat + η.width))) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      span Y = η.period.toNat + η.width ∧
      ∀ k : ℕ, k ≤ η.period.toNat + η.width →
        Xw H ((c + k : ℕ) : ℤ) = Xw Y (k : ℤ) ∧ Yw H ((c + k : ℕ) : ℤ) = Yw Y (k : ℤ) := by
  obtain ⟨Y, hY, hspY, hw⟩ := cells_placed_words hH hspan hP
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYs : cellSchur Y = cellSchur η.E :=
    (pure_cell_high_whole_iff hη hC hC₂ hd hH hwhole hY).mp (by omega)
  refine ⟨Y, hY, hYs, hspY, fun k hk => ?_⟩
  have hspos := span_pos hy
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.add_zero]
    simp only [Nat.cast_zero, Xw_zero, Yw_zero]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp [Xw_zero, Yw_zero]
    · exact cells_placed_start hH hspan hc0 hP
  · by_cases hkS : k = η.period.toNat + η.width
    · subst hkS
      rw [← hspY, Xw_span hspos, Yw_span hspos]
      have := cells_placed_top hH hspan hP
      rw [hspY] at *
      exact this
    · exact hw k hk0 (by omega)

/-- A placed block has genuine cuts at both ends, so its closed window of the proper square of the
mate is balanced. -/
theorem placed_window_balanced {H : Diagram} {n c S : ℕ}
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) (i : Fin (cellProfile H).1) :
    (c ≤ (wholeProperRows (cellProfile H).2 hT i).val ∧
        (wholeProperRows (cellProfile H).2 hT i).val < c + (S + 1)) ↔
      (c ≤ (wholeProperCols (cellProfile H).2 hT i).val ∧
        (wholeProperCols (cellProfile H).2 hT i).val < c + (S + 1)) := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have c1 := properFlags_cut hT (a := c) h1
  have c2 := properFlags_cut hT (a := c + S + 1) h2
  exact window_balanced_of_cuts (a := c) (b := c + (S + 1)) c1
    (by rw [← Nat.add_assoc]; exact c2) i

/-- Any two placed children of the same pure-cell mate have the same window determinant. -/
theorem placed_child_window_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) {n : ℕ}
    (hspan : span H = n + 1) (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {c₁ c₂ : ℕ}
    (h₁ : PlacedPositiveComponent (chartBeta H) c₁ (c₁ + (η.period.toNat + η.width)))
    (h₂ : PlacedPositiveComponent (chartBeta H) c₂ (c₂ + (η.period.toNat + η.width)))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    properWindowDet (cellProfile H).2 hT c₁ (c₁ + (η.period.toNat + η.width + 1)) =
      properWindowDet (cellProfile H).2 hT c₂ (c₂ + (η.period.toNat + η.width + 1)) := by
  obtain ⟨Y₁, hY₁, hs₁, hsp₁, hw₁⟩ := placed_child_words hη hq hC hC₂ hd hH hwhole hspan h₁
  obtain ⟨Y₂, hY₂, hs₂, hsp₂, hw₂⟩ := placed_child_words hη hq hC hC₂ hd hH hwhole hspan h₂
  have e₁ := placed_end_lt hH hspan h₁
  have e₂ := placed_end_lt hH hspan h₂
  refine properWindowDet_eq_of_words (D₁ := H) (D₂ := H) (hT₁ := hT) (hT₂ := hT) hH hH
    (by omega) (by omega) hc₁ hc₂ (placed_window_balanced h₁) (placed_window_balanced h₂) ?_ ?_
  · intro i
    have hi := i.isLt
    rw [(hw₁ i.val (by omega)).1, (hw₂ i.val (by omega)).1]
    exact (cells_child_words_eq hη hq hC hC₂ hd hne hH hwhole hY₁ hY₂ hs₁ hs₂
      (by positivity) (by rw [hsp₁]; exact_mod_cast (by omega : i.val ≤ _))).1
  · intro i
    have hi := i.isLt
    rw [(hw₁ i.val (by omega)).2, (hw₂ i.val (by omega)).2]
    exact (cells_child_words_eq hη hq hC hC₂ hd hne hH hwhole hY₁ hY₂ hs₁ hs₂
      (by positivity) (by rw [hsp₁]; exact_mod_cast (by omega : i.val ≤ _))).2

end SkewRestorationBash
