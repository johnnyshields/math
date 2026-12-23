/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotRank
import SkewRestorationBash.Exit.StraightHeadCentralConst
import SkewRestorationBash.Exit.StraightHeadChildSchur
import SkewRestorationBash.Exit.StraightHeadEndHeads

/-!
# The rank constants of the central windows and of the end caps
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem properWindowRank_eq_slots {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) (s : Finset (Fin r))
    (hmem : ∀ i, i ∈ s ↔ (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b)) :
    properWindowRank P hT a b = s.card := by
  classical
  rw [properWindowRank_eq_windowSet]
  congr 1
  ext i
  simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hmem i).symm

open scoped Classical in
theorem central_window_rank_const {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span D = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {k : ℕ} (hk : k < span C)
    (hA : k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1)
    (hcw : ∀ i, (k * η.period.toNat + (η.width + 1) ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val <
          k * η.period.toNat + (η.width + 1) + (d + 1)) ↔
      (k * η.period.toNat + (η.width + 1) ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val <
          k * η.period.toNat + (η.width + 1) + (d + 1))) :
    properWindowRank (cellProfile D).2 hT (k * η.period.toNat + (η.width + 1))
        (k * η.period.toNat + (η.width + 1) + (d + 1)) =
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card := by
  obtain ⟨Y, hYc, hYs, hwords⟩ := cells_central_words_gap hη hq hC hC₂ hd hne hD hwhole hM hspan hp
  have hY := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hYc
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hwpz : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hspY : (span Y : ℤ) = η.period + η.width := by
    rw [span_eq_of_cellSchur_eq hY hη.1.1 hYs]
    exact hη.1.span_eq
  have hspY' : span Y = (η.period.toNat + η.width - 1) + 1 := by omega
  have hTY := cells_top_of_span hY hspY'
  obtain ⟨hYp, -, hYw, -, -, hcard, -⟩ := individual_middle_from_legal_cell hη hq hY hYs
  have hcwY : ∀ i, (η.width + 1 ≤ (wholeProperRows (cellProfile Y).2 hTY i).val ∧
        (wholeProperRows (cellProfile Y).2 hTY i).val < η.width + 1 + (d + 1)) ↔
      (η.width + 1 ≤ (wholeProperCols (cellProfile Y).2 hTY i).val ∧
        (wholeProperCols (cellProfile Y).2 hTY i).val < η.width + 1 + (d + 1)) := by
    intro i
    have h1 := whole_proper_row_int (cellProfile Y).2 hTY i
    have h2 := whole_proper_col_int (cellProfile Y).2 hTY i
    have a1 := hYp i
    have a2 := hYw i
    have e1 : (profileProperCap (cellProfile Y).2).X i = wholeProperRowFlags (cellProfile Y).2 i := rfl
    have e2 : (profileProperCap (cellProfile Y).2).Y i = wholeProperColFlags (cellProfile Y).2 i := rfl
    rw [e1, e2] at a1 a2
    have : η.width + 1 + (d + 1) = η.period.toNat := hp
    constructor <;> rintro ⟨x, y⟩ <;> refine ⟨?_, ?_⟩ <;> omega
  have hrk := properWindowRows_card_eq_of_words (D₁ := D) (D₂ := Y) (hT₁ := hT) (hT₂ := hTY) hD hY
    (a₁ := k * η.period.toNat + (η.width + 1)) (a₂ := η.width + 1) (m := d + 1)
    hA (by omega) (by omega) (by omega) hcw hcwY
    (fun i => (hwords k hk i).1) (fun i => (hwords k hk i).2)
  have hY' : properWindowRank (cellProfile Y).2 hTY (η.width + 1) η.period.toNat =
      (middleSlots (profileProperCap (cellProfile Y).2) η.period.toNat η.width).card := by
    apply properWindowRank_eq_slots
    intro i
    have h1 := whole_proper_row_int (cellProfile Y).2 hTY i
    simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hX : (profileProperCap (cellProfile Y).2).X i = wholeProperRowFlags (cellProfile Y).2 i := rfl
    rw [hX]
    omega
  have : properWindowRank (cellProfile D).2 hT (k * η.period.toNat + (η.width + 1))
      (k * η.period.toNat + (η.width + 1) + (d + 1)) =
      properWindowRank (cellProfile Y).2 hTY (η.width + 1) η.period.toNat := by
    unfold properWindowRank
    rw [hrk, show η.width + 1 + (d + 1) = η.period.toNat from hp]
  rw [this, hY', hcard]

end SkewRestorationBash
