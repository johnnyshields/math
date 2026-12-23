/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2RouteNoThin.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.RouteFinal

/-!
# `thm:pitch` without a separate thin-head input

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` for a nonribbon
outer: "On a covered head the actual child chart through `K` fixes every nonport bit ... On a free
head the preceding argument gives one of the two neutral choices.  Thus every full head support
contains the terminal support of `K` and is contained in its initial support."

The paper splits the heads of the mate by its own layout: covered (inside a large interval,
opening and closing heads included) or free.  `NonribbonHeadLayout` states exactly that split, for
every head `1 ≤ j < span D`, thin or not.  `NonribbonThinIncl` is the statement at the heads `j`
for which `ThinAt D j` (a condition on the outer alone), whether or not the head is covered in the
layout of the mate.

* `nonribbonAllHeads_of_layout`: from `NonribbonHeadLayout`, every internal head is covered or free
  in the sense of `FreeHeadAt`, with no thin-head restriction.
* `nonribbonSandwich_of_all`: `NonribbonSandwich` from that.
* `thmPitch_of_layout_final`: `ThmPitch` from `RibbonSelIncl`, `NonribbonLayoutT'` and
  `NonribbonHeadLayout`, without `NonribbonThinLower`.
* `thmPitch_of_route_inputs_noThin`: the same from `RibbonSelIncl`, `NonribbonPrivate` and
  `NonribbonHeadLayoutP`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

/-- **Every internal head of the mate is covered or free**, thin or not. -/
def NonribbonAllHeads : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∀ j, 1 ≤ j → j < span χ.D →
          CoveredHeadAt' H p χ.ω.width j ∨ FreeHeadAt H p χ.ω.width (span χ.D) j

/-- **`NonribbonAllHeads` from the head layout.** -/
theorem nonribbonAllHeads_of_layout (h : NonribbonHeadLayout) : NonribbonAllHeads := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM
  have hb : CoveredHeadAt' H p χ.ω.width j ∨
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
        ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
          Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0
            hws := by
    obtain ⟨large, hcov, hfree⟩ := h n ih F χ p hχ hF hn hD H hH hS
    by_cases hin : ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l
    · obtain ⟨a, l, hl, h1, h2⟩ := hin
      exact Or.inl (hcov a l hl j h1 h2)
    · right
      push Not at hin
      exact fun PH v hHeq hw0 hws hbm => hfree j hj1 hjM (fun a l hl h => by
        have := hin a l hl h.1; omega) PH v hHeq hw0 hws hbm
  rcases hb with hc | hf
  · exact Or.inl hc
  · right
    obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
    have hFc : IsConnectedSkew F := by
      obtain ⟨t, ht⟩ := hF
      rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
    have hspH : span H = span χ.D * p + χ.ω.width := by
      rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
    obtain ⟨m, P, v, hHeq⟩ := hH.exists_profile
    have hs : Prof.span P = (P.xi 0).toNat := rfl
    have h0 := P.xi_pos 0
    have h1 := Prof.span_cells (P := P)
    have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hpN : p ≤ (P.xi 0).toNat := by
        have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
        omega
      have hvar : diagramVariesSet H p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
        rw [hHeq, diagramVariesSet_translate P.isConnectedSkew_cells v p]
        exact variesSet_row (by omega) hpN
      have hle : (diagramVariesSet H p).card ≤ 2 := by
        rw [hvar]; exact Finset.card_le_two
      exact (heads_of_varies_le_two hH hp2 hM hw hspH hle).1 j hj1 hjM
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hN : Prof.span P = span χ.D * p + χ.ω.width := by omega
      have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
        have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
        omega
      have hws : j * p + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
        have h3 : (j + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
        have h4 : (j + 1) * p = j * p + p := by ring
        omega
      have hB := hf P v hHeq hw0 hws hN.symm
      have := freeHeadAt_of_between P (by omega) P.isConnectedSkew_cells hN hj1 hjM hw hw0 hws
        hN.symm hB
      have hwX : ∀ k, wordX H k = wordX P.cells k := fun k => by
        rw [hHeq]; exact Operators.wordX_translate v P.isConnectedSkew_cells k
      have hwY : ∀ k, wordY H k = wordY P.cells k := fun k => by
        rw [hHeq]; exact Operators.wordY_translate v P.isConnectedSkew_cells k
      have heq : ∀ j, headSupp H p χ.ω.width j = headSupp P.cells p χ.ω.width j := fun j => by
        simp only [headSupp, show wordX H = wordX P.cells from funext hwX,
          show wordY H = wordY P.cells from funext hwY]
      unfold FreeHeadAt
      rw [heq, heq, heq]
      exact this

/-- **`NonribbonSandwich` from the covered or free heads.** -/
theorem nonribbonSandwich_of_all (hN : NonribbonAllHeads) : NonribbonSandwich := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  rcases hN n ih F χ p hχ hF hn hD H hH hS j hj1 hjM with hc | hf
  · exact sandwich_of_covered' hH (by omega) hw (by omega) hspH hc
  · exact hf

/-- **`thm:pitch` from the ribbon head inclusions, the layout of the private windows and the head
layout**: no thin-head input. -/
theorem thmPitch_of_layout_final (hsel : RibbonSelIncl) (hT : NonribbonLayoutT')
    (hH : NonribbonHeadLayout) : ThmPitch :=
  thmPitch_of_heads hsel (nonribbonPrivate_of_runs (nonribbonRuns_of_layoutT' hT))
    (nonribbonHeads_of (nonribbonSandwich_of_all (nonribbonAllHeads_of_layout hH))
      nonribbonPopulations)

/-- **`thm:pitch` from three route inputs**: `RibbonSelIncl`, `NonribbonPrivate` and
`NonribbonHeadLayoutP`. -/
theorem thmPitch_of_route_inputs_noThin (hsel : RibbonSelIncl) (hP : NonribbonPrivate)
    (hH : NonribbonHeadLayoutP) : ThmPitch :=
  thmPitch_of_layout_final hsel (nonribbonLayoutT'_of_private hP) (nonribbonHeadLayout_of_P hH)

end SkewRestorationClock.Ribbon
