/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.WidthZeroAudit
import SkewRestorationClock.Probes.SingleRow

/-!
# `thm:pitch` at width zero from the private positions

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (l. 913-922) at width
zero.

`ThmPitchAtW0 n`, `ThmPitchW0` are `ThmPitchAt n`, `ThmPitch` for the charts of width `0`;
`NonribbonStepW0`, `NonribbonPrivateW0` are `NonribbonStep`, `NonribbonPrivate` for the charts of width
`0`, with the induction hypothesis `ThmPitchAtW0 m` at the smaller areas.

* `thmPitchW0_of_private`: `ThmPitchW0` from `NonribbonPrivateW0` alone.  The parents in one row are
  `singleRowPitch`, the ribbon outers are the trivial inclusions at width zero
  (`selInclConcl_of_width_zero`) and the nonribbon outers are the private words with the native slots
  `{(X, 0), (Y, 0)}` (`nativeSlots_zero`).  The induction is on the area of the parent, and its
  hypothesis is used only through `NonribbonPrivateW0`.
* `chart_width_of_span`: a proper legal chart of pitch `p` of a diagram of span `l p + w`, `w < p`,
  has width `w`.  Hence a matched component of span `l p + w` of a mate of width `w`, charted by the
  induction hypothesis, has width `w`: at `w = 0` the induction hypothesis is needed only at width
  `0` (`coveredHeadAt'_of_P_w0`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

def ThmPitchAtW0 (n : ℕ) : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → χ.ω.width = 0 →
    F.card = n → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      PitchConclusion F χ p H

def ThmPitchW0 : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → χ.ω.width = 0 →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F → PitchConclusion F χ p H

/-- `NonribbonStep` for the charts of width `0`. -/
def NonribbonStepW0 : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAtW0 m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → χ.ω.width = 0 →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → (Words.diagramVariesSet H p).card ≤ 2

/-- **The private positions of the mate, for the charts of width `0`** (`lem:private-return`). -/
def NonribbonPrivateW0 : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAtW0 m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → χ.ω.width = 0 →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∃ K : Diagram, Grid.PrivateBitsFromK p 0 (span χ.D) H K

theorem thmPitchW0_iff_at : ThmPitchW0 ↔ ∀ n, ThmPitchAtW0 n :=
  ⟨fun h n F χ p hχ hF hw _ H hH hS => h F χ p hχ hF hw H hH hS,
    fun h F χ p hχ hF hw H hH hS => h F.card F χ p hχ hF hw rfl H hH hS⟩

/-- **`NonribbonStepW0` from `NonribbonPrivateW0`.** -/
theorem nonribbonStepW0_of_private (hP : NonribbonPrivateW0) : NonribbonStepW0 := by
  intro n ih F χ p hχ hF hw hn hD H hH hS
  obtain ⟨K, hK⟩ := hP n ih F χ p hχ hF hw hn hD H hH hS
  obtain ⟨hspanF, -, -, -, -⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + 0 := by
    rw [← hw, ← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  exact varies_le_two_of_private_native hspH hK (nativeSlots_zero p H)

/-- **A ribbon outer at width zero**: at most two varying residues from the trivial inclusions. -/
theorem varies_le_two_w0 {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D)
    (hw : χ.ω.width = 0)
    (hrowF : ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells)
    {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card ≤ 2 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨r, PF, v, hFeq⟩ := hrowF
  obtain ⟨e, he⟩ := exists_sorted_pairing
    (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
  have hweak := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) e he
  exact atMostTwoVary_of_selIncl hχ hF hD PF v hFeq hH hS (by omega)
    (L := p - χ.ω.width - 2) (by omega) hM' e he hweak
    (fun PH v' _ hPS hw0 => Domino.selInclConcl_of_width_zero PH hw p M' hw0)

/-- **`thm:pitch` at width zero from the private positions.** -/
theorem thmPitchW0_of_private (hP : NonribbonPrivateW0) : ThmPitchW0 := by
  have hN := nonribbonStepW0_of_private hP
  rw [thmPitchW0_iff_at]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F χ p hχ hF hw hn H hH hS
    by_cases h1 : numRows F = 1
    · exact singleRowPitch F χ p hχ hF h1 H hH hS
    by_cases hD : IsRibbon χ.D
    · have hFc : IsConnectedSkew F := by
        obtain ⟨t, ht⟩ := hF
        rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
      obtain ⟨m, P, v, hFeq⟩ := hFc.exists_profile
      have hm : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells P v
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      exact pitchConclusion_of_varies_le_two hχ hF hH hS
        (varies_le_two_w0 hχ hF hD hw ⟨r, P, v, hFeq⟩ hH hS)
    · exact pitchConclusion_of_varies_le_two hχ hF hH hS (hN n ih F χ p hχ hF hw hn hD H hH hS)

/-- **The width of a chart of pitch `p` is the residue of the span of its parent.** -/
theorem chart_width_of_span {F : Diagram} {χ : Chart} {p l w : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hw : w < p) (hs : span F = l * p + w) :
    χ.ω.width = w := by
  obtain ⟨hspan, -, hM, hp, hwp⟩ := hχ.span_data hF
  have h1 : span χ.D * p + χ.ω.width = l * p + w := by rw [← hspan]; exact hs
  have h2 : (span χ.D * p + χ.ω.width) % p = χ.ω.width := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hwp
  have h3 : (l * p + w) % p = w := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hw
  rw [h1] at h2
  omega

/-- **The covered heads from the induction hypothesis at width zero**: the matched component of a
mate of width `0` has a chart of width `0` (`chart_width_of_span`), so `ThmPitchAtW0` suffices. -/
theorem coveredHeadAt'_of_P_w0 {n : ℕ} (ih : ∀ m < n, ThmPitchAtW0 m) {E H : Diagram} {p j : ℕ}
    (hp : 2 ≤ p) (h : CoveredHeadAtP n E H p 0 j) : CoveredHeadAt' H p 0 j := by
  obtain ⟨Y, a, l, h1, h2, hl, hY, hN, hwin, hj, hc⟩ := h
  refine ⟨Y, a, l, h1, h2, hl, hY, hN, ?_, hwin, hj⟩
  rcases hc with ⟨rfl, hs, -⟩ | ⟨hl2, F', χ', hχ', hF', hlt, hS⟩
  · exact hs
  · have hFc : IsConnectedSkew F' := by
      obtain ⟨t, ht⟩ := hF'
      rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ'.1)
    have hsp : span F' = span Y := (span_eq_of_cellSchur_eq hFc hY hS.symm).symm.symm
    have hw' : χ'.ω.width = 0 := chart_width_of_span hχ' hF' (by omega) (l := l) (by rw [hsp, hN])
    have hpc := ih F'.card hlt F' χ' p hχ' hF' hw' rfl Y hY hS.symm.symm
    exact ySandwich_of_varies_le_two hY hp hl2 (by omega) hN hpc.1.le

end SkewRestorationClock.Ribbon
