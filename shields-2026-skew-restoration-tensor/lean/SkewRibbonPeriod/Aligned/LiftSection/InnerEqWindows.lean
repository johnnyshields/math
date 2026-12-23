-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/InnerEqWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/InnerEqWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/InnerEqWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.WindowOrientTransfer
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase
import SkewRibbonPeriod.Aligned.LiftSection.PhaseUniqueQuotient

/-!
# The two inner windows identify the inner

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "since this inner has span `d + v < 2d`, the two windows
identify the transported inners literally".

For legal marks `I`, `J` of one period `d` and one width `w`, the window comparison `InnerWindows`
of the inners and of their half-turns forces `J.E` to be a translate of `I.E`
(`inner_windows_eq`).  Every legal mark has one more column than rows below the period
(`window_card`), so the two inclusions of a window are equalities on the window; the first window
`[0, d)` and the half-turn window cover `[0, d + w]` because `w < d`.

Checked by `scripts/check_inner_eq_counting.py`.

**Differs from the paper's route.**  The two marks are taken to have one width, as the paper's
common marked factor does; equal width is not derived from the windows.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

theorem mem_betaX_range {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (h : x ∈ betaX D)
    (hs : 1 ≤ span D) :
    1 ≤ x ∧ x ≤ span D := by
  have := (betaX_iff_word hD x).1 h
  omega

theorem mem_betaY_range {D : Diagram} (hD : IsConnectedSkew D) {y : ℤ} (h : y ∈ betaY D)
    (hs : 1 ≤ span D) :
    0 ≤ y ∧ y < span D := by
  have := (betaY_iff_word hD y).1 h
  omega

/-- A legal mark has one more column than rows of its inner strictly below the period. -/
theorem window_card {ω : MarkedInner} (hω : ω.IsLegal) :
    ((betaY ω.E).filter (· < ω.period)).card =
      ((betaX ω.E).filter (fun x => 0 < x ∧ x < ω.period)).card + 1 := by
  have hq := hω.period_pos
  have hE := hω.1.1
  have hspE := hω.1.span_eq
  by_cases hW : ω.W = ∅
  · have hw0 := width_eq_zero_of_eq_empty hW
    have hs : (span ω.E : ℤ) = ω.period := by rw [hspE, hw0]; simp
    have hY : (betaY ω.E).filter (· < ω.period) = betaY ω.E := by
      apply Finset.filter_true_of_mem
      intro y hy
      have := mem_betaY_range hE hy (by omega)
      omega
    have hd : ω.period ∈ betaX ω.E := by
      rw [betaX_iff_word hE]; left; omega
    have hX : (betaX ω.E).filter (fun x => 0 < x ∧ x < ω.period) = (betaX ω.E).erase ω.period := by
      ext x
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hx, -, h2⟩; exact ⟨by omega, hx⟩
      · rintro ⟨h1, hx⟩
        have := mem_betaX_range hE hx (by omega)
        exact ⟨hx, by omega, by omega⟩
    rw [hY, hX, Finset.card_erase_of_mem hd, card_betaX_eq_card_betaY]
    have : 0 < (betaY ω.E).card := by
      rw [← card_betaX_eq_card_betaY]; exact Finset.card_pos.2 ⟨_, hd⟩
    omega
  · have hne : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
    have hl : ω.IsLegalNonempty := ⟨hω, hne⟩
    have hq' : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hq.le
    have h := nativeSquare_of_legal hl hq'
    unfold NativeSquare LowSquare lowX lowY at h
    rw [hq'] at h
    exact h

/-- **A window comparison of two legal marks of one period is an equality on the window.** -/
theorem innerWindows_iff {I J : MarkedInner} (hI : I.IsLegal) (hJ : J.IsLegal)
    (hp : I.period = J.period) (h : InnerWindows I.E J.E I.period) :
    (∀ x : ℤ, 0 < x → x < I.period → (x ∈ betaX I.E ↔ x ∈ betaX J.E)) ∧
      ∀ y : ℤ, y < I.period → (y ∈ betaY I.E ↔ y ∈ betaY J.E) := by
  obtain ⟨h1, h2⟩ := h
  have cI := window_card hI
  have cJ := window_card hJ
  rw [← hp] at cJ
  set XI := (betaX I.E).filter (fun x => 0 < x ∧ x < I.period) with hXI
  set XJ := (betaX J.E).filter (fun x => 0 < x ∧ x < I.period) with hXJ
  set YI := (betaY I.E).filter (· < I.period) with hYI
  set YJ := (betaY J.E).filter (· < I.period) with hYJ
  have sX : XI ⊆ XJ := by
    intro x hx
    simp only [hXI, hXJ, mem_filter] at hx ⊢
    exact ⟨h1 x hx.1 hx.2.1 hx.2.2, hx.2⟩
  have sY : YJ ⊆ YI := by
    intro y hy
    simp only [hYI, hYJ, mem_filter] at hy ⊢
    exact ⟨h2 y hy.1 hy.2, hy.2⟩
  have cs := Finset.card_le_card sX
  have cs' := Finset.card_le_card sY
  have eY : YJ = YI := Finset.eq_of_subset_of_card_le sY (by omega)
  have eX : XI = XJ := Finset.eq_of_subset_of_card_le sX (by omega)
  constructor
  · intro x h0 hx
    have := Finset.ext_iff.1 eX x
    simp only [hXI, hXJ, mem_filter] at this
    constructor
    · intro hm; exact (this.1 ⟨hm, h0, hx⟩).1
    · intro hm; exact (this.2 ⟨hm, h0, hx⟩).1
  · intro y hy
    have := Finset.ext_iff.1 eY y
    simp only [hYI, hYJ, mem_filter] at this
    constructor
    · intro hm; exact (this.2 ⟨hm, hy⟩).1
    · intro hm; exact (this.1 ⟨hm, hy⟩).1

/-- **The two inner windows identify the inner** (`prop:noncell-realization`).  Legal marks `I`,
`J` of one period and one width whose inners satisfy the window comparison, and whose half-turns
do, have equal beta lists, so `J.E` is a translate of `I.E`. -/
theorem inner_windows_eq {I J : MarkedInner} (hI : I.IsLegal) (hJ : J.IsLegal)
    (hp : I.period = J.period) (hw : I.width = J.width)
    (h1 : InnerWindows I.E J.E I.period)
    (h2 : InnerWindows (SkewGluing.rotate I.E) (SkewGluing.rotate J.E) I.period) :
    ∃ u : ℤ × ℤ, J.E = translate u I.E := by
  have hEI := hI.1.1
  have hEJ := hJ.1.1
  have hq := hI.period_pos
  have hsI := hI.1.span_eq
  have hsJ := hJ.1.span_eq
  have hs : (span I.E : ℤ) = span J.E := by rw [hsI, hsJ, hp, hw]
  have hwd : (I.width : ℤ) < I.period := by
    by_cases hW : I.W = ∅
    · rw [width_eq_zero_of_eq_empty hW]; simpa using hq
    · exact (IsLegalNonempty.width_lt_period ⟨hI, Finset.nonempty_iff_ne_empty.2 hW⟩)
  obtain ⟨a1, a2⟩ := innerWindows_iff hI hJ hp h1
  have hIr := isLegal_rotate hI
  have hJr := isLegal_rotate hJ
  rw [← rotate_E] at h2
  have hpr : I.rotate.period = J.rotate.period := by rw [period_rotate, period_rotate]; exact hp
  have h2' : InnerWindows I.rotate.E J.rotate.E I.rotate.period := by
    rw [rotate_E, rotate_E, period_rotate]; exact h2
  obtain ⟨b1, b2⟩ := innerWindows_iff hIr hJr hpr h2'
  rw [rotate_E, rotate_E, period_rotate] at b1 b2
  have hspos : 1 ≤ span I.E := by omega
  have hspos' : 1 ≤ span J.E := by omega
  have eX : betaX I.E = betaX J.E := by
    ext x
    by_cases hx1 : x ≤ 0
    · constructor <;> intro hm
      · have := mem_betaX_range hEI hm hspos; omega
      · have := mem_betaX_range hEJ hm hspos'; omega
    by_cases hx2 : x < I.period
    · exact a1 x (by omega) hx2
    by_cases hx3 : x ≤ span I.E
    · have := b2 ((span I.E : ℤ) - x) (by omega)
      rw [mem_betaY_rotate hEI, mem_betaY_rotate hEJ, ← hs] at this
      simpa using this
    · constructor <;> intro hm
      · have := mem_betaX_range hEI hm hspos; omega
      · have := mem_betaX_range hEJ hm hspos'; omega
  have eY : betaY I.E = betaY J.E := by
    ext y
    by_cases hy1 : y < I.period
    · exact a2 y hy1
    by_cases hy3 : y < span I.E
    · have := b1 ((span I.E : ℤ) - y) (by omega) (by omega)
      rw [mem_betaX_rotate hEI, mem_betaX_rotate hEJ, ← hs] at this
      simpa using this
    · constructor <;> intro hm
      · have := mem_betaY_range hEI hm hspos; omega
      · have := mem_betaY_range hEJ hm hspos'; omega
  obtain ⟨v, hv⟩ := exists_translate_of_lists_eq hEI hEJ eX eY
  exact ⟨v, hv⟩

end SkewRibbonPeriod
