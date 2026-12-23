/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Conj.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedCross
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.ConjBoards

/-!
# The conjugate diagrams of a tied chart have at least two columns

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the leading component of the source has a position of positive height.

A profile with `conjN P = 0` has every position of `[1, span P - 1]` among its selected columns and
among its selected rows, so every height of its word is `1` (`heightB_eq_one_of_conjN_zero`).  If the
source board has a crossing number `cross eF q > 0` at some `q` (no cut at `q`), neither the source nor
the mate has this degeneracy (`conjN_pos_of_cross`): the source because a cut at `q` has `cross = 0`,
the mate because its cuts at `q` in both readings transfer to the source (`source_heights_of_mate_cuts`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A profile with `conjN = 0` is balanced at every position.** -/
theorem heightB_eq_one_of_conjN_zero {n : ℕ} (P : Profile n) (h : conjN P = 0) {p : ℕ}
    (hp : p < Prof.span P) : heightB P.cells p = 1 := by
  have hn := n_succ_le_span P
  have hpS : pSpan P = n + 1 := by unfold conjN at h; omega
  have hA : aSet P = Finset.range (pSpan P) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · have := Finset.mem_range.mp (aSet_sub P hx)
      have : x ≠ pSpan P := fun h => span_notMem_aSet P (h ▸ hx)
      exact Finset.mem_range.mpr (by omega)
    · rw [aSet_card, Finset.card_range]; omega
  have hB : bSet P = (Finset.range (pSpan P + 1)).erase 0 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · exact Finset.mem_erase.mpr ⟨fun h0 => zero_notMem_bSet P (h0 ▸ hx), bSet_sub P hx⟩
    · rw [bSet_card, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
  have hC : ∀ y, y ∈ natC P ↔ 1 ≤ y ∧ y < pSpan P := fun y => by
    rw [mem_natC, hA]; simp only [Finset.mem_range]; omega
  have hR : ∀ y, y ∈ natR P ↔ 1 ≤ y ∧ y < pSpan P := fun y => by
    rw [mem_natR, hB]; simp only [Finset.mem_erase, Finset.mem_range]; omega
  refine (Domino.cut_iff_heightB P hp).mp ?_
  rw [card_rows_filter, card_cols_filter]
  congr 1
  ext y
  simp only [Finset.mem_filter, hC, hR]

/-- Cuts of both readings of the mate from heights, along `hk : span PH = k`. -/
theorem mate_cuts_of_balanced {r' : ℕ} (PH : Profile (r' + 1)) {k : ℕ} (hk : Prof.span PH = k)
    {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ k) (h1 : heightB PH.cells (q - 1) = 1)
    (h2 : heightB PH.cells (k - q) = 1) :
    IsCut (hk ▸ Prof.properPaddedInverse PH) q ∧ IsCut (antiT (hk ▸ Prof.properPaddedInverse PH)) q := by
  subst hk
  refine ⟨isCut_properPadded PH hq1 hq h1, isCut_antiT_of _ (by omega)
    (isCut_properPadded PH (by omega) (by omega) ?_)⟩
  rw [show Prof.span PH + 1 - q - 1 = Prof.span PH - q by omega]; exact h2

/-- **Neither conjugate diagram is degenerate when the source has a crossing at `q`.** -/
theorem conjN_pos_of_cross {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q ≤ Prof.span PF)
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (hcr : 0 < cross eF q) :
    (∃ s, conjN PF = s + 1) ∧ (∃ s, conjN PH = s + 1) := by
  have hnb : heightB PF.cells (q - 1) ≠ 1 := fun h => by
    have hc := isCut_properPadded PF hq1 hq h
    have := cross_zero_of (balanced_of_isCut he hweak (Prof.isPaddedInverse_properPaddedInverse PF) hc)
    omega
  refine ⟨?_, ?_⟩
  · cases hc : conjN PF with
    | zero => exact absurd (heightB_eq_one_of_conjN_zero PF hc (by omega)) hnb
    | succ s => exact ⟨s, rfl⟩
  · cases hc : conjN PH with
    | zero =>
      exfalso
      have hq' : q ≤ Prof.span PH := by omega
      obtain ⟨c1, c2⟩ := mate_cuts_of_balanced PH hm hq1 hq
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
      exact hnb (source_heights_of_mate_cuts PF PH hS hm hq1 hq c1 c2).1
    | succ s => exact ⟨s, rfl⟩

end SkewRestorationClock.Operators
