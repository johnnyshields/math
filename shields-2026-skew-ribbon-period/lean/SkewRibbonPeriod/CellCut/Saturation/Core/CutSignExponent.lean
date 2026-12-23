/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutTheorem

/-!
# The common sign exponent of the live cuts is `c - a`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:central-slot-loss` and `eq:all-cut-sign`: the
shared sign exponent of the live cuts is the slot loss `r = c - a`.

`signed_live` gives every live cut the signed top statement with one exponent, the number of
lower betas `G` of the gap-one edges in the window `[d, L + d - 1]`.  The `c` points of `G` lie in
`[1, L + d - 1]` (`boardG_count`), so that window count is `c - a`, with `a` the number of points of
`G` in the open bottom interval `(0, d)` (`signed_live_exponent`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

open Classical in
/-- The `c` lower betas of the gap-one edges are distinct points of `[1, X₀ - 2]`. -/
theorem boardG_count {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (h2 : 2 ≤ X ⟨0, hs⟩) :
    gCount (BoardG X Y) 1 (X ⟨0, hs⟩ - 2) = (gapOne X Y).card := by
  unfold gCount
  have e : (Icc (1 : ℤ) (X ⟨0, hs⟩ - 2)).filter (BoardG X Y) = (gapOne X Y).image Y := by
    ext v
    simp only [mem_filter, mem_Icc, mem_image, BoardG]
    constructor
    · rintro ⟨-, j, hj, hv⟩; exact ⟨j, hj, hv⟩
    · rintro ⟨j, hj, hv⟩
      have hR := retVal_range hs hX hY hY0 h2 ((retVal_iff hs v).mpr (Or.inr ⟨j, hj, hv⟩))
      have hp := Y_pos_of_lt hs hY hY0 (gapOne_lt hj)
      exact ⟨⟨by omega, hR.2⟩, j, hj, hv⟩
  rw [e, card_image_of_injective _ hY.injective]

open Classical in
/-- **`eq:all-cut-sign` with `eq:central-slot-loss`.**  Every live cut carries the signed top
statement with one exponent `r'`, and `r' = c - a`: `c` is the number of gap-one edges and `a` the
number of their lower betas in `(0, d)`. -/
theorem signed_live_exponent {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card) :
    ∃ r' : ℕ, r' = (gapOne X Y).card - gCount (BoardG X Y) 1 ((d : ℤ) - 1) ∧
      gCount (BoardG X Y) 1 ((d : ℤ) - 1) ≤ (gapOne X Y).card ∧
      ∀ t ∈ Finset.Ioc (endF (RetVal X Y hs) L : ℤ) (endG (RetVal X Y hs) d : ℤ),
        CutTopSigned L X Y t r' := by
  have hlive := signed_live_count hs hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by omega
  have hc := boardG_count hs hX hY hY0 (by omega)
  rw [hX0, show (L : ℤ) + d + 1 - 2 = L + d - 1 by ring] at hc
  have hsplit : gCount (BoardG X Y) 1 ((L : ℤ) + d - 1) =
      gCount (BoardG X Y) 1 ((d : ℤ) - 1) + gCount (BoardG X Y) d ((L : ℤ) + d - 1) := by
    unfold gCount
    rw [← card_union_of_disjoint, ← filter_union]
    · congr 2
      ext v; simp only [mem_Icc, mem_union]; omega
    · rw [disjoint_left]
      intro v h1 h2
      simp only [mem_filter, mem_Icc] at h1 h2
      omega
  exact ⟨gCount (BoardG X Y) d ((L : ℤ) + d - 1), by omega, by omega, hlive⟩

end SkewRibbonPeriod
