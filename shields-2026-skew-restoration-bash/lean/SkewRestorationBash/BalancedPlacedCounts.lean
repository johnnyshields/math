/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedBirthTarget

/-!
# Placed copies in the cap window and the first private block

The placed copies of a prime of span `B` that start in `[1, w - B]` (the cap window) and those that
start in the first private block `[w + 1, p - 1 - B]` are disjoint sets of starts inside
`[1, p - 1 - B]`, so their counts add up to at most the count below `p - 1 - B`.  This turns a cap
count `r_-` and a private count `n + 1` into the single bound `r_- + n + 1 ≤ placedCount … (p-1-B)`
that the product-birth contradiction consumes.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

open Classical in
/-- The number of positions in `[a, b]`, `a > 0`, carrying a placed private copy of `π`. -/
noncomputable def privatePlacedCount {N : ℕ} (R : NoTailRead N) (π : Lambda) (a b : ℕ) : ℕ :=
  ((Finset.Icc a b).filter fun k => ∃ (hk : k < N + 1) (j : Fin (N + 1)), 0 < k ∧
    OrdinaryPlacedPrivatePrime R ⟨k, hk⟩ j π).card

/-- **The cap count and the private count add.** -/
theorem placedCount_ge_cap_add_private {N : ℕ} (R : NoTailRead N) (π : Lambda) {u a b : ℕ}
    (hua : u < a) (hab : a ≤ b) : placedCount R π u + privatePlacedCount R π a b ≤ placedCount R π b := by
  classical
  unfold placedCount privatePlacedCount
  have hdis : Disjoint
      ((Finset.range (u + 1)).filter fun k => ∃ (hk : k < N + 1) (j : Fin (N + 1)), 0 < k ∧
        OrdinaryPlacedPrivatePrime R ⟨k, hk⟩ j π)
      ((Finset.Icc a b).filter fun k => ∃ (hk : k < N + 1) (j : Fin (N + 1)), 0 < k ∧
        OrdinaryPlacedPrivatePrime R ⟨k, hk⟩ j π) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [← Finset.card_union_of_disjoint hdis]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
  rcases hk with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨by omega, h2⟩
  · exact ⟨by omega, h3⟩

/-- **(C) The placement bounds of the mate.**  The reflected mate reading has at least `r_-` placed
copies of the prime of span `B` in its cap window `[1, w - B]` and at least `n + 1` in its first
private block `[w + 1, p - 1 - B]`; the other reading has at least `r_+` in its cap window. -/
def BalancedPlacementBounds {N : ℕ} (Rm Rp : NoTailRead N) (π : Lambda) (p w B rm rp n : ℕ) :
    Prop :=
  rm ≤ placedCount Rm π (w - B) ∧ n + 1 ≤ privatePlacedCount Rm π (w + 1) (p - 1 - B) ∧
    rp ≤ placedCount Rp π (w - B)

/-- The placement bounds give the hypotheses of the product-birth contradiction with
`i = r_- + n + 1`, `j = r_+`, `x = p - 1 - B`, `y = w - B`. -/
theorem placement_of_bounds {N : ℕ} {Rm Rp : NoTailRead N} {π : Lambda} {p w B rm rp n : ℕ}
    (hB : 0 < B) (hBw : B ≤ w) (hwp : w < p) (h : BalancedPlacementBounds Rm Rp π p w B rm rp n) :
    rm + n + 1 ≤ placedCount Rm π (p - 1 - B) ∧ rp ≤ placedCount Rp π (w - B) ∧
      ((p - 1 - B : ℕ) : ℤ) + ((w - B : ℕ) : ℤ) < (p : ℤ) + w - B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h3, by omega⟩
  by_cases hab : w + 1 ≤ p - 1 - B
  · have := placedCount_ge_cap_add_private Rm π (u := w - B) (a := w + 1) (b := p - 1 - B)
      (by omega) hab
    omega
  · exfalso
    have hempty : privatePlacedCount Rm π (w + 1) (p - 1 - B) = 0 := by
      unfold privatePlacedCount
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    omega

/-- **(A) The ordinary birth-window gate.**  For a legal marked inner `ω` on an outer `D` and a
selected prime of span `0 < B ≤ w`, the start lists of the two directed readings of the source
`ω.compose D` are the cap, private, reflected head and later segments of a
`MixedSourceBirthWindows`; the cap alternatives of the structure are the two cases of the true
cap (all starts kept, or the first start, at zero, deleted).  This is `MixedBirthWindowGate` for
the ordinary balanced reading. -/
def OrdinaryBirthWindowGate (ω : MarkedInner) (D : Diagram) : Prop :=
  ∀ {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (_ : SkewCornerDescent.Matrix.SelectedCoordinate P hP), 0 < CornerGluing.span P →
    CornerGluing.span P ≤ ω.width →
    ∃ W : MixedSourceBirthWindows (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ),
      selectedNativeBirthStarts (hD := hP)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) = W.minus ∧
        selectedNativeBirthStarts (hD := hP)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) = W.plus

end SkewRestorationBash
