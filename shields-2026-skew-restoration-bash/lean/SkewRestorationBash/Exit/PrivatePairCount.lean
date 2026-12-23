/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OccupancyPlacedCount
import SkewRestorationBash.Exit.BalancedLocalEnergy
import SkewRestorationBash.Exit.BalancedPlacedReflect
import SkewRestorationBash.WindowCounts

/-!
# The private counts of the mate against those of the source

* The sum over a private window of the placed-prime indicators on the offset-`B` corners is the
  private placed count of the window (`windowBit_sum_eq_ppc`).
* With genuine cuts before `w + 1` and `p`, the placed count below `p - 1 - B` is the cap count
  plus the private count (`pc_eq_cap_add_private`).
* The private count of a late window of a reading is the private count of the matching early
  window of its half-turn (`privatePlacedCount_rotate_eq`).
* The paired cap determinant products at precision `w + 1` and at precision `p` give equal total
  private counts for the mate and for the source (`private_counts_sum_eq`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

open Classical in
/-- The placed-prime indicator at the seats `(s, s + B)` is the indicator of a placed start. -/
theorem seatBit_eq_indicator {N : ℕ} (R : NoTailRead N) (π : Lambda) (B : ℕ)
    (hspan : ∀ U : Diagram, IsConnectedSkew U → SkewGluing.cellSchur U = π → span U = B)
    (s : ℕ) (hs : 0 < s) :
    seatBit R s (s + B) π =
      (if ∃ (hk : s < N + 1) (j : Fin (N + 1)), 0 < s ∧
          OrdinaryPlacedPrivatePrime R ⟨s, hk⟩ j π then 1 else 0 : ℤ) := by
  classical
  have hend : ∀ (hk : s < N + 1) (j : Fin (N + 1)),
      OrdinaryPlacedPrivatePrime R ⟨s, hk⟩ j π → j.val = s + B := by
    intro hk j hP
    obtain ⟨U, hU, hUπ, hj, -⟩ := hP
    rw [hj, hspan U hU hUπ]
  unfold seatBit placedBit
  by_cases hb : s < N + 1 ∧ s + B < N + 1
  · rw [dif_pos hb]
    by_cases hmem : OrdinaryPlacedPrivatePrime R ⟨s, hb.1⟩ ⟨s + B, hb.2⟩ π
    · rw [if_pos hmem, if_pos]
      exact ⟨hb.1, ⟨s + B, hb.2⟩, hs, hmem⟩
    · rw [if_neg hmem, if_neg]
      rintro ⟨hk, j, -, hP⟩
      apply hmem
      have hjeq : j = ⟨s + B, hb.2⟩ := Fin.ext (hend hk j hP)
      rw [hjeq] at hP
      exact hP
  · rw [dif_neg hb, if_neg]
    rintro ⟨hk, j, -, hP⟩
    have := hend hk j hP
    have hj := j.isLt
    exact hb ⟨hk, by omega⟩

/-- **The window sum of the placed-prime indicators is the private placed count.** -/
theorem windowBit_sum_eq_ppc {N : ℕ} (R : NoTailRead N) (π : Lambda) (a d B : ℕ) (ha : 0 < a)
    (hBd : B < d)
    (hspan : ∀ U : Diagram, IsConnectedSkew U → SkewGluing.cellSchur U = π → span U = B) :
    ∑ k : Fin d, windowBit R π a B k.val = (privatePlacedCount R π a (a + d - 1 - B) : ℤ) := by
  classical
  have hwb : ∀ i : ℕ, windowBit R π a B i =
      if B ≤ i then seatBit R (a + (i - B)) (a + i) π else 0 := by
    intro i
    unfold windowBit seatBit
    by_cases h1 : B ≤ i
    · by_cases h2 : a + i < N + 1
      · have h3 : a + (i - B) < N + 1 := by omega
        simp only [h1, h2, and_self, ↓reduceDIte, h3, ↓reduceIte]
      · have h3 : ¬ (a + (i - B) < N + 1 ∧ a + i < N + 1) := fun h => h2 h.2
        simp [h1, h2, h3]
    · simp [h1]
  rw [Fin.sum_univ_eq_sum_range (fun k => windowBit R π a B k) d]
  rw [show d = B + (d - B) by omega, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range B, windowBit R π a B k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hwb, if_neg (by have := Finset.mem_range.mp hk; omega)]
  rw [hz, zero_add]
  unfold privatePlacedCount
  rw [Finset.card_filter]
  have hIcc : Finset.Icc a (a + (B + (d - B)) - 1 - B) = Finset.Ico a (a + (d - B)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  push_cast
  refine Finset.sum_congr (by congr 1; omega) fun t _ => ?_
  rw [hwb, if_pos (by omega)]
  have e1 : B + t - B = t := by omega
  have e2 : a + (B + t) = a + t + B := by omega
  rw [e1, e2]
  exact seatBit_eq_indicator R π B hspan (a + t) (by omega)

/-- A list filtered by `x < p` splits at `w + 1 ≤ p`. -/
theorem countP_split_lt (xs : List ℤ) (m p : ℤ) (h : m ≤ p) :
    (xs.filter fun x => decide (x < p)).length =
      (xs.filter fun x => decide (x < m)).length +
        (xs.filter fun x => decide (m ≤ x ∧ x < p)).length := by
  simp only [← List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases h1 : x < m
    · have h2 : x < p := by omega
      have h4 : ¬ m ≤ x := by omega
      simp [h1, h2, h4] at ih ⊢
      omega
    · by_cases h2 : x < p
      · have h4 : m ≤ x := by omega
        simp [h1, h2, h4] at ih ⊢
        omega
      · simp [h1, h2] at ih ⊢
        omega

/-- **The placed count below `p - 1 - B` is the cap count plus the private count.** -/
theorem pc_eq_cap_add_private {N w p : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (hBw : CornerGluing.span D ≤ w) (hwp : w < p)
    (cw : HasPhysicalSquareCutBefore R.diagram (w + 1)) (cp : HasPhysicalSquareCutBefore R.diagram p) :
    placedCount R (CornerGluing.cellSchur D hD.1) (p - 1 - CornerGluing.span D) =
      placedCount R (CornerGluing.cellSchur D hD.1) (w - CornerGluing.span D) +
        privatePlacedCount R (CornerGluing.cellSchur D hD.1) (w + 1)
          (p - 1 - CornerGluing.span D) := by
  have h1 := starts_cap_card_eq_placed (hD := hD) R hR (w := p - 1)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]) (by omega)
  have h2 := starts_cap_card_eq_placed (hD := hD) R hR cw hBw
  have h3 := starts_window_card_eq_privatePlaced (hD := hD) R hR (a := w + 1) (L := p)
    (by omega) cp
  have e : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
  rw [e] at h1
  rw [← h1, ← h2, ← h3]
  exact countP_split_lt _ _ _ (by omega)

/-- **The private count of a late window is the private count of the early window of the
half-turn.** -/
theorem privatePlacedCount_rotate_eq {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {N : ℕ} (R R' : NoTailRead N)
    (hR' : R'.diagram = rotate R.diagram) (hc : IsConnectedSkew R.diagram)
    (hspan : span R.diagram = N + 1) (a w' : ℕ) (haw : a + w' ≤ N + 1) :
    privatePlacedCount R (CornerGluing.cellSchur D hD.1) a (a + w' - CornerGluing.span D) =
      privatePlacedCount R' (CornerGluing.cellSchur D hD.1) (N + 1 - (a + w'))
        (N + 1 - a - CornerGluing.span D) := by
  have h1 := privatePlacedCount_rotate_le (hD := hD) R R' hR' hc hspan a w'
  have hR : R.diagram = rotate R'.diagram := by rw [hR', rotate_rotate]
  have hc' : IsConnectedSkew R'.diagram := by rw [hR']; exact isConnectedSkew_rotate hc
  have hspan' : span R'.diagram = N + 1 := by rw [hR', span_rotate]; exact hspan
  have h2 := privatePlacedCount_rotate_le (hD := hD) R' R hR hc' hspan' (N + 1 - (a + w')) w'
  have e1 : N + 1 - (a + w') + w' - CornerGluing.span D = N + 1 - a - CornerGluing.span D := by
    omega
  have e2 : N + 1 - (N + 1 - (a + w') + w') = a := by omega
  have e3 : N + 1 - (N + 1 - (a + w')) - CornerGluing.span D = a + w' - CornerGluing.span D := by
    omega
  rw [e1, e2, e3] at h2
  exact le_antisymm h1 h2

/-- **The total private counts of the two readings of the mate and of the source agree.**  For the
mate `H` and the source `F` of equal cell function and span `N + 1`, with genuine cuts before
`w + 1` and before `p` in each and in its half-turn, a connected prime `π` of span `B ≤ w`,
`w < p ≤ N + 1`: the private placed counts of the first window `[w + 1, p - 1 - B]` of the two
readings of `H` have the same total as those of the two readings of `F`. -/
theorem private_counts_sum_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur F) {N w p : ℕ} (hwp : w < p) (hpN : p ≤ N + 1)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (cHw : HasPhysicalSquareCutBefore H (w + 1)) (cFw : HasPhysicalSquareCutBefore F (w + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (cFrw : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHp : HasPhysicalSquareCutBefore H p) (cFp : HasPhysicalSquareCutBefore F p)
    (cHrp : HasPhysicalSquareCutBefore (rotate H) p)
    (cFrp : HasPhysicalSquareCutBefore (rotate F) p)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) :
    privatePlacedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) =
    privatePlacedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) := by
  have hr1 := hr_of_cap_products hF hH hwhole (w := w) (by omega) hNF hNH cHw cFw cHrw cFrw
    (hP := hP) hBw
  have hr2 := hr_of_cap_products hF hH hwhole (w := p - 1) (by omega) hNF hNH
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
    (hP := hP) (by omega)
  have e1 := pc_eq_cap_add_private (hD := hP) (oneTailOriginalRead H hH hNH false) hH hBw hwp cHw
    cHp
  have e2 := pc_eq_cap_add_private (hD := hP) (oneTailOriginalRead H hH hNH true)
    (isConnectedSkew_rotate hH) hBw hwp cHrw cHrp
  have e3 := pc_eq_cap_add_private (hD := hP) (oneTailOriginalRead F hF hNF false) hF hBw hwp cFw
    cFp
  have e4 := pc_eq_cap_add_private (hD := hP) (oneTailOriginalRead F hF hNF true)
    (isConnectedSkew_rotate hF) hBw hwp cFrw cFrp
  have e5 : p - 1 - CornerGluing.span P = p - 1 - CornerGluing.span P := rfl
  have hq : w - CornerGluing.span P ≤ p - 1 - CornerGluing.span P := by omega
  rw [e1, e2, e3, e4] at hr2
  omega

/-- **The paired private count of the mate is the sum of the source counts.**  On the grid of a
mate `H` and a source `F` (`N + 1 = M * p + w`, `2 ≤ M`), for a connected prime `π` of span
`B ≤ w` with `B < p - w - 1`, the sum of the placed-prime indicators over the first private window
and over the last private window of the false reading of `H` is the sum of the private placed
counts of the first window of the two readings of `F`.  Together with the equality of the two
source counts (the reflection of the source start lists), this is the paired private count
`first + last = 2n`. -/
theorem private_pair_sum_eq_source {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur F)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hwp : w < p)
    (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) (hBd : CornerGluing.span P < p - w - 1) :
    ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (w + 1) (CornerGluing.span P) k.val +
      ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (w + 1 + (M - 1) * p) (CornerGluing.span P) k.val =
    ((privatePlacedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) : ℕ) : ℤ) := by
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur P hP.1 → span U = CornerGluing.span P := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    exact span_eq_of_cellSchur_eq hU hP (hUπ.trans hPs.symm)
  have cw : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w → HasPhysicalSquareCutBefore X (w + 1) :=
    fun X cx => by simpa using cx.2 0 (by omega)
  have cp : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w → HasPhysicalSquareCutBefore X p :=
    fun X cx => by simpa using cx.1 1 (by omega) (by omega)
  have hpN : p ≤ N + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hsum := private_counts_sum_eq hF hH hwhole hwp hpN hNF hNH (cw _ cH) (cw _ cF) (cw _ cHr)
    (cw _ cFr) (cp _ cH) (cp _ cF) (cp _ cHr) (cp _ cFr) (hP := hP) hBw
  have h1 := windowBit_sum_eq_ppc (oneTailOriginalRead H hH hNH false)
    (CornerGluing.cellSchur P hP.1) (w + 1) (p - w - 1) (CornerGluing.span P) (by omega) hBd hspan
  have h2 := windowBit_sum_eq_ppc (oneTailOriginalRead H hH hNH false)
    (CornerGluing.cellSchur P hP.1) (w + 1 + (M - 1) * p) (p - w - 1) (CornerGluing.span P)
    (by omega) hBd hspan
  rw [h1, h2]
  have hrot := privatePlacedCount_rotate_eq (hD := hP) (oneTailOriginalRead H hH hNH false)
    (oneTailOriginalRead H hH hNH true) (by simp [oneTailOriginalRead]) hH (by simpa [oneTailOriginalRead] using hNH)
    (w + 1 + (M - 1) * p) (p - w - 2) (by
      have : M * p = (M - 1) * p + p := by
        have := Nat.add_mul (M - 1) 1 p
        rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
        exact this
      omega)
  have e1 : w + 1 + (M - 1) * p + (p - w - 1) - 1 - CornerGluing.span P =
      w + 1 + (M - 1) * p + (p - w - 2) - CornerGluing.span P := by omega
  have e2 : N + 1 - (w + 1 + (M - 1) * p + (p - w - 2)) = w + 1 := by
    have : M * p = (M - 1) * p + p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this
    omega
  have e3 : N + 1 - (w + 1 + (M - 1) * p) - CornerGluing.span P = p - 1 - CornerGluing.span P := by
    have : M * p = (M - 1) * p + p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this
    omega
  rw [e1, hrot, e2, e3]
  have e4 : w + 1 + (p - w - 1) - 1 - CornerGluing.span P = p - 1 - CornerGluing.span P := by omega
  rw [e4]
  exact_mod_cast hsum

end SkewRestorationBash
