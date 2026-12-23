/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SourceStartLists
import SkewRestorationBash.CapMultiplicityPlaced
import SkewRestorationBash.WindowCounts
import SkewRestorationBash.BalancedReadingBridge

/-!
# The product-birth data of a changing prime, from the cap and private counts

Given the source windows of the two readings of the source (`SourceStartLists`), the placed counts
of the two readings of the mate in its cap window and first private window, the paired cap
determinant product, and the private count of the source, one of the two orientations of
`BalancedBirthSide` holds.

**Inputs, as hypotheses.**  The paired cap determinant product `hr`, the private count `hn`, the
paired private count and the changing indicator that gives `hcounts`, and the grid data.  The cap
relation of the head windows is `ordinary_cap_head_suffix`, consumed by `SourceStartLists`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **One orientation of the product birth from the bounds.** -/
theorem balanced_birth_side_core {N : ℕ} {F H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (c : SelectedCoordinate P hP) {p w : ℕ}
    (W : MixedSourceBirthWindows (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ))
    (hmin : selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2) = W.minus)
    (hplus : selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2) = W.plus)
    {rm rp n : ℕ}
    (hbound : BalancedPlacementBounds (oneTailOriginalRead H hH hNH true)
      (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1) p w
      (CornerGluing.span P) rm rp n)
    (hB0 : 0 < CornerGluing.span P) (hBw : CornerGluing.span P ≤ w) (hwp : w < p)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < rm + n + 1 + rp)
    (hspan : (p - 1 - CornerGluing.span P) + (w - CornerGluing.span P) < span F) :
    BalancedBirthSide F H hH hNH (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := placement_of_bounds hB0 hBw hwp hbound
  refine ⟨P, hP, c, W, rm + n + 1, rp, p - 1 - CornerGluing.span P, w - CornerGluing.span P,
    rfl, by omega, hmin, hplus, hover, h1, Or.inr ?_, ?_, hspan⟩
  · exact h2
  · exact_mod_cast h3

open Classical in
/-- **The product-birth data of a changing prime, from the counts.** -/
theorem balanced_birth_side_of_counts {N M p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hM : 2 ≤ M) (hwp : w < p)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (c : SelectedCoordinate P hP) (hB0 : 0 < CornerGluing.span P)
    (hBw : CornerGluing.span P ≤ w)
    (hL : SourceStartLists (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2))
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)))
    (cwF : HasPhysicalSquareCutBefore F (w + 1)) (cpF : HasPhysicalSquareCutBefore F p)
    (cwR : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cpR : HasPhysicalSquareCutBefore (rotate F) p)
    (n : ℕ)
    (hn : n = privatePlacedCount (oneTailOriginalRead F hF hNF false)
      (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P))
    (hr : placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) +
      placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) =
      placedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) +
      placedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P))
    (hcounts :
      (placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (w - CornerGluing.span P) <
        placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (w - CornerGluing.span P) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P)) ∨
      (placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (w - CornerGluing.span P) <
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (w - CornerGluing.span P) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH true)
          (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P))) :
    BalancedBirthSide F H hH hNH (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ) ∨
      BalancedBirthSide (rotate F) (rotate H) (isConnectedSkew_rotate hH)
        (span_rotate.trans hNH) (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ) := by
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  have hNFr : span (rotate F) = N + 1 := span_rotate.trans hNF
  set Rf := oneTailOriginalRead F hF hNF false with hRfdef
  set Rr := oneTailOriginalRead F hF hNF true with hRrdef
  have hRf : Rf.diagram = F := rfl
  have hRr : Rr.diagram = rotate F := rfl
  set π := CornerGluing.cellSchur P hP.1 with hπdef
  set B := CornerGluing.span P with hBdef
  let Lm := selectedNativeBirthStarts (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2)
  let Lp := selectedNativeBirthStarts (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)
  -- lengths of the segments
  have lenCapM : (Lm.filter fun x => decide (x < (w : ℤ) + 1)).length = placedCount Rr π (w - B) :=
    starts_cap_card_eq_placed (hD := hP) Rr hFr cwR hBw
  have lenCapP : (Lp.filter fun x => decide (x < (w : ℤ) + 1)).length = placedCount Rf π (w - B) :=
    starts_cap_card_eq_placed (hD := hP) Rf hF cwF hBw
  have lenPrivP : (Lp.filter fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ))).length =
      privatePlacedCount Rf π (w + 1) (p - 1 - B) := by
    have := starts_window_card_eq_privatePlaced (hD := hP) Rf hF (a := w + 1) (L := p)
      (by omega) cpF
    rw [← this]
    congr 2
  have lenPriv : (Lm.filter fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ))).length =
      (Lp.filter fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ))).length := by
    have := congrArg List.length hL.priv
    rw [mixed_birth_reflect_length] at this
    exact this.symm
  have hspan : (p - 1 - B) + (w - B) < N + 1 := by
    have : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  obtain ⟨W, hm, hpl, hcM, hcP, hpM⟩ := hL.windows
  obtain ⟨W', hm', hpl', hcM', hcP', hpM'⟩ := hL.symm.windows
  rcases hcounts with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the reading `rotate H` ... the false reading of `H` carries the larger cap count
    right
    have hmin : selectedNativeBirthStarts (hD := hP) (SkewRibbonPeriod.toCornerProfile
        (cellProfile (rotate (rotate F))).2) = W'.minus := by
      rw [rotate_rotate]; exact hm'
    refine balanced_birth_side_core (isConnectedSkew_rotate hH) (span_rotate.trans hNH) c W' hmin hpl'
      (rm := placedCount (oneTailOriginalRead H hH hNH false) π (w - B))
      (rp := placedCount (oneTailOriginalRead H hH hNH true) π (w - B)) (n := n) ?_ hB0 hBw hwp
      ?_ (by rw [span_rotate, hNF]; exact hspan)
    · rw [oneTailOriginalRead_rotate_true hH hNH, oneTailOriginalRead_rotate_false hH hNH]
      exact ⟨le_rfl, h2, le_rfl⟩
    · rw [hcM', hcP', hpM']
      rw [lenCapP, lenCapM, lenPrivP, ← hn]
      omega
  · left
    refine balanced_birth_side_core hH hNH c W hm hpl
      (rm := placedCount (oneTailOriginalRead H hH hNH true) π (w - B))
      (rp := placedCount (oneTailOriginalRead H hH hNH false) π (w - B)) (n := n) ?_ hB0 hBw hwp
      ?_ (by rw [hNF]; exact hspan)
    · exact ⟨le_rfl, h2, le_rfl⟩
    · rw [hcM, hcP, hpM]
      rw [lenCapP, lenCapM, lenPriv, lenPrivP, ← hn]
      omega

end SkewRestorationBash
