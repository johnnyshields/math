/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMarkedExclusion
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedSame
import SkewRestorationBash.Exit.BalancedOffsetBirthExtract
import SkewRestorationBash.Exit.BalancedOffsetCountsCap
import SkewRestorationBash.Exit.BalancedPlacedReflect
import SkewRestorationBash.Exit.PrivatePairCount
import SkewRestorationBash.CapCountsBridge

/-!
# The mate side of the same-prime marked exclusion: the changing prime and its counts

At an equal-start entrance with a common end prime, let `b` be the greatest nonzero index of the
marked gradient sum, `0 < b`, and suppose the interior marked windows
`A j = noTailWindow (read H false) (p + j p) (w + 1)`, `j + 1 < span D - 1`, have upper support at
most `b` and some adjacent change has a nonzero entry on the offset-`b` diagonal.  This file
extracts, from that entry, the connected prime `P` of span `b` that changes, and its counts.

## Output (`tts_marked_change_counts`)

There are a connected prime `P` of span `b`, a selected coordinate of `P`, and `n`, the number of
copies of `P` with start in the first pin window `[p, p + w - b]` of the false reading of the
source, such that either

* the true reading of the mate carries the larger cap count of `P`
  (`placedCount (read H false) P (w - b) < placedCount (read H true) P (w - b)`) and more than `n`
  copies with start in `[p, p + w - b]` (`n < privatePlacedCount (read H true) P p (p + w - b)`), or
* the same with the two readings exchanged.

`tts_marked_change_cumulative` restates this in cumulative placed counts: with `R_m` the reading of
the larger cap count and `R_p` the other, the cap counts compare, and
`placedCount R_m P (p - 1 - b) + n + 1 ≤ placedCount R_m P (p + w - b)`; the cumulative counts of
the two readings of the mate at `p - 1 - b` and at `w - b` have the same totals as those of the
two readings of the source.

## Steps and the lemma each reuses

* The traces of the family and the grid: `tts_split_marked_traces`,
  `ordinary_one_tail_original_grid`.
* The changing prime: `changing_prime_extraction`, which is stated for an arbitrary read and window
  family and is used here with `a j = p + j p` and width `w + 1`.  Its inputs are the link at `b`
  (the stride-one connection difference is the cap log-gradient at `b`, `TtsEqMarkedLink`) and the
  vanishing of the cap log-gradient above `b`, which follows from the shape of the gradient sum and
  the two outer-stride links (`tts_marked_cap_above_of_shape`, `TtsEqMarkedLinkLast`).
* The orientation and the counts: `balanced_offset_counts_cap`, also stated for an arbitrary
  family.  Its paired window count `first + last = 2 n` is `marked_pair_sum_eq_source`: the last
  pin window of the false reading is the half-turn of the first pin window of the true reading
  (`privatePlacedCount_rotate_eq`), and the two readings of the mate carry the same total as the
  two readings of the source (`marked_window_counts_sum_eq`, from `hr_of_cap_products` at precision
  `p + w` and at precision `p - 1`).
* The cap multiplicities are the placed counts of the cap window `[1, w - b]`
  (`cap_exponents_eq_placed`); the last window is returned to the first window of the other
  reading by `privatePlacedCount_rotate_le`.

## What is private-window specific in `balanced_offset_birth_counts_of_nonzero_at`

Four things, none of them in `changing_prime_extraction` or `balanced_offset_counts_cap`: the
windows `[w + 1 + j p, (j + 1) p - 1]` of width `p - w - 1` written into the statement (hence
`hBd : B < p - w - 1`, which is the width condition and is automatic here, `b < w + 1`); the source
stationarity `hSource` stated for those windows; the traces
`ordinary_balanced_private_traces_at_grid` (replaced by `tts_split_marked_traces`); and the pair
sum `private_pair_sum_eq_source` over a private window (replaced by
`marked_pair_sum_eq_source`).  The wrapper itself is not reused.

## The positions, and what the output does not do

The counts above are in absolute positions of the readings of the mate: a placed copy of `P` at
position `k` has start `k`, and `placedCount R P m` counts the starts `k ≤ m`.  In these positions
the cap window `[1, w - b]` holds exactly the cap count, and the first pin window starts at `p > w`.
So an overfull first pin window cannot be placed at a start `≤ c - 1 - b` (`c` the common reader
start): the first marked window of the mate lies beyond the cap window, and
`no_overfull_below_cap` shows that any claim of `r_m + n + 1` placed copies at positions `≤ w - b`,
with `r_m` the cap count, is false by `placedCount_mono`.  The pair of bounds
`(c - 1 - b) + (B - b) = w - 2 b - 1` is a bound in window-relative offsets.  The source lists
`MarkedSourceLists (w - b)` consumed by `marked_excess_false_of_placed` are lists of absolute starts
of the source, and the literal entrances show they have the form (cap starts at most `w - b`)
followed by (starts at least `p`), so a middle block of `n` starts below `w - b` does not occur
there: see the census below.  Closing the product birth therefore needs a statement of the engine
for the first pin window in absolute positions, whose cutoff is not `w - b`.  This file delivers the
mate side in absolute positions only.

## Census

On the 14 literal equal-start entrances of span 11, period 6, width 5, for every prime class
occurring and every span: the first pin window of the source carries the same number of copies of
the prime in its two readings (23 classes, 18 with a positive count), the counts are constant over
the interior pins, the reflection of the first window of the half-turn is the last window of the
reading, and no start lies in `(w - b, p)`.  At the two entrances with `G ≠ 0` (greatest index
`b = 1`) the prime of span 1 has cap counts `(r_true, r_false) = (1, 0)` and `(0, 1)` and `n = 0`.
In each of the 18 classes with `n > 0`, the starts of the two readings below `w - b + 1` number
exactly the two cap counts, so a source list with the cap counts as lead and `n` further starts
below `w - b` would need `2 n` more than exist.

## Hypotheses carried by name

* `hlinkb` and `hAbove`: the link of the stride-one connection difference to the cap log-gradient,
  at the active index and above it.  `TtsEqMarkedLink` and `TtsEqMarkedLinkLast` are premises, not
  proved for a general mate (verified for `H = F`).
* `hsrcEq`: the two readings of the source carry the same number of copies of `P` in the first pin
  window.  Verified at the literal entrances for every prime class; the paper's sentence is that
  the two source middle sequences, in their own readings, are complete reflections.

Everything else is proved.  Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The placed count is monotone in the position bound. -/
theorem placedCount_mono {N : ℕ} (R : NoTailRead N) (π : Lambda) {x m : ℕ} (hxm : x ≤ m) :
    placedCount R π x ≤ placedCount R π m := by
  classical
  unfold placedCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨by omega, hk.2⟩

/-- **No overfull count below the cap window.**  The placed count at a bound at most `w - b` is
at most the cap count, so `r + n + 1` placed copies at such a bound, with `r` the cap count, do not
occur. -/
theorem no_overfull_below_cap {N : ℕ} (R : NoTailRead N) (π : Lambda) {w b x r n : ℕ}
    (hx : x ≤ w - b) (hr : r = placedCount R π (w - b)) (h : r + n + 1 ≤ placedCount R π x) :
    False := by
  have := placedCount_mono R π hx
  omega

/-- **The placed count below `p + w - b` is the count below `p - 1 - b` plus the pin-window
count.** -/
theorem placedCount_window_split {N p w : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (hbp : CornerGluing.span D ≤ p - 1) (hp : 1 ≤ p)
    (cw : HasPhysicalSquareCutBefore R.diagram p)
    (cp : HasPhysicalSquareCutBefore R.diagram (p + w + 1)) :
    placedCount R (CornerGluing.cellSchur D hD.1) (p + w - CornerGluing.span D) =
      placedCount R (CornerGluing.cellSchur D hD.1) (p - 1 - CornerGluing.span D) +
        privatePlacedCount R (CornerGluing.cellSchur D hD.1) p (p + w - CornerGluing.span D) := by
  have := pc_eq_cap_add_private (hD := hD) R hR (w := p - 1) (p := p + w + 1) hbp (by omega)
    (by rwa [Nat.sub_add_cancel hp]) cp
  have e1 : p + w + 1 - 1 - CornerGluing.span D = p + w - CornerGluing.span D := by omega
  have e2 : p - 1 + 1 = p := by omega
  rw [e1, e2] at this
  exact this

/-- **The pin-window counts of the mate and of the source have equal totals.** -/
theorem marked_window_counts_sum_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur F) {N w p : ℕ} (hwp : w < p) (hpN : p + w ≤ N)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (cHw : HasPhysicalSquareCutBefore H (p + w + 1))
    (cFw : HasPhysicalSquareCutBefore F (p + w + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (p + w + 1))
    (cFrw : HasPhysicalSquareCutBefore (rotate F) (p + w + 1))
    (cHp : HasPhysicalSquareCutBefore H p) (cFp : HasPhysicalSquareCutBefore F p)
    (cHrp : HasPhysicalSquareCutBefore (rotate H) p)
    (cFrp : HasPhysicalSquareCutBefore (rotate F) p)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) :
    privatePlacedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) =
    privatePlacedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) := by
  have hp0 : 1 ≤ p := by omega
  have hr1 := hr_of_cap_products hF hH hwhole (w := p + w) hpN hNF hNH
    (by simpa [Nat.add_assoc] using cHw) (by simpa [Nat.add_assoc] using cFw)
    (by simpa [Nat.add_assoc] using cHrw) (by simpa [Nat.add_assoc] using cFrw)
    (hP := hP) (by omega)
  have hr2 := hr_of_cap_products hF hH hwhole (w := p - 1) (by omega) hNF hNH
    (by rwa [Nat.sub_add_cancel hp0]) (by rwa [Nat.sub_add_cancel hp0])
    (by rwa [Nat.sub_add_cancel hp0]) (by rwa [Nat.sub_add_cancel hp0])
    (hP := hP) (by omega)
  have key : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cw : HasPhysicalSquareCutBefore R.diagram p)
      (cp : HasPhysicalSquareCutBefore R.diagram (p + w + 1)),
      placedCount R (CornerGluing.cellSchur P hP.1) (p + w - CornerGluing.span P) =
        placedCount R (CornerGluing.cellSchur P hP.1) (p - 1 - CornerGluing.span P) +
          privatePlacedCount R (CornerGluing.cellSchur P hP.1) p
            (p + w - CornerGluing.span P) :=
    fun R hR cw cp => placedCount_window_split (hD := hP) R hR (by omega) hp0 cw cp
  have e1 := key (oneTailOriginalRead H hH hNH false) hH cHp cHw
  have e2 := key (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH) cHrp cHrw
  have e3 := key (oneTailOriginalRead F hF hNF false) hF cFp cFw
  have e4 := key (oneTailOriginalRead F hF hNF true) (isConnectedSkew_rotate hF) cFrp cFrw
  omega


/-- **The paired pin-window count of the mate is the sum of the source pin-window counts.**  The
first and the last interior pin window of the false reading of the mate. -/
theorem marked_pair_sum_eq_source {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur F)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hwp : w < p)
    (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) (hBd : CornerGluing.span P < w + 1) :
    ∑ k : Fin (w + 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) p (CornerGluing.span P) k.val +
      ∑ k : Fin (w + 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (p + (M - 1 - 1) * p) (CornerGluing.span P) k.val =
    ((privatePlacedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) +
      privatePlacedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        p (p + w - CornerGluing.span P) : ℕ) : ℤ) := by
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur P hP.1 → span U = CornerGluing.span P := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    exact span_eq_of_cellSchur_eq hU hP (hUπ.trans hPs.symm)
  have hMp : M * p = (M - 1) * p + p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this
  have hMp2 : (M - 1) * p = (M - 1 - 1) * p + p := by
    have := Nat.add_mul (M - 1 - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M - 1), one_mul] at this
    exact this
  have cw : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w →
      HasPhysicalSquareCutBefore X (p + w + 1) := fun X cx => by
    have := cx.2 1 (by omega)
    rwa [Nat.one_mul, Nat.add_assoc] at this
  have cp : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w → HasPhysicalSquareCutBefore X p :=
    fun X cx => by simpa using cx.1 1 (by omega) (by omega)
  have hpN : p + w ≤ N := by
    have : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  have hsum := marked_window_counts_sum_eq hF hH hwhole hwp hpN hNF hNH (cw _ cH) (cw _ cF)
    (cw _ cHr) (cw _ cFr) (cp _ cH) (cp _ cF) (cp _ cHr) (cp _ cFr) (hP := hP) hBw
  have h1 := windowBit_sum_eq_ppc (oneTailOriginalRead H hH hNH false)
    (CornerGluing.cellSchur P hP.1) p (w + 1) (CornerGluing.span P) (by omega) hBd hspan
  have h2 := windowBit_sum_eq_ppc (oneTailOriginalRead H hH hNH false)
    (CornerGluing.cellSchur P hP.1) (p + (M - 1 - 1) * p) (w + 1) (CornerGluing.span P)
    (by omega) hBd hspan
  rw [h1, h2]
  have hrot := privatePlacedCount_rotate_eq (hD := hP) (oneTailOriginalRead H hH hNH false)
    (oneTailOriginalRead H hH hNH true) (by simp [oneTailOriginalRead]) hH
    (by simpa [oneTailOriginalRead] using hNH) (p + (M - 1 - 1) * p) w (by omega)
  have e1 : p + (M - 1 - 1) * p + (w + 1) - 1 - CornerGluing.span P =
      p + (M - 1 - 1) * p + w - CornerGluing.span P := by omega
  have e2 : N + 1 - (p + (M - 1 - 1) * p + w) = p := by omega
  have e3 : N + 1 - (p + (M - 1 - 1) * p) - CornerGluing.span P = p + w - CornerGluing.span P := by
    omega
  have e4 : p + (w + 1) - 1 - CornerGluing.span P = p + w - CornerGluing.span P := by omega
  rw [e1, hrot, e2, e3, e4]
  exact_mod_cast hsum

/-- **The counts of the changing prime of an adjacent marked change.** -/
theorem tts_marked_change_counts {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {b : ℕ} (hb0 : 0 < b) (hbw : b ≤ χ.ω.width)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hlinkb : noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) b 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) b 0 =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨b, by omega⟩)
    (hAbove : ∀ q (hq : q < χ.ω.width + 1), b < q →
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨q, hq⟩ = 0)
    (hUpper : ∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut b
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)))
    (hnz : ∃ j, j + 1 < span χ.D - 1 ∧ ∃ i k : Fin (χ.ω.width + 1), k.val = i.val + b ∧
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k ≠ 0)
    (hsrcEq : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P),
      CornerGluing.span P = b →
      privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P) =
        privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P)) :
    ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP) (n : ℕ), CornerGluing.span P = b ∧
      n = privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P) ∧
      ((placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) <
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH true)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - b)) ∨
      (placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) <
        placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - b))) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hbd : b < w + 1 := by omega
  have hfit : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    have h2 : (M - 1) * p + p = M * p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this.symm
    omega
  have hshift : ∀ j', p + j' * p = (j' + 1) * p := fun j' => by rw [Nat.add_mul, one_mul, add_comm]
  have hGrid : OrdinaryRibbonGridCuts (h false).diagram M p w := cH
  have ha : ∀ j', j' < M - 1 → (p + j' * p) + (w + 1) ≤ N + 1 := fun j' hj' => by
    rw [hshift]; exact hfit (j' + 1) (by omega)
  have ha0 : ∀ j', j' < M - 1 → 0 < p + j' * p := fun j' _ => by omega
  have hc0' : ∀ j', j' < M - 1 → HasPhysicalSquareCutBefore (h false).diagram (p + j' * p) := by
    intro j' hj'; rw [hshift]; exact hGrid.1 (j' + 1) (by omega) (by omega)
  have hc1' : ∀ j', j' < M - 1 →
      HasPhysicalSquareCutBefore (h false).diagram ((p + j' * p) + (w + 1)) := by
    intro j' hj'
    rw [hshift]
    have := hGrid.2 (j' + 1) (by omega)
    rwa [show (j' + 1) * p + w + 1 = (j' + 1) * p + (w + 1) by omega] at this
  have hhR : IsConnectedSkew (h false).diagram := by simpa [h, oneTailOriginalRead] using hH
  have obs := tts_split_marked_traces hχ hW hI hF hNF hH hs hNH hsrc
  obtain ⟨P, hP, c, hspan, j, k, hne⟩ := changing_prime_extraction (M := M - 1) (w' := w)
    (w := w) (B := b) (h false) hhR (fun j' => p + j' * p) ha ha0 hc0' hc1' hb0 hbd hbw
    (fun u q => noTailConnection (h false) (u * p) q 0 - noTailConnection (h true) (u * p) q 0)
    obs hUpper (OneTailActualCap.ofCut H w hd₀).physicalBoard
    (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard hlinkb hAbove hnz
  subst hspan
  set π := CornerGluing.cellSchur P hP.1 with hπdef
  -- the source count and the paired count
  have hsF := hsrcEq P hP rfl
  set n := privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) π p
    (p + w - CornerGluing.span P) with hn
  have hpair := marked_pair_sum_eq_source (F := χ.ω.compose χ.D) (H := H) (N := N) (M := M)
    (p := p) (w := w) hF hH hs.symm hNF hNH hN hwp hM cF cFr cH cHr (P := P) (hP := hP)
    (by omega) (by omega)
  have hPair : windowCount (h false) π (p + 0 * p) (CornerGluing.span P) w +
      windowCount (h false) π (p + (M - 1 - 1) * p) (CornerGluing.span P) w = 2 * (n : ℤ) := by
    unfold windowCount
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [hpair]
    rw [← hsF]
    push_cast
    ring
  obtain ⟨rK, rL, K', L', hK, hKn, hL, hLn, hcase⟩ := balanced_offset_counts_cap (D := P) (hD := hP)
    c (N := N) (M := M - 1) (w' := w) (w := w) (h false) hhR (fun j' => p + j' * p) ha ha0 hc0'
    hc1' (by omega) (fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0) obs hUpper
    (OneTailActualCap.ofCut H w hd₀).physicalBoard
    (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard ⟨CornerGluing.span P, by omega⟩
    (by simpa using c.span_eq) hlinkb ⟨j, k, hne⟩ (n : ℤ) hPair
  obtain ⟨hrK, hrL⟩ := cap_exponents_eq_placed (hP := hP) hH hNH hd₀ hd₁ hbw hK hKn hL hLn
  refine ⟨P, hP, c, n, rfl, rfl, ?_⟩
  have hRfd : (h false).diagram = H := by simp [h, oneTailOriginalRead]
  have hRtd : (h true).diagram = rotate (h false).diagram := by simp [h, oneTailOriginalRead]
  have hcRf : IsConnectedSkew (h false).diagram := hhR
  have hspRf : span (h false).diagram = N + 1 := by rw [hRfd]; exact hNH
  rw [← hrK, ← hrL]
  rcases hcase with ⟨hlt, hn1, -⟩ | ⟨hlt, hn1, -⟩
  · right
    refine ⟨hlt, ?_⟩
    have e1 : p + 0 * p + w - CornerGluing.span P = p + w - CornerGluing.span P := by simp
    simp only [Nat.zero_mul, Nat.add_zero] at hn1
    exact_mod_cast hn1
  · left
    refine ⟨hlt, ?_⟩
    have hle := privatePlacedCount_rotate_le (D := P) (hD := hP) (h false) (h true) hRtd hcRf hspRf
      (p + (M - 1 - 1) * p) w
    have hMp : M * p = (M - 1) * p + p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this
    have hMp2 : (M - 1) * p = (M - 1 - 1) * p + p := by
      have := Nat.add_mul (M - 1 - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M - 1), one_mul] at this
      exact this
    have e1 : N + 1 - (p + (M - 1 - 1) * p + w) = p := by omega
    have e2 : N + 1 - (p + (M - 1 - 1) * p) - CornerGluing.span P =
        p + w - CornerGluing.span P := by omega
    rw [e1, e2] at hle
    have : (n : ℤ) < ((privatePlacedCount (h true) π p (p + w - CornerGluing.span P) : ℕ) : ℤ) :=
      lt_of_lt_of_le hn1 (by exact_mod_cast hle)
    exact_mod_cast this


/-- **The last-stride link.**  At every index `1 ≤ q ≤ w` the connection difference of the mate at
the last outer stride `(M - 1 - 1) p` is the log-gradient of the ratio of the determinants of its
two actual caps, as at stride one (`TtsEqMarkedLink`).  A premise: it is not asserted as a theorem
here, and holds for `H = F` at the literal entrances. -/
def TtsEqMarkedLinkLast (H : Diagram) (hH : IsConnectedSkew H) {N : ℕ} (hNH : span H = N + 1)
    (p M w : ℕ) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1)) : Prop :=
  ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqw : q ≤ w),
    noTailConnection (oneTailOriginalRead H hH hNH false) ((M - 1 - 1) * p) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) ((M - 1 - 1) * p) q 0 =
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard ⟨q, by omega⟩

/-- **The cap log-gradient vanishes above the greatest index of the gradient sum.**  The gradient
sum is the sum of the two outer-stride connection differences, so with both links it is twice the
cap log-gradient. -/
theorem tts_marked_cap_above_of_shape {H : Diagram} {hH : IsConnectedSkew H} {N : ℕ}
    {hNH : span H = N + 1} {p M w b : ℕ} {hd₀ : HasPhysicalSquareCutBefore H (w + 1)}
    {hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1)}
    (hshape : ∀ q, b < q → TtsMarkedGradSum H hH hNH p M q = 0)
    (hl₁ : TtsEqMarkedLink H hH hNH p w hd₀ hd₁)
    (hlL : TtsEqMarkedLinkLast H hH hNH p M w hd₀ hd₁) :
    ∀ q (hq : q < w + 1), b < q →
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard ⟨q, hq⟩ = 0 := by
  intro q hq hbq
  have h := hshape q hbq
  unfold TtsMarkedGradSum at h
  rw [hl₁ q (by omega) (by omega), hlL q (by omega) (by omega)] at h
  have h2 : (2 : CohField) * capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard ⟨q, by omega⟩ = 0 := by
    rw [two_mul]; exact h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **One orientation of the mate-side data, in cumulative placed counts.**  The reading `Rm` has
the larger cap count, and at least `n + 1` copies with start in the first pin window beyond the
copies below the window. -/
def MarkedMateSide {N : ℕ} (Rm Rp : NoTailRead N) (π : Lambda) (p w b n : ℕ) : Prop :=
  placedCount Rp π (w - b) < placedCount Rm π (w - b) ∧
    placedCount Rm π (p - 1 - b) + n + 1 ≤ placedCount Rm π (p + w - b)

/-- **The mate-side data of an adjacent marked change, in cumulative placed counts.** -/
theorem tts_marked_change_cumulative {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hsrc : TtsSourceMarkedConst χ hF hNF)
    {b : ℕ} (hb0 : 0 < b) (hbw : b ≤ χ.ω.width)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hlinkb : noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) b 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) b 0 =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨b, by omega⟩)
    (hAbove : ∀ q (hq : q < χ.ω.width + 1), b < q →
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨q, hq⟩ = 0)
    (hUpper : ∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut b
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)))
    (hnz : ∃ j, j + 1 < span χ.D - 1 ∧ ∃ i k : Fin (χ.ω.width + 1), k.val = i.val + b ∧
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k ≠ 0)
    (hsrcEq : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P),
      CornerGluing.span P = b →
      privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P) =
        privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P)) :
    ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP) (n : ℕ), CornerGluing.span P = b ∧
      n = privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat
          (χ.ω.period.toNat + χ.ω.width - CornerGluing.span P) ∧
      placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) +
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (χ.ω.width - b) =
      placedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) (χ.ω.width - b) +
        placedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          (CornerGluing.cellSchur P hP.1) (χ.ω.width - b) ∧
      placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (χ.ω.period.toNat - 1 - b) +
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (χ.ω.period.toNat - 1 - b) =
      placedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          (CornerGluing.cellSchur P hP.1) (χ.ω.period.toNat - 1 - b) +
        placedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          (CornerGluing.cellSchur P hP.1) (χ.ω.period.toNat - 1 - b) ∧
      (MarkedMateSide (oneTailOriginalRead H hH hNH true) (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat χ.ω.width b n ∨
        MarkedMateSide (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
          (CornerGluing.cellSchur P hP.1) χ.ω.period.toNat χ.ω.width b n) := by
  classical
  obtain ⟨P, hP, c, n, hspan, hn, hcase⟩ := tts_marked_change_counts hχ hW hI hF hNF hH hs hNH hsrc
    hb0 hbw hd₀ hd₁ hlinkb hAbove hUpper hnz hsrcEq
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  subst hspan
  set p := χ.ω.period.toNat with hpdef
  set w := χ.ω.width with hwdef
  have hp0 : 1 ≤ p := by omega
  have cp : ∀ X : Diagram, OrdinaryRibbonGridCuts X (span χ.D) p w →
      HasPhysicalSquareCutBefore X p := fun X cx => by
    simpa using cx.1 1 (by omega) (by omega)
  have cw : ∀ X : Diagram, OrdinaryRibbonGridCuts X (span χ.D) p w →
      HasPhysicalSquareCutBefore X (p + w + 1) := fun X cx => by
    have := cx.2 1 (by omega)
    rwa [Nat.one_mul, Nat.add_assoc] at this
  have cw0 : ∀ X : Diagram, OrdinaryRibbonGridCuts X (span χ.D) p w →
      HasPhysicalSquareCutBefore X (w + 1) := fun X cx => by simpa using cx.2 0 (by omega)
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have hwN : w ≤ N := by
    have : 0 < span χ.D * p := Nat.mul_pos (by omega) (by omega)
    omega
  have hr1 := hr_of_cap_products hF hH hs.symm (w := w) hwN hNF hNH (cw0 _ cH) (cw0 _ cF)
    (cw0 _ cHr) (cw0 _ cFr) (hP := hP) hbw
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hr2 := hr_of_cap_products hF hH hs.symm (w := p - 1) (by omega) hNF hNH
    (by rw [Nat.sub_add_cancel hp0]; exact cp _ cH) (by rw [Nat.sub_add_cancel hp0]; exact cp _ cF)
    (by rw [Nat.sub_add_cancel hp0]; exact cp _ cHr)
    (by rw [Nat.sub_add_cancel hp0]; exact cp _ cFr) (hP := hP) (by omega)
  refine ⟨P, hP, c, n, rfl, hn, hr1, hr2, ?_⟩
  have hsplit : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cw : HasPhysicalSquareCutBefore R.diagram p)
      (cp' : HasPhysicalSquareCutBefore R.diagram (p + w + 1)),
      placedCount R (CornerGluing.cellSchur P hP.1) (p + w - CornerGluing.span P) =
        placedCount R (CornerGluing.cellSchur P hP.1) (p - 1 - CornerGluing.span P) +
          privatePlacedCount R (CornerGluing.cellSchur P hP.1) p
            (p + w - CornerGluing.span P) :=
    fun R hR cw cp' => placedCount_window_split (hD := hP) R hR (by omega) hp0 cw cp'
  rcases hcase with ⟨hlt, hn1⟩ | ⟨hlt, hn1⟩
  · left
    refine ⟨hlt, ?_⟩
    have := hsplit (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH) (cp _ cHr)
      (cw _ cHr)
    omega
  · right
    refine ⟨hlt, ?_⟩
    have := hsplit (oneTailOriginalRead H hH hNH false) hH (cp _ cH) (cw _ cH)
    omega

end SkewRestorationBash
