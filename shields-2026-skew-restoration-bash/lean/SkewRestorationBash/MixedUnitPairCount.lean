/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirth
import SkewRestorationBash.MixedUnitCapCount
import SkewRestorationBash.Exit.PrivatePairCount

/-!
# The paired private unit counts of the mate against those of the source

The scalar-unit counterpart of `private_pair_sum_eq_source`.  The unit starts below the period `p`
are the cap starts in `[1, w]` and the starts of the first private window `[w + 1, p - 1]`.  The
cap totals of the mate and of the source agree at the precision `w + 1` and at the precision `p`
(`unit_cap_count_sum_eq`), so the private totals of the two readings agree
(`unit_private_sum_eq`).  The last private window of a reading is the first private window of the
other (`unit_rotate_window_count`), so on the grid the sum of the unit counts of the first and last
private windows of the mate is the private total of the two readings of the source
(`unit_window_pair_eq_source`), which is twice the first private count of one reading as soon as
the two private counts of the source agree (`unit_pair_count_eq`): the hypothesis `hPair` of
`mixed_unit_excluded_of_data`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The total private unit counts of the two readings of the mate and of the source agree.** -/
theorem unit_private_sum_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur F) {N w p : ℕ} (hwp : w < p) (hpN : p ≤ N + 1)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (cHw : HasPhysicalSquareCutBefore H (w + 1)) (cFw : HasPhysicalSquareCutBefore F (w + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (cFrw : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHp : HasPhysicalSquareCutBefore H p) (cFp : HasPhysicalSquareCutBefore F p)
    (cHrp : HasPhysicalSquareCutBefore (rotate H) p)
    (cFrp : HasPhysicalSquareCutBefore (rotate F) p) :
    unitPrivLen p w (mixedUnitStarts (rotate H)) + unitPrivLen p w (mixedUnitStarts H) =
      unitPrivLen p w (mixedUnitStarts (rotate F)) + unitPrivLen p w (mixedUnitStarts F) := by
  have hp1 : p - 1 + 1 = p := by omega
  have h1 := unit_cap_count_sum_eq hF hH hwhole (w := w) (by omega) hNF hNH cHw cFw cHrw cFrw
  have h2 := unit_cap_count_sum_eq hF hH hwhole (w := p - 1) (by omega) hNF hNH
    (by rwa [hp1]) (by rwa [hp1]) (by rwa [hp1]) (by rwa [hp1])
  have hsplit (L : List ℤ) : unitCapLen (p - 1) L = unitCapLen w L + unitPrivLen p w L := by
    unfold unitCapLen unitPrivLen
    have e : (((p - 1 : ℕ) : ℤ) + 1) = (p : ℤ) := by omega
    rw [e]
    have := countP_split_lt L ((w : ℤ) + 1) (p : ℤ) (by omega)
    exact this
  rw [hsplit, hsplit, hsplit, hsplit] at h2
  omega

/-- **The paired window counts of the mate are the private totals of the source.**  On the grid
`N + 1 = M p + w`, the unit counts of the first and last private windows of the false reading of
the mate add to the private unit totals of the two readings of the source. -/
theorem unit_window_pair_eq_source {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur F)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hwp : w < p)
    (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w) :
    windowListCount (mixedUnitStarts H) (w + 1 + 0 * p) (p - w - 1) +
      windowListCount (mixedUnitStarts H) (w + 1 + (M - 1) * p) (p - w - 1) =
    unitPrivLen p w (mixedUnitStarts (rotate F)) + unitPrivLen p w (mixedUnitStarts F) := by
  have cw : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w → HasPhysicalSquareCutBefore X (w + 1) :=
    fun X cx => by simpa using cx.2 0 (by omega)
  have cp : ∀ X : Diagram, OrdinaryRibbonGridCuts X M p w → HasPhysicalSquareCutBefore X p :=
    fun X cx => by simpa using cx.1 1 (by omega) (by omega)
  have hpN : p ≤ N + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hsum := unit_private_sum_eq hF hH hwhole hwp hpN hNF hNH (cw _ cH) (cw _ cF) (cw _ cHr)
    (cw _ cFr) (cp _ cH) (cp _ cF) (cp _ cHr) (cp _ cFr)
  have hrot := unit_rotate_window_count hH (M := M) (P := p) (w := w) (by omega) hwp
    (hNH.trans hN)
  have e1 := unit_priv_len_eq_window H hwp
  have e2 := unit_priv_len_eq_window (rotate H) hwp
  omega

/-- **The paired private count of the mate is twice the first private count of the reflected
source**, given that the two private counts of the source agree. -/
theorem unit_pair_count_eq {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur F)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hwp : w < p)
    (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hpriv : unitPrivLen p w (mixedUnitStarts F) = unitPrivLen p w (mixedUnitStarts (rotate F))) :
    windowListCount (mixedUnitStarts H) (w + 1 + 0 * p) (p - w - 1) +
      windowListCount (mixedUnitStarts H) (w + 1 + (M - 1) * p) (p - w - 1) =
    2 * unitPrivLen p w (mixedUnitStarts (rotate F)) := by
  rw [unit_window_pair_eq_source hF hH hwhole hNF hNH hN hwp hM cF cFr cH cHr, hpriv]
  ring

end SkewRestorationBash
