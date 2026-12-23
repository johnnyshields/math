/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedChangeSpanD
import SkewRestorationBash.Exit.AllEastMarkedChangeSpanLt
import SkewRestorationBash.Exit.BiasEntryEq

/-!
# The marked exclusion of the mixed (c) mate at the owner span, from the primes of larger span

An offset-`d` entry of an adjacent marked change is a numerator over the proper determinant of the
read, of weight below that of the determinant, and the determinant is a product of selected primes.
If the entry is regular at every selected prime it is zero (`entry_eq_of_regular_at_components`).
At the primes of span exactly `d` it is regular (`mixed_marked_change_regular_span_d`), and at those
of span below `d` it is regular (`window_change_regular_of_span_lt`).  What remains is the
regularity at the primes of span above `d`, the premise `hLarger`, which has the same shape as
`hLargerSpans` of `all_east_marked_gradient_of_larger_spans`: one proof of it for an entrance
discharges both chains.

**Conditional on `hLarger` and on the owner data of `mixed_marked_change_regular_span_d`
(`hint`, `hcornerU`); not a delivered closer.**

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **The marked exclusion of the mixed (c) mate at the owner span `d`, from the regularity at the
primes of larger span.** -/
theorem mixed_marked_exclusion_of_larger_spans {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (hint : ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (hcornerU : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨d, by omega⟩)
    (hLarger : (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut d
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), d < CornerGluing.span P →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + d →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
    BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) d := by
  classical
  intro hUp j hj i k hik
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hMp : (M - 1) * p + p = M * p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this.symm
  have hd0 : 0 < d := hdpos
  have hdw : d < w + 1 := by omega
  have hhR : IsConnectedSkew (h false).diagram := by simpa [h, oneTailOriginalRead] using hH
  have hfit : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    omega
  have hshift : ∀ j', p + j' * p = (j' + 1) * p := fun j' => by rw [Nat.add_mul, one_mul, add_comm]
  have hGrid : OrdinaryRibbonGridCuts (h false).diagram M p w := cH
  have ha : ∀ j', j' < M - 1 → (p + j' * p) + (w + 1) ≤ N + 1 := fun j' hj' => by
    rw [hshift]; exact hfit (j' + 1) (by omega)
  have hc0' : ∀ j', j' < M - 1 → HasPhysicalSquareCutBefore (h false).diagram (p + j' * p) := by
    intro j' hj'; rw [hshift]; exact hGrid.1 (j' + 1) (by omega) (by omega)
  have hc1' : ∀ j', j' < M - 1 →
      HasPhysicalSquareCutBefore (h false).diagram ((p + j' * p) + (w + 1)) := by
    intro j' hj'
    rw [hshift]
    have := hGrid.2 (j' + 1) (by omega)
    rwa [show (j' + 1) * p + w + 1 = (j' + 1) * p + (w + 1) by omega] at this
  obtain ⟨Num, hNum, hNw, hNz⟩ := window_entry_form (h false) (ha j (by omega)) (ha (j + 1) hj)
    (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj) (hc1' (j + 1) hj) (hUp j hj) i k hik
  obtain ⟨m, hm, hmw⟩ := properJT_det_weighted (h false)
  obtain ⟨cs, q, hdet, hq, hsel, hne⟩ := properDet_factor (h false)
  by_cases hN0 : Num = 0
  · rw [hNum, hN0]
    simp
  · have hdm : d ≤ m := by
      by_contra hlt
      apply hN0
      apply hNz
      rw [← hm]
      omega
    have hNwt : IsWeightedHomogeneous rawWeight Num (m - (d)) :=
      hNw (m - (d)) (by rw [← hm]; omega)
    have hzero : (0 : CohField) = positiveRawEmbedding
        (originalMap (0 : Lambda) / originalMap (properJT (h false)).det) := by simp
    exact entry_eq_of_regular_at_components (κ := Diagram) Num 0 (properJT (h false)).det
      (a := m - (d)) (m := m) hmw hNwt (isWeightedHomogeneous_zero _ _ _) (by omega) cs q
      hq hdet hsel hNum hzero (by
        intro C hC D hD c' hcD
        by_cases hsp : CornerGluing.span D = d
        · obtain ⟨z, hz⟩ := mixed_marked_change_regular_span_d hχ hW hc hI hph hF hNF hH hs hNH hAE
            hdpos hdlt U hU hspanU hint hcornerU hUp D hD c' hsp j hj i k hik
          exact ⟨z, by rw [hz, sub_zero]⟩
        · rcases lt_or_gt_of_ne hsp with hlt | hgt
          · obtain ⟨z, hz⟩ := window_change_regular_of_span_lt c' (h false) hhR (ha j (by omega))
              (ha (j + 1) hj) (hc0' j (by omega)) (hc1' j (by omega)) (hc0' (j + 1) hj)
              (hc1' (j + 1) hj) (hUp j hj) hlt i k hik
            exact ⟨z, by rw [sub_zero]; exact hz⟩
          · obtain ⟨z, hz⟩ := hLarger hUp D hD c' hgt j hj i k hik
            exact ⟨z, by rw [hz, sub_zero]⟩)

end SkewRestorationBash
