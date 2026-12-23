/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastMarkedExclusionOfSpans
import SkewRestorationBash.Exit.RawEntryRegularSpanLt

/-!
# Offset-`d` entries of an adjacent marked change are regular at the primes of span below `d`

An offset-`d` entry of the change between two marked windows is the difference of two raw private
entries at offset `d` (`ordinary_balanced_actual_raw_diagonal`).  At a selected prime of span below
`d` each is regular (`ordinary_private_raw_regular_of_span_lt`).  So the regularity premise of
`all_east_marked_gradient_of_other_spans` is needed only for the primes of span above `d`.

**Conditional on `hLargerSpans`, and not a delivered closer**: the regularity at the selected
primes of span above `d`, of the offset-`d` entries of an adjacent marked change.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **An offset-`d` entry of a change of two windows of one read, at a prime of span below `d`.** -/
theorem window_change_regular_of_span_lt {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {N : ℕ} (H : NoTailRead N)
    (hH : IsConnectedSkew H.diagram) {w a b : ℕ} (ha : a + (w + 1) ≤ N + 1)
    (hb : b + (w + 1) ≤ N + 1)
    (a₀ : HasPhysicalSquareCutBefore H.diagram a)
    (a₁ : HasPhysicalSquareCutBefore H.diagram (a + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore H.diagram b)
    (b₁ : HasPhysicalSquareCutBefore H.diagram (b + (w + 1))) {B : ℕ}
    (hcut : BalancedPrivateUpperCut B (noTailWindow H b (w + 1) - noTailWindow H a (w + 1)))
    (hspan : CornerGluing.span D < B) (i k : Fin (w + 1)) (hik : k.val = i.val + B) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
      (noTailWindow H b (w + 1) - noTailWindow H a (w + 1)) i k := by
  obtain ⟨-, hd⟩ := ordinary_balanced_actual_raw_diagonal H ha hb a₀ a₁ b₀ b₁ hcut
  rw [hd i k hik]
  obtain ⟨z₂, hz₂⟩ := ordinary_private_raw_regular_of_span_lt c H hH (strideWindow hb i)
    (strideWindow hb k) (by change b + i.val + _ < b + k.val; omega)
  obtain ⟨z₁, hz₁⟩ := ordinary_private_raw_regular_of_span_lt c H hH (strideWindow ha i)
    (strideWindow ha k) (by change a + i.val + _ < a + k.val; omega)
  exact ⟨z₂ - z₁, by rw [map_sub, hz₂, hz₁]; rfl⟩

-- The elaborated terms of the entrance bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **`AllEastMarkedGradient`, conditional on the regularity at the primes of span above `d`.** -/
theorem all_east_marked_gradient_of_larger_spans
    (hLargerSpans : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ),
      AllEastEntrance H χ s₀ N → ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1),
        3 ≤ span χ.D → ∀ (c : Fin (χ.ω.width + 1)),
        (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
          BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
        (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut (χ.ω.width - c.val)
          (noTailWindow (oneTailOriginalRead H hH hNH false)
              (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false)
              (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
        ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
          (cS : SelectedCoordinate P hP), χ.ω.width - c.val < CornerGluing.span P →
          ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
            k.val = i.val + (χ.ω.width - c.val) →
            ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
              (noTailWindow (oneTailOriginalRead H hH hNH false)
                  (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
                noTailWindow (oneTailOriginalRead H hH hNH false)
                  (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
    AllEastMarkedGradient := by
  classical
  apply all_east_marked_gradient_of_other_spans
  intro H χ s₀ N hE hH hNH hM3 c hcR hUp P hP cS hsp j hj i k hik
  by_cases hlt : CornerGluing.span P < χ.ω.width - c.val
  · have hE' := hE
    obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
    obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hH hs
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := (hNF.symm.trans hFspan)
    have hpos : 0 < χ.ω.period.toNat := by omega
    have hMp : (span χ.D - 1) * χ.ω.period.toNat + χ.ω.period.toNat =
        span χ.D * χ.ω.period.toNat := by
      have := Nat.add_mul (span χ.D - 1) 1 χ.ω.period.toNat
      rw [Nat.sub_add_cancel (by omega : 1 ≤ span χ.D), one_mul] at this
      exact this.symm
    have hshift : ∀ j', χ.ω.period.toNat + j' * χ.ω.period.toNat =
        (j' + 1) * χ.ω.period.toNat := fun j' => by
      rw [Nat.add_mul, one_mul, add_comm]
    have hfit : ∀ j', j' < span χ.D - 1 →
        (χ.ω.period.toNat + j' * χ.ω.period.toNat) + (χ.ω.width + 1) ≤ N + 1 := by
      intro j' hj'
      rw [hshift]
      have := Nat.mul_le_mul_right χ.ω.period.toNat (show j' + 1 ≤ span χ.D - 1 by omega)
      omega
    have hc0 : ∀ j', j' < span χ.D - 1 → HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH false).diagram (χ.ω.period.toNat + j' * χ.ω.period.toNat) := by
      intro j' hj'; rw [hshift]; exact cH.1 (j' + 1) (by omega) (by omega)
    have hc1 : ∀ j', j' < span χ.D - 1 → HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH false).diagram
        ((χ.ω.period.toNat + j' * χ.ω.period.toNat) + (χ.ω.width + 1)) := by
      intro j' hj'
      rw [hshift]
      have := cH.2 (j' + 1) (by omega)
      rwa [show (j' + 1) * χ.ω.period.toNat + χ.ω.width + 1 =
        (j' + 1) * χ.ω.period.toNat + (χ.ω.width + 1) by omega] at this
    have hhR : IsConnectedSkew (oneTailOriginalRead H hH hNH false).diagram := by
      simpa [oneTailOriginalRead] using hH
    obtain ⟨z, hz⟩ := window_change_regular_of_span_lt cS (oneTailOriginalRead H hH hNH false) hhR
      (hfit j (by omega)) (hfit (j + 1) hj) (hc0 j (by omega)) (hc1 j (by omega))
      (hc0 (j + 1) hj) (hc1 (j + 1) hj) (hUp j hj) hlt i k hik
    exact ⟨z, hz⟩
  · exact hLargerSpans H χ s₀ N hE hH hNH hM3 c hcR hUp P hP cS (lt_of_le_of_ne (not_lt.mp hlt)
      (fun h => hsp h.symm)) j hj i k hik

end SkewRestorationBash
