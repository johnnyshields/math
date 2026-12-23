/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastMarkedChangeSpanD
import SkewRestorationBash.Exit.AllEastMarkedGradientOfExcluded
import SkewRestorationBash.Exit.BiasEntryEq

/-!
# The marked exclusion at the terminal span, from the primes of other span

An offset-`d` entry of an adjacent marked change is a numerator over the proper determinant of the
read, of weight below that of the determinant, and the determinant is a product of selected primes.
If the entry is regular at every selected prime it is zero (`entry_eq_of_regular_at_components`).
At the primes of span exactly `d` it is regular (`all_east_marked_change_regular_span_d`).  What
remains is its regularity at the primes of span different from `d`.

**Conditional on `hOtherSpans`, and not a delivered closer.**  The premise is the regularity, at
every selected prime of span different from `d`, of every offset-`d` entry of every adjacent change
of the marked windows of the false reading, when those changes have no entry above the offset `d`.
For a prime of span below `d` this is the statement that an entry between two seats at distance `d`
has no pole at a component of smaller span; for a prime of span above `d` it is the statement that
the pole of such an entry at a larger component cancels in the change.  Neither is a theorem in the
tree.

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
/-- **`AllEastMarkedGradient`, conditional on the regularity at the primes of span other than `d`.** -/
theorem all_east_marked_gradient_of_other_spans
    (hOtherSpans : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ),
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
          (cS : SelectedCoordinate P hP), CornerGluing.span P ≠ χ.ω.width - c.val →
          ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
            k.val = i.val + (χ.ω.width - c.val) →
            ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
              (noTailWindow (oneTailOriginalRead H hH hNH false)
                  (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
                noTailWindow (oneTailOriginalRead H hH hNH false)
                  (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
    AllEastMarkedGradient := by
  classical
  apply all_east_marked_gradient_of_excluded
  intro H χ s₀ N hE hH hNH hF hNF hHTop hM3 c U hU hspec hUp j hj i k hik
  have hE' := hE
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, -, -, -, hAE⟩ := hE'
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspec' := hspec
  obtain ⟨hcR, -, hc0, hcw, hspanU, cU, hbits⟩ := hspec'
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
  have hd0 : 0 < w - c.val := by omega
  have hdw : w - c.val < w + 1 := by omega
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
  · have hdm : w - c.val ≤ m := by
      by_contra hlt
      apply hN0
      apply hNz
      rw [← hm]
      omega
    have hNwt : IsWeightedHomogeneous rawWeight Num (m - (w - c.val)) :=
      hNw (m - (w - c.val)) (by rw [← hm]; omega)
    have hzero : (0 : CohField) = positiveRawEmbedding
        (originalMap (0 : Lambda) / originalMap (properJT (h false)).det) := by simp
    exact entry_eq_of_regular_at_components (κ := Diagram) Num 0 (properJT (h false)).det
      (a := m - (w - c.val)) (m := m) hmw hNwt (isWeightedHomogeneous_zero _ _ _) (by omega) cs q
      hq hdet hsel hNum hzero (by
        intro C hC D hD c' hcD
        by_cases hsp : CornerGluing.span D = w - c.val
        · obtain ⟨c₂, U₂, hU₂, hspec₂, hreg⟩ :=
            all_east_marked_change_regular_span_d hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH
              hHTop hAE
          have hcc₂ : c₂ = c := by
            have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
              simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
            exact BlockCorner.ReaderStart.unique (hspec₂.1 hcutF) (hspec.1 hcutF)
          subst hcc₂
          obtain ⟨z, hz⟩ := hreg hUp D hD c' hsp j hj i k hik
          exact ⟨z, by rw [hz, sub_zero]⟩
        · have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
            simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
          obtain ⟨z, hz⟩ := hOtherSpans H χ s₀ N hE hH hNH hM3 c hspec.1 hUp D hD c' hsp j hj i k hik
          exact ⟨z, by rw [hz, sub_zero]⟩)

end SkewRestorationBash
