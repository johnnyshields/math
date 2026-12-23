/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PrivateChangeRegular
import SkewRestorationBash.Exit.OneTailDiagResidue
import SkewRestorationBash.Exit.EntryEqOfRegular
import SkewRestorationBash.Exit.ProperDetFactor

/-!
# A nonzero offset-`B` window change moves the placed indicator of the one non-normalized prime

Let the adjacent private windows of a read have upper support at most `B > 0`, with a nonzero entry
on the offset-`B` diagonal of some adjacent change, and let `U` be a connected prime of span `B`.
Suppose the stride-one coefficient at the offset `B` is the image of a regular element at every
selected coordinate whose prime is not that of `U`.  Then the placed-prime indicator of `U` on the
offset-`B` corners of the windows changes between two adjacent windows.

Proof.  Each offset-`B` entry of an adjacent change is a numerator over the proper determinant,
of weight below that of the determinant (`window_entry_form`).  It is regular at every prime other
than that of `U` (`window_change_entry_regular_of_normalizer`).  At a coordinate of the prime of `U`
its cleared diagonal entry has residue the change of the indicators (`window_diag_residue`), which
vanishes when no indicator changes.  An entry regular at every component of the determinant is zero
(`entry_eq_of_regular_at_components`).

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The placed indicator of the non-normalized prime changes.** -/
theorem private_terminal_change {N M w' w B : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB0 : 0 < B) (hBd : B < w' + 1) (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    {U : CornerGluing.Diagram} (hU : CornerGluing.IsConnectedSkew U) (hspan : CornerGluing.span U = B)
    (hnorm : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z : cS.RegularRing, positiveRawEmbedding (cS.regularEmbedding z) = cc 1 B)
    (hnz : ∃ j, j + 1 < M ∧ ∃ i k : Fin (w' + 1), k.val = i.val + B ∧
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)) i k ≠ 0) :
    ∃ (j : Fin (M - 1)) (k : Fin (w' + 1)),
      windowBit R (CornerGluing.cellSchur U hU.1) (a j.val) (CornerGluing.span U) k.val ≠
        windowBit R (CornerGluing.cellSchur U hU.1) (a (j.val + 1)) (CornerGluing.span U) k.val := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨j₀, hj₀, i₀, k₀, hk₀, hne⟩ := hnz
  have hj₀' : j₀ < M - 1 := by omega
  obtain ⟨Num, hNum, hNw, hNz⟩ := window_entry_form R (ha j₀ (by omega)) (ha (j₀ + 1) hj₀)
    (hc0 j₀ (by omega)) (hc1 j₀ (by omega)) (hc0 _ hj₀) (hc1 _ hj₀) (hUpper j₀ hj₀) i₀ k₀ hk₀
  obtain ⟨m, hm, hmw⟩ := properJT_det_weighted R
  obtain ⟨cs, q, hdet, hq, hsel, hdet0⟩ := properDet_factor R
  by_cases hN0 : Num = 0
  · apply hne
    rw [hNum, hN0]
    simp
  · have hdm : B ≤ m := by
      by_contra hlt
      apply hN0
      apply hNz
      rw [← hm]
      omega
    have hNwt : IsWeightedHomogeneous rawWeight Num (m - B) := hNw (m - B) (by rw [← hm]; omega)
    have hzero : (0 : CohField) = positiveRawEmbedding
        (originalMap (0 : Lambda) / originalMap (properJT R).det) := by simp
    apply hne
    refine entry_eq_of_regular_at_components (κ := Diagram) Num 0 (properJT R).det
      (a := m - B) (m := m) hmw hNwt (isWeightedHomogeneous_zero _ _ _) (by omega) cs q
      hq hdet hsel hNum hzero ?_
    intro C hC D hD c' hcD
    rw [sub_zero]
    by_cases hcs : CornerGluing.cellSchur D hD.1 = CornerGluing.cellSchur U hU.1
    · have hspD : CornerGluing.span D = B := by
        have h2 := congrArg polynomialSpan hcs
        rw [CornerGluing.polynomialSpan_cellSchur hD,
          CornerGluing.polynomialSpan_cellSchur hU] at h2
        rw [h2]; exact hspan
      obtain ⟨z, hz1, hz2⟩ := window_diag_residue c' R hR (w := w') (a := a j₀)
        (b := a (j₀ + 1)) (ha j₀ (by omega)) (ha (j₀ + 1) hj₀) (ha0 j₀ (by omega)) (ha0 _ hj₀)
        (hc0 j₀ (by omega)) (hc1 j₀ (by omega)) (hc0 _ hj₀) (hc1 _ hj₀)
        (by rw [hspD]; exact hUpper j₀ hj₀) i₀ k₀ (by rw [hspD]; exact hk₀)
      have hbit : ∀ b : ℕ, (hb : b + (w' + 1) ≤ N + 1) →
          windowBit R (CornerGluing.cellSchur D hD.1) b B k₀.val =
            placedBit R (strideWindow hb i₀) (strideWindow hb k₀)
              (CornerGluing.cellSchur D hD.1) := by
        intro b hb
        unfold windowBit
        have hh : B ≤ k₀.val ∧ b + k₀.val < N + 1 := ⟨by omega, by omega⟩
        simp only [hh, and_self, ↓reduceDIte]
        have hi : k₀.val - B = i₀.val := by omega
        simp only [strideWindow, hi]
      have heq := hno ⟨j₀, hj₀'⟩ k₀
      rw [← hcs, hspan] at heq
      simp only at heq
      rw [hbit _ (ha j₀ (by omega)), hbit _ (ha (j₀ + 1) hj₀)] at heq
      obtain ⟨z', hz'⟩ := regular_of_residue_zero c'
        (originalMap Num / originalMap (properJT R).det) z (by
          apply positiveRawEmbedding.injective
          rw [map_mul]
          change privatePhysicalLocal c' z = privatePhysicalLocal c' (selectedBirthMonic c') * _
          rw [hz1, hNum]) (by rw [hz2, heq]; simp)
      exact ⟨z', by rw [hz', hNum]⟩
    · obtain ⟨z0, hz0⟩ := hnorm D hD c' hcs
      exact window_change_entry_regular_of_normalizer c' R hR a ha ha0 hc0 hc1 cc obs B hB0 hBd
        hUpper z0 hz0 j₀ hj₀ i₀ k₀ hk₀

end SkewRestorationBash
