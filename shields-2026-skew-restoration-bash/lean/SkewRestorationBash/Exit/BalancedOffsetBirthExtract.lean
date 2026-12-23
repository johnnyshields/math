/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetBirthCounts
import SkewRestorationBash.Exit.ChangingPrimeExtraction

/-!
# The counts of the changing prime of the mate, from a nonzero offset-`B` entry

`balanced_offset_birth_counts` takes the selected prime and its changing indicator as inputs.
Here the prime and the change are produced by `changing_prime_extraction` from a nonzero entry on
the offset-`B` diagonal of an adjacent change of the private windows of the false reading, so the
conclusion is about a prime of span exactly `B`, found rather than supplied.

**Conditional on** the paired private count `hPair`, quantified over the primes of span `B`, and on
the grid data and source private stationarity `hSource`; everything else is proved.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The counts of the changing prime of the mate, found from a nonzero offset-`B` entry, with the
link read only at the active index `B`.** -/
theorem balanced_offset_birth_counts_of_nonzero_at {F H : Diagram} {N M p w B : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hSource : ∀ σ j, j < M →
      noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1 + j * p) (p - w - 1) =
        noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1) (p - w - 1))
    (hB0 : 0 < B) (hBw : B ≤ w) (hBd : B < p - w - 1)
    (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (hlinkB : noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p) B 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) B 0 =
          capLogGradient Ca Cb ⟨B, Nat.lt_succ_of_le hBw⟩)
    (hAbove : ∀ q (hq : q < w + 1), B < q → capLogGradient Ca Cb ⟨q, hq⟩ = 0)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B
      (noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + (j + 1) * p) (p - w - 1) -
        noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + j * p) (p - w - 1)))
    (hnz : ∃ j, j + 1 < M ∧ ∃ i k : Fin (p - w - 1), k.val = i.val + B ∧
      (noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + (j + 1) * p) (p - w - 1) -
        noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + j * p) (p - w - 1)) i k ≠ 0)
    (hPair : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP), CornerGluing.span P = B →
      ∃ n : ℕ, ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (w + 1) (CornerGluing.span P) k.val +
        ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (w + 1 + (M - 1) * p) (CornerGluing.span P) k.val =
          2 * (n : ℤ)) :
    ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP) (n : ℕ), CornerGluing.span P = B ∧
      (∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (w + 1) (CornerGluing.span P) k.val +
        ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (w + 1 + (M - 1) * p) (CornerGluing.span P) k.val =
          2 * (n : ℤ)) ∧
      ∃ (rK rL : ℕ) (K' L' : Lambda),
      capRational (Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).toBias.coherentDet =
          CornerGluing.cellSchur P hP.1 ^ rK * K' ∧
        ¬ CornerGluing.cellSchur P hP.1 ∣ K' ∧
        capRational (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).toBias.coherentDet =
          CornerGluing.cellSchur P hP.1 ^ rL * L' ∧
        ¬ CornerGluing.cellSchur P hP.1 ∣ L' ∧
        ((rL < rK ∧ n < privatePlacedCount (oneTailOriginalRead H hH hNH false)
            (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P)) ∨
          (rK < rL ∧ n < privatePlacedCount (oneTailOriginalRead H hH hNH true)
            (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P))) := by
  classical
  let Rf := oneTailOriginalRead H hH hNH false
  let Rt := oneTailOriginalRead H hH hNH true
  have obs : BalancedPrivateTraces (fun j => noTailWindow Rf (w + 1 + j * p) (p - w - 1))
      (fun s q => noTailConnection Rf (s * p) q 0 - noTailConnection Rt (s * p) q 0) M w :=
    ordinary_balanced_private_traces_at_grid hF hH hwhole hNF hNH hN hp hM cF cFr cH cHr hSource
  have hRfd : Rf.diagram = H := by simp [Rf, oneTailOriginalRead]
  have hcRf : IsConnectedSkew Rf.diagram := by rw [hRfd]; exact hH
  have hcutL : ∀ j, j < M → HasPhysicalSquareCutBefore Rf.diagram (w + 1 + j * p) := by
    intro j hj
    rw [hRfd, add_comm (w + 1) (j * p), ← Nat.add_assoc]
    exact cH.2 j hj
  have hcutR : ∀ j, j < M →
      HasPhysicalSquareCutBefore Rf.diagram (w + 1 + j * p + (p - w - 1)) := by
    intro j hj
    have hright : w + 1 + j * p + (p - w - 1) = (j + 1) * p := by
      rw [Nat.add_mul, one_mul]; omega
    rw [hRfd, hright]
    exact cH.1 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hj)
  have hfit : ∀ j, j < M → w + 1 + j * p + (p - w - 1) ≤ N + 1 := by
    intro j hj
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hext : ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP), CornerGluing.span P = B ∧
      ∃ (j : Fin (M - 1)) (k : Fin (p - w - 1)),
        windowBit Rf (CornerGluing.cellSchur P hP.1) (w + 1 + j.val * p)
            (CornerGluing.span P) k.val ≠
          windowBit Rf (CornerGluing.cellSchur P hP.1) (w + 1 + (j.val + 1) * p)
            (CornerGluing.span P) k.val := by
    have hcutR' := hcutR
    have hfit' := hfit
    generalize hdd : p - w - 1 = d at obs hUpper hnz hBd hcutR' hfit' ⊢
    obtain ⟨w', rfl⟩ : ∃ w', d = w' + 1 := ⟨d - 1, by omega⟩
    exact changing_prime_extraction (M := M) (w' := w') (w := w) (B := B) Rf hcRf
      (fun j => w + 1 + j * p) (fun j hj => by have := hfit' j hj; omega)
      (fun j hj => by omega) (fun j hj => hcutL j hj) (fun j hj => hcutR' j hj) hB0 hBd hBw
      (fun s q => noTailConnection Rf (s * p) q 0 - noTailConnection Rt (s * p) q 0) obs hUpper
      Ca Cb hlinkB hAbove hnz
  obtain ⟨P, hP, c, hspan, j, k, hne⟩ := hext
  obtain ⟨n, hn⟩ := hPair P hP c hspan
  refine ⟨P, hP, c, n, hspan, hn, ?_⟩
  exact balanced_offset_birth_counts_at hF hH hwhole hNF hNH hN hp hM cF cFr cH cHr hSource c
    (by rw [hspan]; exact hBw) (by rw [hspan]; exact hBd) Ca Cb
    (by subst hspan; exact hlinkB)
    (by rw [hspan]; exact hUpper) ⟨j, k, hne⟩ n hn

end SkewRestorationBash
