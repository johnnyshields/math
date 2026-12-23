/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetCountsCap
import SkewRestorationBash.Exit.BalancedPlacedReflect
import SkewRestorationBash.Exit.BalancedMultiplicitySum
import SkewRestorationBash.BalancedReadingBridge
import SkewRestorationBash.BalancedPlacedCounts

/-!
# The counts of a changing prime of the mate, against the readings of the mate

The two cap multiplicities of a selected prime of span `B` and the private placed counts, for the
mate `H` with its grid of private windows `[w+1+jp, (j+1)p-1]`.  If the stride-one connection
difference is the cap log-gradient, some placed-prime indicator of the private windows of the
false reading changes, and the first and last private counts sum to `2n`, then either the false
reading carries the larger cap multiplicity and more than `n` placed starts in `[w+1, p-1-B]`, or
the true reading does.

**Open inputs, as hypotheses:** the changing indicator `hChange`, the paired private count
`hPair` and the grid data and source private stationarity `hSource`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The counts of a changing prime of the mate, with the link read only at the active index.** -/
theorem balanced_offset_birth_counts_at {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hSource : ∀ σ j, j < M →
      noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1 + j * p) (p - w - 1) =
        noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1) (p - w - 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (c : SelectedCoordinate P hP) (hBw : CornerGluing.span P ≤ w)
    (hBd : CornerGluing.span P < p - w - 1)
    (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (hlinkB : noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p)
          (CornerGluing.span P) 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) (CornerGluing.span P) 0 =
          capLogGradient Ca Cb ⟨CornerGluing.span P, Nat.lt_succ_of_le hBw⟩)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span P)
      (noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + (j + 1) * p) (p - w - 1) -
        noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + j * p) (p - w - 1)))
    (hChange : ∃ (j : Fin (M - 1)) (k : Fin (p - w - 1)),
      windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w + 1 + j.val * p) (CornerGluing.span P) k.val ≠
      windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w + 1 + (j.val + 1) * p) (CornerGluing.span P) k.val)
    (n : ℕ) (hPair : ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (w + 1) (CornerGluing.span P) k.val +
      ∑ k : Fin (p - w - 1), windowBit (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (w + 1 + (M - 1) * p) (CornerGluing.span P) k.val =
        2 * (n : ℤ)) :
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
  set B := CornerGluing.span P with hBdef
  set π := CornerGluing.cellSchur P hP.1 with hπdef
  let Rf := oneTailOriginalRead H hH hNH false
  let Rt := oneTailOriginalRead H hH hNH true
  have obs : BalancedPrivateTraces (fun j => noTailWindow Rf (w + 1 + j * p) (p - w - 1))
      (fun s q => noTailConnection Rf (s * p) q 0 - noTailConnection Rt (s * p) q 0) M w :=
    ordinary_balanced_private_traces_at_grid hF hH hwhole hNF hNH hN hp hM cF cFr cH cHr hSource
  have hRfd : Rf.diagram = H := by simp [Rf, oneTailOriginalRead]
  have hRtd : Rt.diagram = rotate Rf.diagram := by simp [Rt, Rf, oneTailOriginalRead]
  have hcRf : IsConnectedSkew Rf.diagram := by rw [hRfd]; exact hH
  have hspRf : span Rf.diagram = N + 1 := by rw [hRfd]; exact hNH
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
  -- pass to the width `w' + 1`
  have hcutR' := hcutR
  have hfit' := hfit
  generalize hdd : p - w - 1 = d at obs hUpper hChange hPair hBd hcutR' hfit'
  obtain ⟨w', rfl⟩ : ∃ w', d = w' + 1 := ⟨d - 1, by omega⟩
  have hc := balanced_offset_counts_cap (D := P) (hD := hP) c (N := N) (M := M) (w' := w')
    (w := w) Rf hcRf (fun j => w + 1 + j * p) (by
      intro j hj; have := hfit' j hj
      change w + 1 + j * p + (w' + 1) ≤ N + 1
      omega) (by intro j hj; change 0 < w + 1 + j * p; omega)
    (by intro j hj; exact hcutL j hj) (by intro j hj; exact hcutR' j hj)
    hBd (fun s q => noTailConnection Rf (s * p) q 0 - noTailConnection Rt (s * p) q 0)
    obs hUpper Ca Cb ⟨B, by omega⟩ (by simpa [B] using c.span_eq) hlinkB hChange n
    (by simpa [windowCount] using hPair)
  obtain ⟨rK, rL, K', L', hK, hKn, hL, hLn, hcase⟩ := hc
  refine ⟨rK, rL, K', L', hK, hKn, hL, hLn, ?_⟩
  rcases hcase with ⟨hlt, hn, -⟩ | ⟨hlt, hn, -⟩
  · left
    refine ⟨hlt, ?_⟩
    have e1 : w + 1 + 0 * p = w + 1 := by simp
    have e2 : w + 1 + w' - CornerGluing.span P = p - 1 - CornerGluing.span P := by omega
    simp only [e1, e2] at hn
    exact_mod_cast hn
  · right
    refine ⟨hlt, ?_⟩
    have hle := privatePlacedCount_rotate_le (D := P) (hD := hP) Rf Rt hRtd hcRf hspRf
      (w + 1 + (M - 1) * p) w'
    have hMp : M * p = (M - 1) * p + p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this
    have e1 : N + 1 - (w + 1 + (M - 1) * p + w') = w + 1 := by omega
    have e2 : N + 1 - (w + 1 + (M - 1) * p) - CornerGluing.span P =
        p - 1 - CornerGluing.span P := by omega
    rw [e1, e2] at hle
    have : (n : ℤ) < ((privatePlacedCount Rt π (w + 1) (p - 1 - B) : ℕ) : ℤ) :=
      lt_of_lt_of_le hn (by exact_mod_cast hle)
    exact_mod_cast this

end SkewRestorationBash
