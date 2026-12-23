/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetBirthCounts

/-!
# The signed private counts of a changing prime, from the residue of the stride-one coefficient

`balanced_offset_birth_counts_at` reads the residue of the stride-one connection difference at a
selected prime of span `B` off the cap log-gradient.  Here the residue is an input: an element of
the local ring whose image is the cleared stride-one connection difference, with an integer residue
`μ`.  If some placed-prime indicator of the private windows of the false reading changes, and the
first and last private counts sum to `2n`, then either `μ > 0` and the false reading carries more
than `n` placed starts in `[w+1, p-1-B]`, or `μ < 0` and the true reading does.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The signed private counts of a changing prime.** -/
theorem balanced_offset_counts_of_residue {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (hSource : ∀ σ j, j < M →
      noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1 + j * p) (p - w - 1) =
        noTailWindow (oneTailOriginalRead F hF hNF σ) (w + 1) (p - w - 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (c : SelectedCoordinate P hP) (hBd : CornerGluing.span P < p - w - 1)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span P)
      (noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + (j + 1) * p) (p - w - 1) -
        noTailWindow (oneTailOriginalRead H hH hNH false) (w + 1 + j * p) (p - w - 1)))
    (z : c.RegularRing) (μ : ℤ)
    (hzc : privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p) (CornerGluing.span P) 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) (CornerGluing.span P) 0))
    (hres : c.regularResidue z = (μ : OtherField c.top))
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
    (0 < μ ∧ n < privatePlacedCount (oneTailOriginalRead H hH hNH false)
        (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P)) ∨
      (μ < 0 ∧ n < privatePlacedCount (oneTailOriginalRead H hH hNH true)
        (CornerGluing.cellSchur P hP.1) (w + 1) (p - 1 - CornerGluing.span P)) := by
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
  have hcutR' := hcutR
  have hfit' := hfit
  generalize hdd : p - w - 1 = d at obs hUpper hChange hPair hBd hcutR' hfit'
  obtain ⟨w', rfl⟩ : ∃ w', d = w' + 1 := ⟨d - 1, by omega⟩
  have hcc := local_signed_count c Rf hcRf (fun j => w + 1 + j * p) (by
      intro j hj; have := hfit' j hj
      change w + 1 + j * p + (w' + 1) ≤ N + 1
      omega) (by intro j hj; omega)
    (by intro j hj; exact hcutL j hj) (by intro j hj; exact hcutR' j hj)
    hBd (fun s q => noTailConnection Rf (s * p) q 0 - noTailConnection Rt (s * p) q 0)
    obs hUpper z hzc μ hres hChange n (by simpa [windowCount] using hPair)
  have hM0 : 0 < M - 1 := by
    obtain ⟨j, -⟩ := hChange
    have := j.isLt
    omega
  rcases hcc with ⟨hμ, h1, h2⟩ | ⟨hμ, h1, h2⟩
  · left
    refine ⟨hμ, ?_⟩
    have h3 := h2.trans_le (windowCount_le_privatePlaced Rf _ (w + 1 + 0 * p) _ w'
      (by omega))
    have e1 : w + 1 + 0 * p = w + 1 := by simp
    have e2 : w + 1 + w' - CornerGluing.span P = p - 1 - CornerGluing.span P := by omega
    simp only [e1, e2] at h3
    exact_mod_cast h3
  · right
    refine ⟨hμ, ?_⟩
    have h3 := h2.trans_le (windowCount_le_privatePlaced Rf _ (w + 1 + (M - 1) * p) _ w'
      (by omega))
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
      lt_of_lt_of_le h3 (by exact_mod_cast hle)
    exact_mod_cast this

end SkewRestorationBash
