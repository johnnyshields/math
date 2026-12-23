/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EndHeadHeightAntitone
import SkewRestorationBash.StartShift

/-!
# A head start forces equal heights of the head and end windows through its block

A native birth start `a = p + y` of the head window whose block ends before the window end
(`y + B ≤ w - 1`) has a square cut before `a` and before `a + B + 1`, so the head height at
`p + y + B` is one.  The end height is at least one, so `δ(y + B) ≥ 0`; with `δ ≤ 0` and `δ`
nonincreasing, `δ = 0` on `[0, y + B]`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- A square cut before `L ≥ 1` in a connected read is a height-one position at `L - 1`. -/
theorem cut_height_one {D : Diagram} (hD : IsConnectedSkew D) {L : ℕ} (hL : 0 < L)
    (hLs : L ≤ span D) (h : HasPhysicalSquareCutBefore D L) :
    hwd D ((L : ℤ) - 1) = 1 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have := (physical_square_cut_after_iff_word_height hD (w := L') (by omega)).mp h
  simpa using this

/-- **`P2`.**  A head start whose block ends before the window end has `δ = 0` through its
block. -/
theorem head_start_delta_zero {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) (hF : IsConnectedSkew (ω.compose D))
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat)) {y : ℕ}
    (ha : ((ω.period.toNat + y : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (oneTailOriginalRead (ω.compose D) hF hNF false).diagram).2))
    (hyB : y + CornerGluing.span B + 1 ≤ ω.width) :
    ∀ y' : ℕ, y' ≤ y + CornerGluing.span B →
      hwd (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) =
        hwd (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hsp : span (ω.compose D) = N + 1 := hNF
  have hF' : IsConnectedSkew (oneTailOriginalRead (ω.compose D) hF hNF false).diagram := hF
  obtain ⟨i, j, hia, hi0, hja, U, hU, hπ, hj, cL, cR, hW⟩ :=
    selected_start_placed_span (oneTailOriginalRead (ω.compose D) hF hNF false) hF' ha
  have hcp := cut_height_one hF hp0 (by omega) cp
  have hcM := cut_height_one hF (by omega) (by omega) cM
  have hanti := end_head_height_antitone hω hp2 hph hD hMD hcp hcM
  -- the head height at the end of the block is one
  have hjv : j.val = ω.period.toNat + y + CornerGluing.span B := by omega
  have hcut1 : hwd (ω.compose D) ((ω.period.toNat + y + CornerGluing.span B : ℕ) : ℤ) = 1 := by
    have := cut_height_one hF (L := j.val + 1) (by omega) (by omega) cR
    rw [hjv] at this
    simpa using this
  have hpos := hwd_pos hF (k := ((span D * ω.period.toNat + (y + CornerGluing.span B) : ℕ) : ℤ))
    (by positivity) (by omega)
  have hyw : ((y + CornerGluing.span B : ℕ) : ℤ) < ω.widthZ := by
    unfold MarkedInner.widthZ; omega
  obtain ⟨h1, h2⟩ := hanti (y + CornerGluing.span B) hyw
  have e : ω.period.toNat + (y + CornerGluing.span B) = ω.period.toNat + y + CornerGluing.span B := by
    ring
  rw [e] at h1 h2
  intro y' hy'
  have h3 := h2 y' hy'
  have hy'w : ((y' : ℕ) : ℤ) < ω.widthZ := by
    unfold MarkedInner.widthZ; omega
  obtain ⟨h4, -⟩ := hanti y' hy'w
  have hge : hwd (ω.compose D) ((span D * ω.period.toNat + (y + CornerGluing.span B) : ℕ) : ℤ) -
      hwd (ω.compose D) ((ω.period.toNat + y + CornerGluing.span B : ℕ) : ℤ) ≥ 0 := by
    rw [hcut1]; omega
  omega

end SkewRestorationBash
