/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.HeadStartDelta

/-!
# Equal heights of the head and end windows force equal words, and hence equal starts

On a range `[0, Y₀]` with `Y₀ < w` where the heights of the two windows agree (and both are one just
before the windows), the closed words of the two windows agree: the increments of the height agree,
while `X` can only gain and `Y` only lose from the head window to the end window
(`end_head_word_diff`), so both differences vanish.  Then a head start whose block lies in the range
is an end start (`R1`), and an end start whose block lies in the range is a head start.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

section R1

variable {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}

/-- **Equal heights give equal words.** -/
theorem end_head_words_eq_of_heights (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period)
    (hph : ω.IsPhases s t) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hcp : hwd (ω.compose D) ((ω.period.toNat : ℤ) - 1) = 1)
    (hcM : hwd (ω.compose D) (((span D * ω.period.toNat : ℕ) : ℤ) - 1) = 1) {Y₀ : ℕ}
    (hY : (Y₀ : ℤ) < ω.widthZ)
    (hh : ∀ y' : ℕ, y' ≤ Y₀ →
      hwd (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) =
        hwd (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ)) :
    ∀ y' : ℕ, y' ≤ Y₀ →
      Xw (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) =
          Xw (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) ∧
        Yw (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) =
          Yw (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) := by
  have hp0 : 0 < ω.period.toNat := by
    have := hω.1.period_toNat_cast; omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  intro y' hy'
  have hyw : (y' : ℤ) < ω.widthZ := by omega
  obtain ⟨hX, hY'⟩ := end_head_word_diff hω hp2 hph hD hMD hyw
  have e1 : (1 * ω.period.toNat + y' : ℕ) = ω.period.toNat + y' := by ring
  rw [e1] at hX hY'
  -- the increments agree
  have hinc : (Yw (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) -
      Xw (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ)) =
      Yw (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) -
        Xw (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos y' with rfl | hy1
    · have h1 := hwd_succ (ω.compose D) (k := ((span D * ω.period.toNat : ℕ) : ℤ) - 1) (by omega)
      have h2 := hwd_succ (ω.compose D) (k := ((ω.period.toNat : ℕ) : ℤ) - 1) (by omega)
      have h0 := hh 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at h0 hX hY' ⊢
      rw [show ((span D * ω.period.toNat : ℕ) : ℤ) - 1 + 1 = ((span D * ω.period.toNat : ℕ) : ℤ)
        by ring, hcM] at h1
      rw [show ((ω.period.toNat : ℕ) : ℤ) - 1 + 1 = ((ω.period.toNat : ℕ) : ℤ) by ring, hcp] at h2
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, y' = u + 1 := ⟨y' - 1, by omega⟩
      have h1 := hwd_succ (ω.compose D) (k := ((span D * ω.period.toNat + u : ℕ) : ℤ)) (by positivity)
      have h2 := hwd_succ (ω.compose D) (k := ((ω.period.toNat + u : ℕ) : ℤ)) (by positivity)
      have e2 : ((span D * ω.period.toNat + (u + 1) : ℕ) : ℤ) =
          ((span D * ω.period.toNat + u : ℕ) : ℤ) + 1 := by push_cast; ring
      have e3 : ((ω.period.toNat + (u + 1) : ℕ) : ℤ) = ((ω.period.toNat + u : ℕ) : ℤ) + 1 := by
        push_cast; ring
      have ha := hh (u + 1) hy'
      have hb := hh u (by omega)
      rw [e2, e3] at ha ⊢
      omega
  constructor <;> omega

/-- **`R1` for the head start of a block ending before the window end.** -/
theorem head_start_to_end (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) (hF : IsConnectedSkew (ω.compose D))
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat)) {y : ℕ}
    (ha : ((ω.period.toNat + y : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (oneTailOriginalRead (ω.compose D) hF hNF false).diagram).2))
    (hyB : y + CornerGluing.span B + 1 ≤ ω.width) :
    ((span D * ω.period.toNat + y : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (oneTailOriginalRead (ω.compose D) hF hNF false).diagram).2) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hcp := cut_height_one hF hp0 (by omega) cp
  have hcM := cut_height_one hF hMp (by omega) cM
  have hh := head_start_delta_zero hω hp2 hph hD hMD hF hNF hN cp cM ha hyB
  have hwords := end_head_words_eq_of_heights hω hp2 hph hD hMD hcp hcM
    (Y₀ := y + CornerGluing.span B) (by unfold MarkedInner.widthZ; omega) hh
  have hF' : IsConnectedSkew (oneTailOriginalRead (ω.compose D) hF hNF false).diagram := hF
  have := start_shift_of_left_height (oneTailOriginalRead (ω.compose D) hF hNF false) hF'
    (hD := hB) (a₀ := ω.period.toNat) (b₀ := span D * ω.period.toNat)
    (d := y + CornerGluing.span B + 1) hp0 hMp
    (by exact hcp.trans hcM.symm) (fun x hx => hwords x (by omega))
    (by omega) ha (by push_cast; omega) (by push_cast; omega)
  have e : ((ω.period.toNat + y : ℕ) : ℤ) + ((span D * ω.period.toNat : ℕ) : ℤ) -
      ((ω.period.toNat : ℕ) : ℤ) = ((span D * ω.period.toNat + y : ℕ) : ℤ) := by
    push_cast; ring
  rwa [e] at this

/-- **The converse shift.**  An end start whose block lies in a range of equal heights is a head
start. -/
theorem end_start_to_head (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) (hF : IsConnectedSkew (ω.compose D))
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat)) {y : ℕ}
    (ha : ((span D * ω.period.toNat + y : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (oneTailOriginalRead (ω.compose D) hF hNF false).diagram).2))
    (hyB : y + CornerGluing.span B + 1 ≤ ω.width)
    (hh : ∀ y' : ℕ, y' ≤ y + CornerGluing.span B →
      hwd (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) =
        hwd (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ)) :
    ((ω.period.toNat + y : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (oneTailOriginalRead (ω.compose D) hF hNF false).diagram).2) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hcp := cut_height_one hF hp0 (by omega) cp
  have hcM := cut_height_one hF hMp (by omega) cM
  have hwords := end_head_words_eq_of_heights hω hp2 hph hD hMD hcp hcM
    (Y₀ := y + CornerGluing.span B) (by unfold MarkedInner.widthZ; omega) hh
  have hF' : IsConnectedSkew (oneTailOriginalRead (ω.compose D) hF hNF false).diagram := hF
  have := start_shift_of_left_height (oneTailOriginalRead (ω.compose D) hF hNF false) hF'
    (hD := hB) (a₀ := span D * ω.period.toNat) (b₀ := ω.period.toNat)
    (d := y + CornerGluing.span B + 1) hMp hp0
    (by exact hcM.trans hcp.symm) (fun x hx => ⟨(hwords x (by omega)).1.symm, (hwords x (by omega)).2.symm⟩)
    (by omega) ha (by push_cast; omega) (by push_cast; omega)
  have e : ((span D * ω.period.toNat + y : ℕ) : ℤ) + ((ω.period.toNat : ℕ) : ℤ) -
      ((span D * ω.period.toNat : ℕ) : ℤ) = ((ω.period.toNat + y : ℕ) : ℤ) := by
    push_cast; ring
  rwa [e] at this

end R1

end SkewRestorationBash
