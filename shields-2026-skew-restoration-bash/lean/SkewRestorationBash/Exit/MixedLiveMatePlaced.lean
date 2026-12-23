/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLivePinBitSum
import SkewRestorationBash.Exit.TwoTailSplitSourceCorner

/-!
# Both readings of the mate carry a full copy of the mark's prime at a live pin

The bits of the two readings at the corner of a live pin sum to two (`mixed_live_pin_bit_sum`) and
each is at most one, so both readings carry a placed copy of the prime of the mark at the pin: the
words of the reading on the pin window are those of a connected diagram of span `w` with that
Schur function, between two square cuts.  The window block of each reading is then one connected
component of that prime, so its corner entry is the negative inverse of the monic of the prime
(`mixed_live_mate_corner`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **Both readings of the mate carry the mark's prime at a live pin.** -/
theorem mixed_live_mate_placed {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (h1 : j * χ.ω.period.toNat < N + 1)
    (h2 : j * χ.ω.period.toNat + χ.ω.width < N + 1) (τ : Bool) :
    OrdinaryPlacedPrivatePrime (oneTailOriginalRead H hH hNH τ) ⟨j * χ.ω.period.toNat, h1⟩
      ⟨j * χ.ω.period.toNat + χ.ω.width, h2⟩ (cellSchur χ.ω.W) := by
  classical
  have h := mixed_live_pin_bit_sum hχ hW hc hI hph hF hNF hH hs hNH hj hjM hbit hbit' h1 h2
  unfold placedBit at h
  by_contra hn
  cases τ
  · by_cases hp : OrdinaryPlacedPrivatePrime (oneTailOriginalRead H hH hNH true)
        ⟨j * χ.ω.period.toNat, h1⟩ ⟨j * χ.ω.period.toNat + χ.ω.width, h2⟩ (cellSchur χ.ω.W)
    · simp [hn, hp] at h
    · simp [hn, hp] at h
  · by_cases hp : OrdinaryPlacedPrivatePrime (oneTailOriginalRead H hH hNH false)
        ⟨j * χ.ω.period.toNat, h1⟩ ⟨j * χ.ω.period.toNat + χ.ω.width, h2⟩ (cellSchur χ.ω.W)
    · simp [hn, hp] at h
    · simp [hn, hp] at h

/-- **The corner entry of the window of each reading at a live pin.**  There is a connected diagram
`U'` of span `w` with the Schur function of the mark whose words are those of the reading on the pin
window, and the corner entry of the window is the negative inverse of the panel monic of `U'`. -/
theorem mixed_live_mate_corner {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (hfit : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) (τ : Bool) :
    ∃ (U' : Diagram) (_ : IsConnectedSkew U'), span U' = χ.ω.width ∧
      cellSchur U' = cellSchur χ.ω.W ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw (oneTailOriginalRead H hH hNH τ).diagram ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
            Xw U' k ∧
          Yw (oneTailOriginalRead H hH hNH τ).diagram ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
            Yw U' k) ∧
      (oneTailOriginalRead H hH hNH τ).Q.submatrix (strideWindow hfit) (strideWindow hfit) 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile U').2)⁻¹ := by
  classical
  have h1 : j * χ.ω.period.toNat < N + 1 := by omega
  have h2 : j * χ.ω.period.toNat + χ.ω.width < N + 1 := by omega
  have hp := mixed_live_mate_placed hχ hW hc hI hph hF hNF hH hs hNH hj hjM hbit hbit' h1 h2 τ
  obtain ⟨U', hU', hπ, hjw, c₀, c₁, hwords⟩ := hp
  have hjw' : j * χ.ω.period.toNat + χ.ω.width = j * χ.ω.period.toNat + span U' := hjw
  have hspan : span U' = χ.ω.width := by omega
  have hRc : IsConnectedSkew (oneTailOriginalRead H hH hNH τ).diagram := by
    cases τ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hpos : 0 < j * χ.ω.period.toNat := by
    have : 0 < χ.ω.period.toNat := by
      have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
      obtain ⟨hM, hw, hwp, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
      omega
    exact Nat.mul_pos hj this
  refine ⟨U', hU', hspan, hπ, fun k hk => hwords k (by omega), ?_⟩
  exact tts_window_corner (oneTailOriginalRead H hH hNH τ) hRc hpos hfit c₀
    (by simpa [add_assoc] using c₁) hU' hspan (fun k hk => hwords k (by omega))

end SkewRestorationBash
