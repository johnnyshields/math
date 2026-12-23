/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqPolarity

/-!
# The end-prime bits at the leading blocks of every grid, terminal grid included

At equal reader starts with distinct end primes, the terminal prime `U` of an end has, at the
leading block `K_j = jp + [0, d]` of every grid `1 ≤ j ≤ M` (the terminal grid `j = M` included),
the bit `seatBit (jp) (jp + d)` equal to `0` in one reading `σ` and to `1` in the opposite
reading.  At the interior grids this is the interior occupancy stationarity; at the first grid it
is the first-edge pair relation, and at the terminal grid it is the half-turn reflection of the cap
corner bit.  The coordinates used at the terminal grid are `Mp` and `Mp + d`, below `N + 1` because
`d < w`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner package, the stationarity and the half-turn reflection.
/-- **The bits of the forward end prime at the leading blocks of all grids.** -/
theorem tts_eq_polarity_grid_forward {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hD : TtsEndDistinct χ hF hNF cf.val)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
      (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      ∀ j, 1 ≤ j → j ≤ span χ.D →
        seatBit (oneTailOriginalRead H hH hNH σ) (j * χ.ω.period.toNat)
            (j * χ.ω.period.toNat + (χ.ω.width - cf.val)) (cellSchur U) = 0 ∧
          seatBit (oneTailOriginalRead H hH hNH (!σ)) (j * χ.ω.period.toNat)
            (j * χ.ω.period.toNat + (χ.ω.width - cf.val)) (cellSchur U) = 1 := by
  classical
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, hcor0⟩ :=
    tts_eq_owner_package_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcq hcuts hD
  have hexact := tts_eq_hexact_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct
    htf hst hcq hcuts
  have hc1 := hcf.lt
  have hc0 := hcf.pos
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - cf.val) (by omega) (by omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  refine ⟨U, hU, hcN, hwN, hspanU, hprime, σ, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hrel : (oneTailOriginalRead H hH hNH (!σ)).diagram =
      rotate (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simp [oneTailOriginalRead]
    · simp [oneTailOriginalRead, rotate_rotate]
  have hcσ : IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hspσ : span (oneTailOriginalRead H hH hNH σ).diagram = N + 1 := by
    cases σ
    · simpa [oneTailOriginalRead] using hNH
    · simpa [oneTailOriginalRead, span_rotate] using hNH
  have hz : ∀ τ : Bool, occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      (χ.ω.width - cf.val) (cellSchur U) 0 (χ.ω.width - cf.val) = 0 := by
    intro τ; unfold occBit; simp
  have hns1 : occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
      (cellSchur U) 1 (χ.ω.width - cf.val) = 1 := by
    have h := hpair ⟨χ.ω.width - cf.val, by omega⟩
    simp only [if_true] at h
    rw [hz σ, hz (!σ)] at h
    have h0 := hcor0 1 (by omega)
    linarith
  have hnsint : ∀ j, 1 ≤ j → j ≤ span χ.D - 1 →
      occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
        (cellSchur U) j (χ.ω.width - cf.val) = 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact hns1
    | succ k hk ih =>
      intro hkM
      have := hint (!σ) k hk (by omega) ⟨χ.ω.width - cf.val, by omega⟩
      simp only at this
      rw [this]; exact ih (by omega)
  have hnsM : occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
      (cellSchur U) (span χ.D) (χ.ω.width - cf.val) = 1 := by
    have := occBit_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
      (cellSchur U) hrel hcσ hspσ hN hM hwp (by omega) (by omega) (j := span χ.D)
      (i := χ.ω.width - cf.val) le_rfl le_rfl (by omega)
    rw [this, Nat.sub_self]
    have e : χ.ω.width + (χ.ω.width - cf.val) - (χ.ω.width - cf.val) = χ.ω.width := by omega
    rw [e]; exact h1
  have e : ∀ (τ : Bool) j, 1 ≤ j → occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      (χ.ω.width - cf.val) (cellSchur U) j (χ.ω.width - cf.val) =
      seatBit (oneTailOriginalRead H hH hNH τ) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.width - cf.val)) (cellSchur U) := by
    intro τ j hj
    unfold occBit
    rw [if_pos le_rfl, if_neg (by omega)]
    simp
  intro j hj1 hjM
  rw [← e σ j hj1, ← e (!σ) j hj1]
  refine ⟨hcor0 j hjM, ?_⟩
  by_cases hj : j ≤ span χ.D - 1
  · exact hnsint j hj1 hj
  · have : j = span χ.D := by omega
    subst this; exact hnsM

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner package, the stationarity and the half-turn reflection.
/-- **The bits of the turned end prime at the leading blocks of all grids.** -/
theorem tts_eq_polarity_grid_turned {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hD : TtsEndDistinct χ hF hNF ct.val)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
      (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      ∀ j, 1 ≤ j → j ≤ span χ.D →
        seatBit (oneTailOriginalRead H hH hNH σ) (j * χ.ω.period.toNat)
            (j * χ.ω.period.toNat + (χ.ω.width - ct.val)) (cellSchur U) = 0 ∧
          seatBit (oneTailOriginalRead H hH hNH (!σ)) (j * χ.ω.period.toNat)
            (j * χ.ω.period.toNat + (χ.ω.width - ct.val)) (cellSchur U) = 1 := by
  classical
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, hcor0⟩ :=
    tts_eq_owner_package_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcq hcuts hD
  have hexact := tts_eq_hexact_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct
    htf hst hcq hcuts
  have hc1 := hct.lt
  have hc0 := hct.pos
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - ct.val) (by omega) (by omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  refine ⟨U, hU, hcN, hwN, hspanU, hprime, σ, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hrel : (oneTailOriginalRead H hH hNH (!σ)).diagram =
      rotate (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simp [oneTailOriginalRead]
    · simp [oneTailOriginalRead, rotate_rotate]
  have hcσ : IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hspσ : span (oneTailOriginalRead H hH hNH σ).diagram = N + 1 := by
    cases σ
    · simpa [oneTailOriginalRead] using hNH
    · simpa [oneTailOriginalRead, span_rotate] using hNH
  have hz : ∀ τ : Bool, occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      (χ.ω.width - ct.val) (cellSchur U) 0 (χ.ω.width - ct.val) = 0 := by
    intro τ; unfold occBit; simp
  have hns1 : occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
      (cellSchur U) 1 (χ.ω.width - ct.val) = 1 := by
    have h := hpair ⟨χ.ω.width - ct.val, by omega⟩
    simp only [if_true] at h
    rw [hz σ, hz (!σ)] at h
    have h0 := hcor0 1 (by omega)
    linarith
  have hnsint : ∀ j, 1 ≤ j → j ≤ span χ.D - 1 →
      occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
        (cellSchur U) j (χ.ω.width - ct.val) = 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact hns1
    | succ k hk ih =>
      intro hkM
      have := hint (!σ) k hk (by omega) ⟨χ.ω.width - ct.val, by omega⟩
      simp only at this
      rw [this]; exact ih (by omega)
  have hnsM : occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
      (cellSchur U) (span χ.D) (χ.ω.width - ct.val) = 1 := by
    have := occBit_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
      (cellSchur U) hrel hcσ hspσ hN hM hwp (by omega) (by omega) (j := span χ.D)
      (i := χ.ω.width - ct.val) le_rfl le_rfl (by omega)
    rw [this, Nat.sub_self]
    have e : χ.ω.width + (χ.ω.width - ct.val) - (χ.ω.width - ct.val) = χ.ω.width := by omega
    rw [e]; exact h1
  have e : ∀ (τ : Bool) j, 1 ≤ j → occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      (χ.ω.width - ct.val) (cellSchur U) j (χ.ω.width - ct.val) =
      seatBit (oneTailOriginalRead H hH hNH τ) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.width - ct.val)) (cellSchur U) := by
    intro τ j hj
    unfold occBit
    rw [if_pos le_rfl, if_neg (by omega)]
    simp
  intro j hj1 hjM
  rw [← e σ j hj1, ← e (!σ) j hj1]
  refine ⟨hcor0 j hjM, ?_⟩
  by_cases hj : j ≤ span χ.D - 1
  · exact hnsint j hj1 hj
  · have : j = span χ.D := by omega
    subst this; exact hnsM

end SkewRestorationBash
