/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqCapBitSumTurned
import SkewRestorationBash.Exit.MixedOrientedOfCaps

/-!
# The oriented occupancy of the split-zero mate at equal reader starts

`tts_eq_occupancy_oriented_of_caps` is `tts_split_occupancy_oriented_of_caps` at equal reader starts, with the end primes distinct (`TtsEndDistinct`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The oriented occupancy of the mixed mate, forward cap longer.** -/
theorem tts_eq_occupancy_oriented_of_caps {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hD : TtsEndDistinct χ hF hNF cf.val) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U),
    ∃ σ : Bool,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 χ.ω.width = 1 ∧
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 χ.ω.width = 0 ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
                (cellSchur U) (j + 1) i.val ≤
              occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
                (cellSchur U) j i.val) ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
                (cellSchur U) j i.val ≤
              occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
                (cellSchur U) (j + 1) i.val) ∧
          (∀ j ≤ span χ.D,
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) j (χ.ω.width - cf.val) = 0)  := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := tts_eq_owner_spec hχ hW hHH hI hph ht0 hF
    hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hcq hcuts U hU hcN hwN hspanU hprime (hD.fwd U hcN hwN hprime)
  have hsum := tts_eq_cap_bit_sum hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct
    hcq hcuts U hU hcN hwN hspanU hprime (hD.fwd U hcN hwN hprime)
  obtain ⟨-, hYint, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF
    hFTop hAE hcuts.1 hcuts.2
  obtain ⟨hXint, -, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF
    hFTop hAE hcuts.1 hcuts.2
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop
    hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  refine ⟨U, hU, ?_⟩
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  rw [hmax] at hstat
  exact mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)

end SkewRestorationBash
