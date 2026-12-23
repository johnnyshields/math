/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerPackage
import SkewRestorationBash.Exit.TwoTailSplitEqExact

/-!
# The end-prime bits of the split-zero mate are constant over the interior sites

The synchronization of the owners of the paper's `rs:endpoint-polarity` at equal reader starts with
distinct end primes: for the terminal prime of each end, the occupancy of the mate at the corner of
the first leading block is the same at every interior marked site, in each reading.  Here it is the
interior occupancy stationarity of the first-edge pair relation, the exact counts and the monotone
orientation of that prime (`tts_eq_owner_package_*`, `tts_eq_hexact_*`), at width `w`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner package, the exact counts and the interior stationarity.
/-- **The bits of the forward end prime are constant over the interior sites.** -/
theorem tts_eq_polarity_forward {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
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
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - cf.val)
            (cellSchur U) (j + 1) i.val =
          occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - cf.val)
            (cellSchur U) j i.val := by
  classical
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    tts_eq_owner_package_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcq hcuts hD
  have hexact := tts_eq_hexact_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct
    htf hst hcq hcuts
  exact ⟨U, hU, hcN, hwN, hspanU, hprime,
    mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
      (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U σ hmin h1
      (hexact U hU hcN hwN hspanU hprime σ) hpair⟩

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner package, the exact counts and the interior stationarity.
/-- **The bits of the turned end prime are constant over the interior sites.** -/
theorem tts_eq_polarity_turned {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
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
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - ct.val)
            (cellSchur U) (j + 1) i.val =
          occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - ct.val)
            (cellSchur U) j i.val := by
  classical
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    tts_eq_owner_package_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcq hcuts hD
  have hexact := tts_eq_hexact_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct
    htf hst hcq hcuts
  exact ⟨U, hU, hcN, hwN, hspanU, hprime,
    mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
      (d := χ.ω.width - ct.val) (by have := hct.lt; omega) (by have := hct.pos; omega) U σ hmin h1
      (hexact U hU hcN hwN hspanU hprime σ) hpair⟩

end SkewRestorationBash
