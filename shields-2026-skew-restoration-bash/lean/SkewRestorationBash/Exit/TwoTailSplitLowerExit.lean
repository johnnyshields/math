/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitLowerBoth
import SkewRestorationBash.Exit.TwoTailSplitCuts
import SkewRestorationBash.Exit.TwoTailSplitExact
import SkewRestorationBash.Exit.TwoTailSplitFlags

/-!
# The strictly lower change at a split-zero entrance

`tts_SplitZeroLower` from the compensated trace.  The reader starts of the two caps and the split
geometry of the pin boards come from `tts_split_cuts`, the exact occupancy counts from
`tts_split_hexact_forward` and `tts_split_hexact_turned`, and `tts_split_lower_forward` and
`tts_split_lower_turned` give the lower change when the two reader starts differ.  The case of equal
reader starts is the premise `tts_SplitZeroLowerEqual`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The strictly lower change at a split-zero entrance whose two reader starts coincide.** It is not consumed on the equal-case path: the flag moves and the stationarity of the interior bands are stated directly there (`tts_SplitZeroFlagsEqual`, `tts_SplitZeroMarkEqual`). -/
def tts_SplitZeroLowerEqual : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0

set_option maxHeartbeats 3200000 in
-- The proof opens the grid, the reader starts and the exact counts in one context.
/-- **The strictly lower change at a split-zero entrance, from the compensated trace.**  The only
premise is the case of equal reader starts. -/
theorem tts_splitZeroLower_of_equal (heq : tts_SplitZeroLowerEqual) : tts_SplitZeroLower := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 σ i j hi hij
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  obtain ⟨cf, ct, b, a, hcf, hct, -, -, -, -, -, -, htf, hst, hS⟩ :=
    tts_split_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hNF
      (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut)
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
  rcases lt_trichotomy cf.val ct.val with hlt | hq | hgt
  · exact tts_split_lower_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0 hcut hcutr
      hcf hct htf hst hlt hS
      (tts_split_hexact_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hz0 hcut hcutr hcf hct
        htf hst hlt hS) σ i j hi hij
  · exact heq H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr cf ct
      hcf hct htf hst hq hS σ i j hi hij
  · exact tts_split_lower_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0 hcut hcutr
      hcf hct htf hst hgt hS
      (tts_split_hexact_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hz0 hcut hcutr hcf hct
        htf hst hgt hS) σ i j hi hij

end SkewRestorationBash
