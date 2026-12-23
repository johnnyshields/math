/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitLowerExit

/-!
# The flag moves of the split-zero mate, with the equal-span case stated on the flags

When the two reader starts differ, the strictly lower change gives the flag moves.  When they
coincide (equal end spans), the paper does not use a strictly lower change: the two end residues
at the shared prime give the cap lists directly, with full rows, proper columns and one extra
column.  This module states the equal case on the flag moves, `tts_SplitZeroFlagsEqual`, and
composes the two cases into the flag moves at every split-zero entrance and into the word package.

The paper (`rs:equal-end-middle`): "Neither cap can exceed rank \(r_\pi\), so each has the full
row list and its proper columns plus one extra positive column \(t'_\sigma\in[1,B]\), exactly the
replacement \(0\mapsto t'_\sigma\)."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The flag moves at a split-zero entrance whose two reader starts coincide.** -/
def tts_SplitZeroFlagsEqual : Prop :=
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
    TtsSplitCuts χ cf ct → AllEastFlagMoves H χ hH hNH

/-- **The flag moves at every split-zero entrance.** -/
def tts_SplitZeroFlags : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    AllEastFlagMoves H χ hH hNH

set_option maxHeartbeats 3200000 in
-- The proof opens the grid, the reader starts and the exact counts in one context.
/-- **The flag moves at every split-zero entrance, from the equal-span case alone.** -/
theorem tts_splitZeroFlags_of_equal (heq : tts_SplitZeroFlagsEqual) : tts_SplitZeroFlags := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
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
  · exact tts_split_flag_moves_of_lower hχ hW hHH hI hph ht0 hF hNF hH hs hNH hz0 hM
      (fun σ i j hi hij => tts_split_lower_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
        hHTop hz0 hcut hcutr hcf hct htf hst hlt hS
        (tts_split_hexact_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hz0 hcut hcutr hcf
          hct htf hst hlt hS) σ i j hi hij)
  · exact heq H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr cf ct
      hcf hct htf hst hq hS
  · exact tts_split_flag_moves_of_lower hχ hW hHH hI hph ht0 hF hNF hH hs hNH hz0 hM
      (fun σ i j hi hij => tts_split_lower_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
        hHTop hz0 hcut hcutr hcf hct htf hst hgt hS
        (tts_split_hexact_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hz0 hcut hcutr hcf
          hct htf hst hgt hS) σ i j hi hij)

/-- **The split-zero word package from the flag moves and the band stationarity.** -/
theorem tts_splitZeroPackageExit_of_flags_mark (hf : tts_SplitZeroFlags) (hm : tts_SplitZeroMark) :
    tts_SplitZeroPackageExit := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  exact tts_split_package_of_flags hχ hW hHH hI hH hs hph hTT hNF hNH hz0
    (hf H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1)
    (hm H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1)

end SkewRestorationBash
