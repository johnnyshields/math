/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMarkedGradient
import SkewRestorationBash.Exit.TwoTailSplitMarkedExclusion
import SkewRestorationBash.Exit.TwoTailSplitCornerRegular
import SkewRestorationBash.Exit.TwoTailSplitOwnerPackage
import SkewRestorationBash.Exit.TwoTailSplitExact
import SkewRestorationBash.Exit.TwoTailSplitCuts
import SkewRestorationBash.Exit.TwoTailSplitFlags

/-!
# The stationarity of the interior bands at a split-zero entrance

`tts_SplitZeroMark` from the marked gradient.  The owner prime of the first edge gives the interior
occupancy stationarity and, with the corner regularity, the exclusion of a change of the marked
windows at the owner offset (`tts_split_marked_exclusion`).  The marked gradient is then half the sum
of the two outer-stride first-row connection differences (`tts_split_marked_gradient_of_excluded_forward`,
`tts_split_marked_gradient_of_excluded_turned`), and the greatest-offset argument gives the
stationarity (`tts_split_marked_stationary_of_gradient`).  The case of equal reader starts is the
premise `tts_SplitZeroMarkEqual`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner data, the exclusion and the gradient in one context.
/-- **The stationarity of the interior bands of the split-zero mate, forward owner.** -/
theorem tts_split_mark_forward {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hcuts : TtsSplitCuts χ cf ct) :
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
  classical
  by_cases hM2 : span χ.D = 2
  · intro σ j k hj hjM hk hkM x y _
    have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1; rfl
  obtain ⟨hM, -, -, -, -, -, -, -, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hM3 : 3 ≤ span χ.D := by omega
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hexact := tts_split_hexact_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct htf hst
    hlt hcuts
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcuts
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    tts_split_owner_package_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt
      hcuts
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U σ
    hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := tts_split_marked_exclusion hχ hW hI hF hNF hH hs hNH hsrc
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U hU
    hspanU hint
    (tts_split_corner_regular_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt
      hcuts U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := tts_split_marked_gradient_of_excluded_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hM3 hcut hcutr hcf hct htf hst hlt hcuts hexcl
  exact tts_split_marked_stationary_of_gradient hχ hW hI hF hNF hH hs hNH grad hBias hgz hex hsrc

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner data, the exclusion and the gradient in one context.
/-- **The stationarity of the interior bands of the split-zero mate, turned owner.** -/
theorem tts_split_mark_turned {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct) :
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
  classical
  by_cases hM2 : span χ.D = 2
  · intro σ j k hj hjM hk hkM x y _
    have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1; rfl
  obtain ⟨hM, -, -, -, -, -, -, -, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hM3 : 3 ≤ span χ.D := by omega
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hexact := tts_split_hexact_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hAE hcut hcutr hcf hct htf hst
    hlt hcuts
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcuts
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    tts_split_owner_package_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt
      hcuts
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - ct.val) (by have := hct.lt; omega) (by have := hct.pos; omega) U σ
    hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := tts_split_marked_exclusion hχ hW hI hF hNF hH hs hNH hsrc
    (d := χ.ω.width - ct.val) (by have := hct.lt; omega) (by have := hct.pos; omega) U hU
    hspanU hint
    (tts_split_corner_regular_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt
      hcuts U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := tts_split_marked_gradient_of_excluded_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hM3 hcut hcutr hcf hct htf hst hlt hcuts hexcl
  exact tts_split_marked_stationary_of_gradient hχ hW hI hF hNF hH hs hNH grad hBias hgz hex hsrc

/-- **The stationarity of the interior bands at a split-zero entrance whose two reader starts
coincide.** -/
def tts_SplitZeroMarkEqual : Prop :=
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
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

set_option maxHeartbeats 3200000 in
-- The proof opens the grid, the reader starts and the exact counts in one context.
/-- **The stationarity of the interior bands at a split-zero entrance, from the marked gradient.**
The only premise is the case of equal reader starts. -/
theorem tts_splitZeroMark_of_equal (heq : tts_SplitZeroMarkEqual) : tts_SplitZeroMark := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 σ j k hj hjM hk hkM x y hxy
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
  · exact tts_split_mark_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0 hcut hcutr
      hcf hct htf hst hlt hS σ j k hj hjM hk hkM x y hxy
  · exact heq H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr cf ct
      hcf hct htf hst hq hS σ j k hj hjM hk hkM x y hxy
  · exact tts_split_mark_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0 hcut hcutr
      hcf hct htf hst hgt hS σ j k hj hjM hk hkM x y hxy

end SkewRestorationBash
