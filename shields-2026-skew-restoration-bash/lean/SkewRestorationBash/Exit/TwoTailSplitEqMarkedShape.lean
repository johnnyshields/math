/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedReduce
import SkewRestorationBash.Exit.TwoTailSplitEqOrientedOfCaps
import SkewRestorationBash.Exit.TwoTailSplitRowZero
import SkewRestorationBash.Exit.TwoTailSplitPivots
import SkewRestorationBash.Exit.TwoTailSplitMarkExit

/-!
# The shape of the marked gradient sum at equal reader starts with distinct end primes

At `cf = ct` with distinct end primes the owner data of the forward end prime `U` (span
`d = w - cf`) is available (`tts_eq_owner_spec`, `tts_eq_cap_bit_sum`), the oriented occupancy
gives the vanishing of the corner count, the first rows of the marked windows vanish above the
offset `d` (`tts_split_pivot_row0_above_sites`, which does not use the order of the reader starts),
and `mixed_marked_connection_data` then gives the shape of the gradient sum: it vanishes above `d`
and does not vanish at `d`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The proof assembles the owner data, the oriented occupancy and the connection data.
/-- **The shape of the marked gradient sum at equal starts, distinct end primes.**  The index is
`d = w - cf`. -/
theorem tts_eq_marked_shape {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hD : TtsEndDistinct χ hF hNF cf.val) :
    TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) (χ.ω.width - cf.val) ≠ 0 ∧
      ∀ q, χ.ω.width - cf.val < q →
        TtsMarkedGradSum H hH hNH χ.ω.period.toNat (span χ.D) q = 0 := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := tts_eq_owner_spec hχ hW hHH hI hph ht0 hF
    hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hcq hcuts U hU hcN hwN hspanU hprime
    (hD.fwd U hcN hwN hprime)
  have hsum := tts_eq_cap_bit_sum hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct hcq hcuts U hU hcN hwN hspanU hprime (hD.fwd U hcN hwN hprime)
  obtain ⟨-, hYint, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF
    hFTop hAE hcuts.1 hcuts.2
  obtain ⟨hXint, -, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF
    hFTop hAE hcuts.1 hcuts.2
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, -, -, -, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := tts_split_pivot_row0_above_sites hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcuts
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨hnz, fun q hq => ?_⟩
  have h1 := hzero 1 le_rfl (by omega) q hq
  have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) q hq
  unfold TtsMarkedGradSum
  rw [h1, h2]
  simp

/-- **The exclusion at the owner offset, at equal starts with distinct end primes.**  The single
open input of the distinct-prime stationarity: no change of the marked windows at the offset
`d = w - cf`. -/
def TtsEqExcludedDistinct : Prop :=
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
    (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
       TtsEndDistinct χ hF hNF' cf.val) →
    3 ≤ span χ.D →
    BalancedOffsetExcluded (ttsMarkedFamily H hH hNH χ.ω.period.toNat χ.ω.width)
      (span χ.D - 1) (χ.ω.width - cf.val)

set_option maxHeartbeats 3200000 in
-- The proof assembles the shape, the exclusion and the stationarity in one context.
/-- **The distinct-prime equal-start stationarity from the exclusion at the owner offset.** -/
theorem tts_splitZeroMarkEqualDistinct_of_excluded (hex : TtsEqExcludedDistinct) :
    tts_SplitZeroMarkEqualDistinct := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hq
    hcuts hD σ j k hj hjM hk hkM x y hxy
  classical
  by_cases hM2 : span χ.D = 2
  · have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1; rfl
  have hM3 : 3 ≤ span χ.D := by
    obtain ⟨hM, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
    omega
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hs0', ht0, hnon'⟩ := hTT
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hz0 hcuts
  obtain ⟨hnz, habove⟩ := tts_eq_marked_shape hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hz0
    hM3 hcut hcutr hcf hct htf hst hq hcuts (hD hF hNF)
  exact tts_marked_stationary_of_shape hχ hW hI hF hNF hH hs hNH hsrc (d := χ.ω.width - cf.val)
    (by omega) ⟨habove, hnz⟩
    (hex H χ N s t hχ hW hHH hI hH hs hph ⟨hs0', ht0, hnon'⟩ hNF hNH hz0 hz1 hcut hcutr cf ct hcf
      hct htf hst hq hcuts hD hM3) σ j k hj hjM hk hkM x y hxy

end SkewRestorationBash
