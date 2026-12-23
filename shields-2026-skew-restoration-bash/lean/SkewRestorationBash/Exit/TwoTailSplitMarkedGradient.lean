/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedGradient
import SkewRestorationBash.Exit.TwoTailSplitMarkedStationary
import SkewRestorationBash.Exit.TwoTailSplitOwnerData
import SkewRestorationBash.Exit.TwoTailSplitOwnerSpec
import SkewRestorationBash.Exit.TwoTailSplitOwnerSpecTurned
import SkewRestorationBash.Exit.TwoTailSplitCapBitSum
import SkewRestorationBash.Exit.TwoTailSplitCapBitSumTurned
import SkewRestorationBash.Exit.TwoTailSplitRowZero
/-!
# The marked gradient of the split-zero mate at the owner offset

Split-zero analog of `mixed_c_marked_gradient_of_excluded_forward` and `mixed_c_marked_gradient_of_excluded_turned`.  The
gradient is half the sum of the two outer-stride first-row connection differences, so the outer-stride
bias holds by definition at every `q`.  It vanishes above the width and at every `q` above the owner
offset `d` (rows vanish above `d`), and is nonzero at `d`: the residues at the terminal prime of the
two differences are equal and nonzero (`mixed_marked_connection_data`).  So its greatest nonzero index
is `d`, and the exclusion required is exactly the exclusion of a change of the marked windows at the
offset `d`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 3200000 in
/-- **The marked gradient of the split-zero mate, forward owner, from the exclusion at the owner
offset.**  The gradient is half the sum of the two outer-stride first-row connection differences,
so the outer-stride bias holds by definition at every `q`.  It vanishes above the width (square cut
beyond the window), vanishes at every `q > d = w - c_f` (rows vanish above `d`), and is nonzero at
`d`: the residues at the terminal prime of the two differences are equal and nonzero
(`mixed_marked_connection_data`).  So its greatest nonzero index is `d`, and the exclusion required
is exactly `hMarkedExcluded`, the exclusion of a change of the marked windows at the offset `d`.

**Conditional on that exclusion, which is not proved here.** -/
theorem tts_split_marked_gradient_of_excluded_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - cf.val)) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := tts_split_owner_spec hχ hW hHH hI hph ht0 hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
  have hsum := tts_split_cap_bit_sum hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hct
    hlt hcuts U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hcuts.1 hcuts.2
  obtain ⟨hXint, -, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hcuts.1 hcuts.2
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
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
  have hrow := tts_split_pivot_row0_above_sites hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcuts
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    have hBd : B = χ.ω.width - cf.val := by
      by_contra hBd
      rcases lt_or_gt_of_ne hBd with hlt' | hgt
      · apply hnz
        have h0 := habove (χ.ω.width - cf.val) hlt'
        simp only at h0
        have := h0
        field_simp at this
        linear_combination this
      · apply hne
        have h1 := hzero 1 le_rfl (by omega) B hgt
        have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) B hgt
        simp only
        rw [h1, h2]
        simp
    subst hBd
    exact hMarkedExcluded

set_option maxHeartbeats 3200000 in
/-- **The marked gradient of the split-zero mate, turned owner, from the exclusion at the owner
offset.**  The gradient is half the sum of the two outer-stride first-row connection differences,
so the outer-stride bias holds by definition at every `q`.  It vanishes above the width (square cut
beyond the window), vanishes at every `q > d = w - c_t` (rows vanish above `d`), and is nonzero at
`d`: the residues at the terminal prime of the two differences are equal and nonzero
(`mixed_marked_connection_data`).  So its greatest nonzero index is `d`, and the exclusion required
is exactly `hMarkedExcluded`, the exclusion of a change of the marked windows at the offset `d`.

**Conditional on that exclusion, which is not proved here.** -/
theorem tts_split_marked_gradient_of_excluded_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - ct.val)) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) := by
  classical
  have hct1 := ct.isLt
  have hct0 := hct.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hcutr hct
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := tts_split_owner_spec_turned hχ hW hHH hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
  have hsum := tts_split_cap_bit_sum_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct hlt hcuts U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hcuts.1 hcuts.2
  obtain ⟨hXint, -, -⟩ := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hcuts.1 hcuts.2
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - ct.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - ct.val), h1⟩ : Fin (N + 1)) = ⟨ct.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, -, -, -, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := tts_split_pivot_row0_above_sites hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hsrc := tts_split_source_marked_const hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcuts
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    have hBd : B = χ.ω.width - ct.val := by
      by_contra hBd
      rcases lt_or_gt_of_ne hBd with hlt' | hgt
      · apply hnz
        have h0 := habove (χ.ω.width - ct.val) hlt'
        simp only at h0
        have := h0
        field_simp at this
        linear_combination this
      · apply hne
        have h1 := hzero 1 le_rfl (by omega) B hgt
        have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) B hgt
        simp only
        rw [h1, h2]
        simp
    subst hBd
    exact hMarkedExcluded

end SkewRestorationBash
