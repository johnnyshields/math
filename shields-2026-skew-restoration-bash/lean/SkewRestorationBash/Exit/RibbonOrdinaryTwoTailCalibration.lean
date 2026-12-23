/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceReference
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapReturn
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailContacts
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapFlags

/-!
# Calibrated caps of the mate at an allocated live witness, two tails

Sector: the native zero board of the source mark does not span.  Both mate caps omit one row of
a connected full mark \(U\), and the contact gap is \(x-y=s-t\).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Physical

variable {w N p j : ℕ}

-- TODO-COPIED: `ordinary_one_tail_calibrated_zero_nonspanning`; the quadratic vanishing of the
-- mate's slopes comes from `ordinary_two_tail_pinch_of_cellSchur_eq` (source zero board
-- nonspanning), where one tail had it from the vanishing source slope.
set_option maxHeartbeats 1000000 in
theorem two_tail_calibrated_zero_nonspanning {H U : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s t a b : ℤ} (hph : χ.ω.IsPhases s t) (hshort : s < χ.ω.widthZ) (htpos : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hw : SkewGluing.span U = χ.ω.width)
    (ha : a ∈ ordinaryFullRows U) (hb : b ∈ ordinaryFullCols U)
    (hlabels : OrdinarySourceCapLabels H U a b) :
    ¬ OrdinaryZeroSpans U a b := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, _, _, _, _, _, _, hcut, hcutR⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hc : HasPhysicalSquareCutBefore H (SkewGluing.span U + 1) := by
    rw [hw]
    simpa only [Nat.zero_mul, Nat.zero_add] using hcut.2 0 (by omega)
  have hr : HasPhysicalSquareCutBefore (rotate H) (SkewGluing.span U + 1) := by
    rw [hw]
    simpa only [Nat.zero_mul, Nat.zero_add] using hcutR.2 0 (by omega)
  have hq : ∀ k ≤ χ.ω.width, (directedMarkedCapSlope H χ.ω.width *
      directedMarkedCapSlope (rotate H) χ.ω.width).coeff k = 0 := fun k hk =>
    (ordinary_two_tail_pinch_of_cellSchur_eq hω hHH hper hph hshort htpos hχ.1.1 hH hs hnon 0 k hk).2
  have hqU (k : ℕ) (hk : k ≤ SkewGluing.span U) :
      (directedMarkedCapSlope H (SkewGluing.span U) *
        directedMarkedCapSlope (rotate H) (SkewGluing.span U)).coeff k = 0 := by
    rw [hw]
    exact hq k (hw ▸ hk)
  exact ordinary_balanced_candidate_zero_nonspanning hH hU hc hr ha hb hlabels hqU

-- TODO-COPIED: `calibrated_slot_labels` and `ordinary_one_tail_calibrated_original_at_witness`.
private noncomputable def two_tail_slot_labels {H U : Diagram} (hU : IsConnectedSkew U)
    (hw : span U = w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (C : OneTailClosedFlags U w) (C' : OneTailClosedFlags (rotate U) w)
    (a b : Fin (w + 1)) (ha : C.OmitsRow A.physicalBoard a) (hb : C'.OmitsRow B.physicalBoard b) :
    OrdinarySourceCapLabels H U (a.val : ℤ) ((w : ℤ) - b.val) := by
  subst w
  exact ordinary_one_tail_actual_labels_of_omits hU A B C C' a b ha hb


set_option maxHeartbeats 1200000 in
-- The map keeps each bound and each cap in the original dependent frame.
/-- Calibrate the actual two caps at an allocated original live witness.
The true weighted trace fixes the contact gap. The original quadratic
cap identity excludes a spanning zero choice even when both actual
terminal cap rows remain. No conclusion about an unseen zero head is used. -/
theorem two_tail_calibrated_original_at_witness {H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hshort : s < χ.ω.widthZ) (htpos : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hj : 0 < j) (hjM : j < span χ.D)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (α : markedCapLowerField χ.ω.width) (σ τ : Bool)
    (src : ∀ i : Bool, OneTailActualCap
      (if i then rotate (χ.ω.compose χ.D) else χ.ω.compose χ.D) χ.ω.width)
    (mate : ∀ i : Bool, OneTailActualCap (if i then rotate H else H) χ.ω.width)
    (S : OneTailSingleTensor α
      (fun i => liveCapGaugeResidue α (src i).lowerInverse (src i).no_zero)
      (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF)
      χ.ω.period.toNat j hJ σ)
    (T : OneTailSingleTensor α
      (fun i => liveCapGaugeResidue α (mate i).lowerInverse (mate i).no_zero)
      (oneTailOriginalRead H hH hNH) χ.ω.period.toNat j hJ τ)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hPair : S.head false + S.head true = T.head false + T.head true)
    (hLive : ordinarySourceLiveBit (if σ then rotate χ.D else χ.D) j = true) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (a b : Fin (w + 1)),
      let x := (a.val : ℤ)
      let y := (w : ℤ) - b.val
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow (mate false).physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow (mate true).physicalBoard b ∧
      cellSchur χ.ω.W = cellSchur U ∧
      x - y = s - t ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧ y < w ∧
      ¬ OrdinaryZeroSpans U x y ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U k ∧
          Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) := by
  intro M p w
  let F := χ.ω.compose χ.D
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw, hp, _, hSpanH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  obtain ⟨a, b₀, ha, hb₀, h₀, h₁, _, _⟩ :=
    two_tail_source_cap_flags hω hHH hper hχ.1.1 hph htpos hNF (src false) (src true)
  let C := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  let C' := OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) span_rotate
  obtain ⟨f, hf, hRef⟩ := two_tail_original_source_reference hχ hW hHH hI hph
    hF hNF hN hw hp hjM hj cF cFr α hMono src C C' a b₀ h₀ h₁ hJ σ S hLive
  obtain ⟨U, hU, hUw, _, hUm, ⟨P⟩⟩ := ordinary_one_tail_actual_mate_atlas
    hH hNH hw (by omega) hj hjM cH cHr T
  have hWU := ordinary_no_tail_same_monic_schur hWc hU (hMono.symm.trans hUm)
  have hMono' := hMono.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
    (cellSchur_rotate χ.ω.W).symm)
  obtain ⟨b, c, hB, hC⟩ := two_tail_calibrated_caps_from_pair hχ hW hHH hI hH hEq
    hph hU hUw hWU α hMono hMono' src mate C C' a b₀ h₀ h₁
    (S.head false + S.head true) T.head hPair f hf hRef τ P T.regular
  let U₀ := OneTailClosedFlags.ofSpan U hU hUw
  let U₁ := OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU) (span_rotate.trans hUw)
  have hCap := ordinary_one_tail_original_true_cap_pair hF hH hEq hNF hNH hN hp hM
    cF cFr cH cHr (src false) (src true) (mate false) (mate true)
  have hWeight := two_tail_contacts_of_literal_caps hWc hU hWU C C' U₀ U₁
    (src false).physicalBoard (src true).physicalBoard
    (mate false).physicalBoard (mate true).physicalBoard a b c b₀ h₀ h₁ hB hC hCap
  have d : 0 < (M : ℤ) * p := mul_pos (by omega) (by omega)
  have hSize : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hSpanH
  have hC₀ : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hC₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨hB₀, hBw, hC₀', hCw, hBr, hCc, hFirst, hLast⟩ :=
    ordinary_one_tail_end_words_of_calibrated_caps hH hU hNH hw hUw d hSize hC₀ hC₁
      (mate false) (mate true) U₀ U₁ b c hB hC
  have hRows : (b.val : ℤ) ∈ ordinaryFullRows U := by
    simpa only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hU,
      ordinaryFullRows, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI] using hBr
  have hCols : ((w : ℤ) - c.val) ∈ ordinaryFullCols U := by
    simpa only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hU,
      ordinaryFullCols, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC] using hCc
  have hLabels := two_tail_slot_labels hU hUw (mate false) (mate true) U₀ U₁ b c hB hC
  have hZero := two_tail_calibrated_zero_nonspanning hχ hW hHH hI hH hU hEq
    hph hshort htpos hnon hUw hRows hCols hLabels
  exact ⟨U, hU, hUw, b, c, hB, hC, hWU, by have := hWeight.1; omega, hB₀, hBw, hC₀', hCw,
    hZero, hFirst, hLast⟩


-- TODO-COPIED: `ordinary_one_tail_calibrated_original_caps`.
/-- The asymmetric original pair supplies its own full literal marked
occurrence and both actual calibrated caps. The only normalizing
translation is of the source presentation; the specified mate is never
replaced by a representative of its class. -/
theorem two_tail_calibrated_original_caps {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hshort : s < χ.ω.widthZ) (htpos : 0 < t) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    ∃ (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
      (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (a b : Fin (w + 1)),
      let x := (a.val : ℤ)
      let y := (w : ℤ) - b.val
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow B.physicalBoard b ∧
      cellSchur χ.ω.W = cellSchur U ∧
      x - y = s - t ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧ y < w ∧
      ¬ OrdinaryZeroSpans U x y ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U k ∧
          Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) := by
  intro M p w
  let F₀ := χ.ω.compose χ.D
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v F₀ := hv
  have hc : χ.IsSourceMinimal F₀ := (Chart.isSourceMinimal_translate_iff χ F₀ v).mp
    (by rwa [← ht])
  have hEq₀ : cellSchur F₀ = cellSchur H := by
    rwa [ht, cellSchur_translate] at hEq
  have hω : χ.ω.IsLegalNonempty := ⟨hc.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hc.1.two_le_period
  obtain ⟨_, _, _, _, hHspan, _, _, _, _⟩ := ordinary_one_tail_original_grid
    hc hW hI hH hEq₀
  let n := span H - 1
  have hn : n + 1 = span H := Nat.sub_add_cancel (by have := span_pos hH; omega)
  have hN : n + 1 = M * p + w := hn.trans hHspan
  obtain ⟨hNF, hNH, hJ, src, mate, α, σ, τ, S, T, hMono, hPair, hLive⟩ :=
    two_tail_first_live_of_original hω hHH hp hc.1.1 hI hph hshort htpos hnon hH hEq₀ hj hjM hAs hN
  obtain ⟨U, hU, hUw, a, b, hCaps⟩ := two_tail_calibrated_original_at_witness
    hc hW hHH hI hH hEq₀ hph hshort htpos hnon hj hjM hN hNF hNH hJ α σ τ src mate S T hMono hPair hLive
  exact ⟨mate false, mate true, U, hU, hUw, a, b, hCaps⟩


end Physical

end SkewRestorationBash
