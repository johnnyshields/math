/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceCleared
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuildZm
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSum

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceCleared.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tts_` prefix.
-/

/-!
# The cleared live identity of the source at a live pin

At a pin where the forward source reading is live, the window carries the words of the mark, the
actual cap omits one row of the mark's closed flags, and the cleared live identity of the window
against the cap window follows.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The cleared live identity of the forward source reading at a live pin. -/
theorem tts_source_cleared_live_forward {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D j = true) :
    let F := χ.ω.compose χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    positiveRawEmbedding (ordinaryBalancedRaw w α) •
        oneTailBand (oneTailOriginalRead F (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hNF false) p w j =
      positiveRawEmbedding (ordinaryBalancedRaw w α) •
        oneTailBand (oneTailOriginalRead F (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hNF false) p w 0 -
      coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
        ((cellPhysicalCoframe (rotate χ.ω.W) : PowerSeries PhysicalCoframeField) *
          (directedMarkedCap F w : PowerSeries PhysicalCoframeField))) := by
  intro F p w
  have hF : IsConnectedSkew F := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hN : N + 1 = span χ.D * p + w := by rw [← hNF]; exact hSF
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  have hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hF).symm.trans (by exact_mod_cast hNF)
  have hjb : j * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hw0b : 0 + (w + 1) ≤ N + 1 := by omega
  have hcap : HasPhysicalSquareCutBefore F (w + 1) := by
    simpa using cF.2 0 (by omega)
  have hcapT : HasPhysicalSquareCutBefore (rotate F) (w + 1) := by
    simpa using cFr.2 0 (by omega)
  have hl : HasPhysicalSquareCutBefore F (j * p) := cF.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore F (j * p + (w + 1)) := by
    rw [← Nat.add_assoc]; exact cF.2 j hjM
  have hwords : ∀ k : ℕ, k ≤ w → Xw F ((j * p + k : ℕ) : ℤ) = Xw χ.ω.W (k : ℤ) ∧
      Yw F ((j * p + k : ℕ) : ℤ) = Yw χ.ω.W (k : ℤ) :=
    fun k hk => source_live_pin_words hχ hW hHH hI hph hj hjM hlive k hk
  have hg : wholeCreationCoefficients (cellProfile F).2 hTop 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
  let A : OneTailActualCap F w := OneTailActualCap.ofCut F w hcap
  let B : OneTailActualCap (rotate F) w := OneTailActualCap.ofCut (rotate F) w hcapT
  obtain ⟨a, b₀, -, -, hA, -, -, -⟩ := two_tail_source_cap_flags hωL hHH hp2 hχ.1.1 hph hTT.2.1 hNF A B
  have key := mate_cleared_live_window hF hWc hTop (t₁ := j * p) (a := 0) (Nat.mul_pos hj (Nat.lt_of_le_of_lt (Nat.zero_le _) hpw)) hjb hw0b
    (Nat.lt_of_succ_le (by simpa using hw0b)) hl hr hcap hwords rfl hw0 α hα A a hA hg
  have e : ∀ jj (hb : jj * p + (w + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead F hF hNF false) p w jj =
        (emptyRibbonPhysicalQ F hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have wc : ∀ {a a' : ℕ} (h : a = a') (hb : a + (w + 1) ≤ N + 1) (hb' : a' + (w + 1) ≤ N + 1),
      (emptyRibbonPhysicalQ F hTop).submatrix (strideWindow hb) (strideWindow hb) =
        (emptyRibbonPhysicalQ F hTop).submatrix (strideWindow hb') (strideWindow hb') := by
    intro a a' h hb hb'
    subst h
    rfl
  have e0 : oneTailBand (oneTailOriginalRead F hF hNF false) p w 0 =
      (emptyRibbonPhysicalQ F hTop).submatrix (strideWindow hw0b) (strideWindow hw0b) :=
    (e 0 (by simpa using hw0b)).trans (wc (Nat.zero_mul p) _ _)
  rw [e j hjb, e0]
  exact key

/-- The cleared live identity of the turned source reading at a live pin. -/
theorem tts_source_cleared_live_turned {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) j = true) :
    let F := χ.ω.compose χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    positiveRawEmbedding (ordinaryBalancedRaw w α) •
        oneTailBand (oneTailOriginalRead F (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hNF true) p w j =
      positiveRawEmbedding (ordinaryBalancedRaw w α) •
        oneTailBand (oneTailOriginalRead F (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hNF true) p w 0 -
      coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
        ((cellPhysicalCoframe (rotate (rotate χ.ω.W)) : PowerSeries PhysicalCoframeField) *
          (directedMarkedCap (rotate F) w : PowerSeries PhysicalCoframeField))) := by
  intro F p w
  have hF : IsConnectedSkew F := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hN : N + 1 = span χ.D * p + w := by rw [← hNF]; exact hSF
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  have hspanr : span (rotate F) = N + 1 := by rw [span_rotate]; exact hNF
  have hTop : (cellProfile (rotate F)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hFr).symm.trans (by exact_mod_cast hspanr)
  have hjb : j * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hw0b : 0 + (w + 1) ≤ N + 1 := by omega
  have hcap : HasPhysicalSquareCutBefore F (w + 1) := by
    simpa using cF.2 0 (by omega)
  have hcapT : HasPhysicalSquareCutBefore (rotate F) (w + 1) := by
    simpa using cFr.2 0 (by omega)
  have hl : HasPhysicalSquareCutBefore (rotate F) (j * p) := cFr.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore (rotate F) (j * p + (w + 1)) := by
    rw [← Nat.add_assoc]; exact cFr.2 j hjM
  have hwords : ∀ k : ℕ, k ≤ w → Xw (rotate F) ((j * p + k : ℕ) : ℤ) = Xw (rotate χ.ω.W) (k : ℤ) ∧
      Yw (rotate F) ((j * p + k : ℕ) : ℤ) = Yw (rotate χ.ω.W) (k : ℤ) :=
    fun k hk => source_turned_live_pin_words hχ hW hHH hI hph hj hjM hlive hSF k hk
  have hg : wholeCreationCoefficients (cellProfile (rotate F)).2 hTop 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
  have hαr : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 := by
    rw [hα]
    exact (ordinary_no_tail_monic_of_connected_whole_eq hWr hWc span_rotate
      (cellSchur_rotate χ.ω.W)).symm
  let A : OneTailActualCap F w := OneTailActualCap.ofCut F w hcap
  let B : OneTailActualCap (rotate F) w := OneTailActualCap.ofCut (rotate F) w hcapT
  obtain ⟨a, b₀, -, -, -, hB, -, -⟩ := two_tail_source_cap_flags hωL hHH hp2 hχ.1.1 hph hTT.2.1 hNF A B
  have key := mate_cleared_live_window hFr hWr hTop (t₁ := j * p) (a := 0)
    (Nat.mul_pos hj (Nat.lt_of_le_of_lt (Nat.zero_le _) hpw)) hjb hw0b
    (Nat.lt_of_succ_le (by simpa using hw0b)) hl hr hcapT hwords span_rotate hw0 α hαr B
    b₀ hB hg
  have e : ∀ jj (hb : jj * p + (w + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead F hF hNF true) p w jj =
        (emptyRibbonPhysicalQ (rotate F) hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have wc : ∀ {a a' : ℕ} (h : a = a') (hb : a + (w + 1) ≤ N + 1) (hb' : a' + (w + 1) ≤ N + 1),
      (emptyRibbonPhysicalQ (rotate F) hTop).submatrix (strideWindow hb) (strideWindow hb) =
        (emptyRibbonPhysicalQ (rotate F) hTop).submatrix (strideWindow hb') (strideWindow hb') := by
    intro a a' h hb hb'
    subst h
    rfl
  have e0 : oneTailBand (oneTailOriginalRead F hF hNF true) p w 0 =
      (emptyRibbonPhysicalQ (rotate F) hTop).submatrix (strideWindow hw0b) (strideWindow hw0b) :=
    (e 0 (by simpa using hw0b)).trans (wc (Nat.zero_mul p) _ _)
  rw [e j hjb, e0]
  exact key

end SkewRestorationBash
