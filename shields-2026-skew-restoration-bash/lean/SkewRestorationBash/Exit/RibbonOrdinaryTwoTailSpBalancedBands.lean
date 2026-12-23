/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidates
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDirect
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveBands
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The bands of the mate in the balanced spanning two-tail sector

The pin words of the mate fix the flags of every window, and a window is the normalized physical
inverse of the board with those flags.  So every band of each reading of the mate is exactly the
normalized inverse of the live candidate board at a live pin and of the zero candidate board at a
zero pin, with no defect.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)
open SkewCoframeRigidity.Coframe (CohField)

/-- **The band of a reading at a pin is the normalized inverse of any board with the flags of its
window.** -/
theorem tts_band_of_board_flags {N M p w : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hN : N + 1 = M * p + w) (hw : w < p) (cD : OrdinaryRibbonGridCuts D.diagram M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (T : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hT : ∀ x : Fin (w + 1), (x ∈ T.rows ↔ Xw D.diagram ((j * p + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ T.cols ↔ Yw D.diagram ((j * p + x.val : ℕ) : ℤ) = 1)) :
    ∃ hg : wholeCreationCoefficients (cellProfile D.diagram).2 D.top 0 = 1,
      oneTailBand D p w j = normalizedInverse (toeplitzGaugeUnit (w + 1) hg) T.physicalInverse := by
  obtain ⟨hg, B, hB, hband⟩ := tts_read_band_board hD D.top hN hw cD hj hjM
  refine ⟨hg, ?_⟩
  have h : B.rows = T.rows ∧ B.cols = T.cols := by
    constructor
    · ext i; rw [(hB i).1, (hT i).1]
    · ext i; rw [(hB i).2, (hT i).2]
  rw [← tts_phys_eq_of_flags B T h.1 h.2]
  exact hband

/-- **The zero candidate board has the zero words of `U` as its flags.** -/
theorem tts_zero_flags_words {D U : Diagram} (hU : IsConnectedSkew U) {w : ℕ}
    (hUw : span U = w) (V Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (q : ℕ)
    (a t' : Fin (w + 1))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Z.rows = V.rows.erase a) (hZc : Z.cols = V.cols.erase t')
    (ha : Xw U (a.val : ℤ) = 1) (ht : Yw U (t'.val : ℤ) = 1)
    (hwords : ∀ c : ℕ, c ≤ w → Xw D ((q + c : ℕ) : ℤ) =
        Xw U (c : ℤ) - (if (c : ℤ) = (a.val : ℤ) then 1 else 0) ∧
      Yw D ((q + c : ℕ) : ℤ) = Yw U (c : ℤ) - (if (c : ℤ) = (t'.val : ℤ) then 1 else 0))
    (i : Fin (w + 1)) :
    (i ∈ Z.rows ↔ Xw D ((q + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ Z.cols ↔ Yw D ((q + i.val : ℕ) : ℤ) = 1) := by
  constructor
  · rw [hZr, Finset.mem_erase, (tts_cand_flags_words hU hUw V hV i).1,
      (hwords i.val (by omega)).1]
    by_cases h : i = a
    · subst h; simp [ha]
    · have h' : (i.val : ℤ) ≠ (a.val : ℤ) := fun e => h (Fin.ext (by exact_mod_cast e))
      simp [h, h']
  · rw [hZc, Finset.mem_erase, (tts_cand_flags_words hU hUw V hV i).2,
      (hwords i.val (by omega)).2]
    by_cases h : i = t'
    · subst h; simp [ht]
    · have h' : (i.val : ℤ) ≠ (t'.val : ℤ) := fun e => h (Fin.ext (by exact_mod_cast e))
      simp [h, h']

/-- **The pin words of the balanced sector, by source bit.**  There is one calibrated overlap `U`
with slots `x`, `y` such that at every interior pin the words of the mate are those of `U` when the
source bit is live and those of `U` with the slots deleted when it is not. -/
theorem tts_balanced_pin_words_bit {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true) :
    ∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧ 0 < x ∧
      x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
      ∀ j : ℕ, 0 < j → j < span χ.D → ∀ c : ℕ, c ≤ χ.ω.width →
        (ordinarySourceLiveBit χ.D j = true →
          Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw U (c : ℤ) ∧
            Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw U (c : ℤ)) ∧
        (ordinarySourceLiveBit χ.D j = false →
          Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
              Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
            Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
              Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0)) := by
  classical
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hα : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := ttAlpha_spec hWc hw0 rfl
  have hlt₀ : ordinarySourceLiveBit (rotate χ.D) j₀ = true := (hna j₀ hj₀ hj₀M).symm.trans hlf
  obtain ⟨Uc, hUc, hUcw, -, x, y, hx0, hxw, hy0, hyw, hcalc, -⟩ :=
    tts_balanced_calibration hχ hW hHH hI hH hs hph hTT hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
      hj₀ hj₀M hlf hlt₀
  refine ⟨Uc, x, y, hUc, hUcw, hx0, hxw, hy0, hyw, hcalc, ?_⟩
  let a : Fin (χ.ω.width + 1) := ⟨x.toNat, by omega⟩
  let b : Fin (χ.ω.width + 1) := ⟨(χ.ω.width - y).toNat, by omega⟩
  have ha : (a.val : ℤ) = x := by simp only [a]; omega
  have hb : (χ.ω.width : ℤ) - b.val = y := by simp only [b]; omega
  have hc1 : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H k = Xw Uc k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw Uc k := by
    intro k hk0 hkw; rw [ha]; exact hcalc.1 k hk0 hkw
  have hc2 : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H ((span χ.D : ℕ) * (χ.ω.period.toNat : ℤ) + k) = Xw Uc k ∧
        Yw H ((span χ.D : ℕ) * (χ.ω.period.toNat : ℤ) + k) =
          Yw Uc k - (if k = (χ.ω.width : ℤ) - b.val then 1 else 0) := by
    intro k hk0 hkw; rw [hb]; exact hcalc.2 k hk0 hkw
  intro j hj hjM c hcw
  have hcw' : (c : ℤ) ≤ χ.ω.width := by exact_mod_cast hcw
  refine ⟨fun hbj => ?_, fun hbj => ?_⟩
  · have hltj : ordinarySourceLiveBit (rotate χ.D) j = true :=
      (hna j hj hjM).symm.trans hbj
    obtain ⟨Uj, hUj, hUjw, -, xj, yj, -, -, -, -, hcalj, hwj⟩ :=
      tts_balanced_calibration hχ hW hHH hI hH hs hph hTT hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
        hj hjM hbj hltj
    obtain ⟨hXYj, -, -⟩ := calibration_unique hcalj hc1 hc2
    have e := hwj c hcw
    have e₁ := hXYj (c : ℤ) (by positivity) hcw'
    rw [e.1, e.2, e₁.1, e₁.2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hr, hc⟩ := tts_zero_zero_pin_words hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M
      hlf hj hjM hbj (c : ℤ) (by positivity) hcw'
    exact ⟨hr.trans (hcalc.1 c (by positivity) hcw').1,
      hc.trans (hcalc.2 c (by positivity) hcw').2⟩

/-- The words of the half-turn of the mate at a pin are the reflected words of the mate at the
reflected pin. -/
theorem tts_turned_words_reflect {H : Diagram} (hH : IsConnectedSkew H) {M p w k c : ℕ}
    (hspan : (span H : ℤ) = (M : ℤ) * p + w) (hk : k ≤ M) (hc : c ≤ w) :
    Xw (rotate H) ((k * p + c : ℕ) : ℤ) = Yw H (((M - k) * p + (w - c) : ℕ) : ℤ) ∧
      Yw (rotate H) ((k * p + c : ℕ) : ℤ) = Xw H (((M - k) * p + (w - c) : ℕ) : ℤ) := by
  have h0 : (0 : ℤ) ≤ ((k * p + c : ℕ) : ℤ) := by positivity
  have h1 : ((k * p + c : ℕ) : ℤ) ≤ (span H : ℤ) := by
    rw [hspan]; push_cast
    have : (k : ℤ) ≤ M := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Int.natCast_nonneg p)
    have : (c : ℤ) ≤ w := by exact_mod_cast hc
    linarith
  have e : (span H : ℤ) - ((k * p + c : ℕ) : ℤ) = (((M - k) * p + (w - c) : ℕ) : ℤ) := by
    rw [hspan]; push_cast
    rw [Nat.cast_sub hk, Nat.cast_sub hc]; ring
  constructor
  · rw [Xw_rotate_eq hH h0 h1, e]
  · rw [Yw_rotate_eq hH h0 h1, e]

/-- **The exact bands of the mate in the balanced spanning sector.**  At every interior pin the
band of the forward reading is the normalized inverse of the live candidate board at a live pin
and of the zero candidate board at a zero pin, in the cap gauge `G` of the reading, and the band of
the turned reading is the same with the turned candidates in the gauge `Go`. -/
theorem tts_balanced_pin_bands {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true) :
    ∃ (U : Diagram) (x y : ℤ) (a t' : Fin (χ.ω.width + 1))
      (V Z Vo Zo : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (hgF : wholeCreationCoefficients (cellProfile H).2
        (oneTailOriginalRead H hH hNH false).top 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile (rotate H)).2
        (oneTailOriginalRead H hH hNH true).top 0 = 1),
      IsConnectedSkew U ∧ span U = χ.ω.width ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
      (a.val : ℤ) = x ∧ (t'.val : ℤ) = y ∧ x ∈ betaX U ∧ y ∈ betaY U ∧
      (∀ i : Fin (χ.ω.width + 1),
        (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase a ∧ Z.cols = V.cols.erase t' ∧
      (∀ i : Fin (χ.ω.width + 1),
        (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows)) ∧
      (∀ i : Fin (χ.ω.width + 1),
        (i ∈ Zo.rows ↔ i.rev ∈ Z.cols) ∧ (i ∈ Zo.cols ↔ i.rev ∈ Z.rows)) ∧
      ordinaryCapTurn Vo.physicalInverse = V.physicalInverse ∧
      ordinaryCapTurn Zo.physicalInverse = Z.physicalInverse ∧
      ordinaryCapTurn V.physicalInverse = Vo.physicalInverse ∧
      ordinaryCapTurn Z.physicalInverse = Zo.physicalInverse ∧
      ∀ k : ℕ, 0 < k → k < span χ.D →
        (ordinarySourceLiveBit χ.D k = true →
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
              normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse ∧
            oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
              normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse) ∧
        (ordinarySourceLiveBit χ.D k = false →
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
              normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) Z.physicalInverse ∧
            oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
              normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Zo.physicalInverse) := by
  classical
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hbit⟩ :=
    tts_balanced_pin_words_bit hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
  have hUwZ : (span U : ℤ) = χ.ω.width := by exact_mod_cast hUw
  have hspanH : (span H : ℤ) = ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + χ.ω.width := by
    rw [hNH]; exact_mod_cast hN
  -- the slots are flags of `U`
  have hHx : Xw H x = 0 ∨ Xw H x = 1 := Xw_bit hH hx0.le (by rw [hspanH]; nlinarith [hxw,
    (Int.natCast_nonneg (span χ.D * χ.ω.period.toNat)), (by positivity : (0 : ℤ) ≤ ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ))])
  have hUx : Xw U x = 0 ∨ Xw U x = 1 := Xw_bit hU hx0.le (by omega)
  have hxX : Xw U x = 1 := by
    have h := (hcal.1 x hx0.le hxw).1
    rw [ite_eq_left rfl] at h
    omega
  have hxU : x ∈ betaX U := by
    rw [mem_betaX_iff_Xw hU]; exact ⟨hx0, by omega, hxX⟩
  have hHy : Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + y) = 0 ∨
      Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + y) = 1 :=
    Yw_bit hH (by positivity) (by rw [hspanH]; push_cast; omega)
  have hUy : Yw U y = 0 ∨ Yw U y = 1 := Yw_bit hU hy0 (by omega)
  have hyY : Yw U y = 1 := by
    have h := (hcal.2 y hy0 hyw.le).2
    rw [ite_eq_left rfl] at h
    omega
  have hyU : y ∈ betaY U := by
    rw [mem_betaY_iff_Yw hU]; exact ⟨hy0, by omega, hyY⟩
  let a : Fin (χ.ω.width + 1) := ⟨x.toNat, by omega⟩
  let t' : Fin (χ.ω.width + 1) := ⟨y.toNat, by omega⟩
  have ha : (a.val : ℤ) = x := by simp only [a]; omega
  have ht' : (t'.val : ℤ) = y := by simp only [t']; omega
  obtain ⟨V, Z, Vo, Zo, hV, hZr, hZc, hVo, hZo, hVt, hVt', hZt, hZt'⟩ :=
    tts_candidate_boards hU hUw (s := a) (t := t') (by rw [ha]; exact hxU) (by rw [ht']; exact hyU)
  have hUr : IsConnectedSkew (rotate U) := isConnectedSkew_rotate hU
  have hUrw : span (rotate U) = χ.ω.width := span_rotate.trans hUw
  obtain ⟨hgF, -⟩ := tts_read_band_board hH (oneTailOriginalRead H hH hNH false).top hN hpw cH
    hj₀ hj₀M
  obtain ⟨hgR, -⟩ := tts_read_band_board hHr (oneTailOriginalRead H hH hNH true).top hN hpw cHr
    hj₀ hj₀M
  refine ⟨U, x, y, a, t', V, Z, Vo, Zo, hgF, hgR, hU, hUw, hcal, ha, ht', hxU, hyU, hV, hZr, hZc,
    hVo, hZo, hVt, hZt, hVt', hZt', ?_⟩
  intro k hk hkM
  have hrfl : ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    rw [ordinary_source_live_bit_reflect hD hI hk hkM, Nat.cast_sub hkM.le]
  have hbk : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = ordinarySourceLiveBit χ.D k :=
    hrfl.symm.trans (hna k hk hkM).symm
  have hk' : 0 < span χ.D - k := by omega
  have hkM' : span χ.D - k < span χ.D := by omega
  have hrefl := fun (c : ℕ) (hc : c ≤ χ.ω.width) =>
    tts_turned_words_reflect hH hspanH hkM.le hc
  have hwc : ∀ c : ℕ, c ≤ χ.ω.width → ((χ.ω.width - c : ℕ) : ℤ) = (span U : ℤ) - c := by
    intro c hc; rw [Nat.cast_sub hc, hUwZ]
  have hXrot : ∀ c : ℕ, c ≤ χ.ω.width → Xw (rotate U) (c : ℤ) = Yw U ((χ.ω.width - c : ℕ) : ℤ) := by
    intro c hc; rw [Xw_rotate_eq hU (by positivity) (by omega), hwc c hc]
  have hYrot : ∀ c : ℕ, c ≤ χ.ω.width → Yw (rotate U) (c : ℤ) = Xw U ((χ.ω.width - c : ℕ) : ℤ) := by
    intro c hc; rw [Yw_rotate_eq hU (by positivity) (by omega), hwc c hc]
  have hrevv : ∀ i : Fin (χ.ω.width + 1), ((i.rev).val : ℤ) = ((χ.ω.width - i.val : ℕ) : ℤ) := by
    intro i; rw [Fin.val_rev]; congr 1; omega
  have hFlagsV := fun i => tts_cand_flags_words hU hUw V hV i
  have hFlagsVo := fun i => tts_cand_flags_words hUr hUrw Vo
    (tts_turned_candidate_words hU hUw V Vo hV hVo) i
  refine ⟨fun hb => ⟨?_, ?_⟩, fun hb => ⟨?_, ?_⟩⟩
  · -- forward, live
    obtain ⟨hg0, h⟩ := tts_band_of_board_flags (oneTailOriginalRead H hH hNH false) hH hN hpw cH hk
      hkM V (fun i => by
        change (i ∈ V.rows ↔ Xw H ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
          (i ∈ V.cols ↔ Yw H ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)
        have hw' := (hbit k hk hkM i.val (by omega)).1 hb
        rw [(hFlagsV i).1, (hFlagsV i).2, hw'.1, hw'.2]
        exact ⟨Iff.rfl, Iff.rfl⟩)
    exact h
  · -- turned, live
    have hb' : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = true := hbk.trans hb
    obtain ⟨hg0, h⟩ := tts_band_of_board_flags (oneTailOriginalRead H hH hNH true) hHr hN hpw cHr hk
      hkM Vo (fun i => by
        change (i ∈ Vo.rows ↔ Xw (rotate H) ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
          (i ∈ Vo.cols ↔ Yw (rotate H) ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)
        have hic : i.val ≤ χ.ω.width := by omega
        have hw' := (hbit (span χ.D - k) hk' hkM' (χ.ω.width - i.val) (by omega)).1 hb'
        rw [(hFlagsVo i).1, (hFlagsVo i).2, (hrefl i.val hic).1, (hrefl i.val hic).2,
          hw'.2, hw'.1, hXrot i.val hic, hYrot i.val hic]
        exact ⟨Iff.rfl, Iff.rfl⟩)
    exact h
  · -- forward, zero
    obtain ⟨hg0, h⟩ := tts_band_of_board_flags (oneTailOriginalRead H hH hNH false) hH hN hpw cH hk
      hkM Z (fun i => by
        change (i ∈ Z.rows ↔ Xw H ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
          (i ∈ Z.cols ↔ Yw H ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)
        exact tts_zero_flags_words hU hUw V Z (k * χ.ω.period.toNat) a t' hV hZr hZc
          (by rw [ha]; exact hxX) (by rw [ht']; exact hyY)
          (fun c hc => by
            have := (hbit k hk hkM c hc).2 hb
            rw [ha, ht']; exact this) i)
    exact h
  · -- turned, zero
    have hb' : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = false := hbk.trans hb
    obtain ⟨hg0, h⟩ := tts_band_of_board_flags (oneTailOriginalRead H hH hNH true) hHr hN hpw cHr hk
      hkM Zo (fun i => by
        change (i ∈ Zo.rows ↔ Xw (rotate H) ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
          (i ∈ Zo.cols ↔ Yw (rotate H) ((k * χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)
        have hic : i.val ≤ χ.ω.width := by omega
        have hw' := (hbit (span χ.D - k) hk' hkM' (χ.ω.width - i.val) (by omega)).2 hb'
        rw [(hZo i).1, (hZo i).2, hZc, hZr, Finset.mem_erase, Finset.mem_erase,
          (hFlagsV i.rev).2, (hFlagsV i.rev).1, (hrefl i.val hic).1, (hrefl i.val hic).2,
          hw'.2, hw'.1]
        have hv : (i.rev).val = χ.ω.width - i.val := by rw [Fin.val_rev]; omega
        have hv' : ((i.rev).val : ℤ) = ((χ.ω.width - i.val : ℕ) : ℤ) := by rw [hv]
        constructor
        · by_cases h1 : i.rev = t'
          · have e : ((χ.ω.width - i.val : ℕ) : ℤ) = y := by rw [← hv', h1, ht']
            rw [e]; simp [h1, hyY]
          · have e : ((χ.ω.width - i.val : ℕ) : ℤ) ≠ y := fun e => h1 (Fin.ext (by
              rw [hv]; have : (t'.val : ℤ) = y := ht'; omega))
            simp [h1, e]
        · by_cases h1 : i.rev = a
          · have e : ((χ.ω.width - i.val : ℕ) : ℤ) = x := by rw [← hv', h1, ha]
            rw [e]; simp [h1, hxX]
          · have e : ((χ.ω.width - i.val : ℕ) : ℤ) ≠ x := fun e => h1 (Fin.ext (by
              rw [hv]; have : (a.val : ℤ) = x := ha; omega))
            simp [h1, e])
    exact h

end SkewRestorationBash
