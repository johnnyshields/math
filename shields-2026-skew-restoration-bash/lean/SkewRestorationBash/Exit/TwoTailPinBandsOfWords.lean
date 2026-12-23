/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedBands

/-!
# The bands of the mate from the pin words

`tts_balanced_pin_bands` with the calibrated overlap and the pin words as hypotheses, so that a
sector that supplies its own overlap (a live pin, or every pin zero in both readings) reads the
exact bands of both readings of the mate without a live pin.

Sorry-free.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)
open SkewCoframeRigidity.Coframe (CohField)

/-- **The exact bands of the mate in the balanced spanning sector.**  At every interior pin the
band of the forward reading is the normalized inverse of the live candidate board at a live pin
and of the zero candidate board at a zero pin, in the cap gauge `G` of the reading, and the band of
the turned reading is the same with the turned candidates in the gauge `Go`. -/
theorem tts_pin_bands_of_words {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {U : Diagram} {x y : ℤ} (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hx0 : 0 < x) (hxw : x ≤ χ.ω.width) (hy0 : 0 ≤ y) (hyw : y < χ.ω.width)
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hbit : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ c : ℕ, c ≤ χ.ω.width →
      (ordinarySourceLiveBit χ.D j = true →
        Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw U (c : ℤ) ∧
          Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw U (c : ℤ)) ∧
      (ordinarySourceLiveBit χ.D j = false →
        Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
          Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0))) :
    ∃ (a t' : Fin (χ.ω.width + 1))
      (V Z Vo Zo : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
      (hgF : wholeCreationCoefficients (cellProfile H).2
        (oneTailOriginalRead H hH hNH false).top 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile (rotate H)).2
        (oneTailOriginalRead H hH hNH true).top 0 = 1),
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
  have hUwZ : (span U : ℤ) = χ.ω.width := by exact_mod_cast hUw
  have hspanH : (span H : ℤ) = ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + χ.ω.width := by
    rw [hNH]; exact_mod_cast hN
  -- the slots are flags of `U`
  have hHx : Xw H x = 0 ∨ Xw H x = 1 := Xw_bit hH hx0.le (by rw [hspanH]; nlinarith [hxw,
    (Int.natCast_nonneg (span χ.D * χ.ω.period.toNat)),
    (by positivity : (0 : ℤ) ≤ ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ))])
  have hUx : Xw U x = 0 ∨ Xw U x = 1 := Xw_bit hU hx0.le (by omega)
  have hxX : Xw U x = 1 := by
    have h := (hcal.1 x hx0.le hxw).1
    rw [ite_eq_left rfl] at h
    omega
  have hxU : x ∈ betaX U := by
    rw [mem_betaX_iff_Xw hU]; exact ⟨hx0, by omega, hxX⟩
  have hHy : Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + y) = 0 ∨
      Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + y) = 1 :=
    Yw_bit hH (by positivity) (by rw [hspanH]; omega)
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
    (Nat.one_pos : 0 < 1) (by omega)
  obtain ⟨hgR, -⟩ := tts_read_band_board hHr (oneTailOriginalRead H hH hNH true).top hN hpw cHr
    (Nat.one_pos : 0 < 1) (by omega)
  refine ⟨a, t', V, Z, Vo, Zo, hgF, hgR, ha, ht', hxU, hyU, hV, hZr, hZc,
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
