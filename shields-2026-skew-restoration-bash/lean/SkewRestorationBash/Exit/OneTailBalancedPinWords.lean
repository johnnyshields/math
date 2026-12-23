/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailLiveSiteWindows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble
import SkewRestorationBash.UpperRecognition

/-!
# The flags of a window from the upper band of a reading's board

A window whose entries on and above the diagonal are those of the normalization, by a reading, of a
gap board has exactly the flags of that board.  This reads the words of an interior pin of the
mate off the zero board of its reading.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The flags of a window from its upper band.** -/
theorem window_flags_of_upper_board {n : ℕ} {κ : CohField} (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {w t : ℕ} (ht0 : 0 + (w + 1) ≤ n + 1) (hl0 : HasPhysicalSquareCutBefore D 0)
    (hr0 : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (S : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) κ)
    (hrows0 : ∀ x : Fin (w + 1), x ∈ S.cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols0 : ∀ x : Fin (w + 1), x ∈ S.cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile D).2 hD))
    (ht : t + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + (w + 1)))
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hupper : ∀ i j : Fin (w + 1), i ≤ j →
      (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) i j =
        S.normalized B.physicalInverse i j) :
    (∀ x : Fin (w + 1), x ∈ B.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD)) ∧
    (∀ x : Fin (w + 1), x ∈ B.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) := by
  obtain ⟨hg, s, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ := link_window_data' D hD ht hl hr
  have hG := reading_gauge_eq_whole D hD ht0 hl0 hr0 S hrows0 hcols0 hg
  have hGu : toeplitzGaugeUnit (w + 1) hg = capSeriesGauge w S.gauge := Units.ext hG
  have toeplitzLow (a : ℕ → CohField) :
      (Shields.toeplitzLower a (w + 1)).IsLowerTriangular := by
    intro i j hij
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hRaw : (physicalRawMatrix (w + 1)).IsLowerTriangular := toeplitzLow physicalLetters
  have hGl : (↑(toeplitzGaugeUnit (w + 1) hg) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField).IsLowerTriangular :=
    toeplitzLow _
  have hcomp : ∀ i j : Fin (w + 1), i ≤ j →
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) i j =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) B.inverse) i j := by
    intro i j hij
    rw [← hQ, hupper i j hij]
    unfold OrdinaryBalancedReading.normalized
    rw [hGu]
    rfl
  obtain ⟨hrr, hcc, -⟩ := upper_recognition r c (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols))
    (physicalRawMatrix (w + 1)) hRaw V B.inverse iAB iBA B.raw_mul_inverse B.inverse_mul_raw
    (toeplitzGaugeUnit (w + 1) hg) (toeplitzGaugeUnit (w + 1) hg) hGl hGl hcomp
  constructor
  · intro x
    rw [← hR x, hrr]
    simp
  · intro x
    rw [← hC x, hcc]
    simp

/-- **The interior pin words of the mate of a balanced source.**  The two marked bands of the
forward mate at every interior pin are the zero reference of the first reading, minus the
live-site correction when the source bit is live, plus a defect vanishing on and above the
diagonal.  The pin words are those of the overlap at a live pin and those of the overlap with the
row slot `a` and the column slot `w - b` deleted at a zero pin. -/
theorem balanced_pin_words {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {α : markedCapLowerField χ.ω.width}
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width) (ordinaryBalancedRaw χ.ω.width α))
    (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hwords₀ : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
        Yw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ))
    (hax : (a.val : ℤ) ∈ betaX U) (hbY : ((χ.ω.width : ℤ) - b.val) ∈ betaY U)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
      (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Ra.zero.rows = Ra.live.rows.erase a) (hZc : Ra.zero.cols = Ra.live.cols.erase b.rev)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hcap : Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard)
    (hband : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb + X k)
    (hX : ∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width (a.val : ℤ)
      ((χ.ω.width : ℤ) - b.val) := by
  classical
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hfit : ∀ j, j < span χ.D → j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro j hj
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have ht0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by have := hfit 0 (by omega); omega
  have hl0 : HasPhysicalSquareCutBefore H 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hc0 : HasPhysicalSquareCutBefore H (0 + (χ.ω.width + 1)) := by simpa using hd₀
  have hAc := cap_window_flags H hTop ht0 hd₀ (OneTailActualCap.ofCut H χ.ω.width hd₀)
  have hcr : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Ra).cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop) := fun x => by
    rw [show (mappedReading Ra).cap.rows = Ra.cap.rows from rfl, hcap]; exact hAc.1 x
  have hcc : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Ra).cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop) := fun x => by
    rw [show (mappedReading Ra).cap.cols = Ra.cap.cols from rfl, hcap]; exact hAc.2 x
  have hxw : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ≤ span U := fun x => by
    rw [hUw]; exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have hbit : ∀ k, 0 < k → k < span χ.D →
      ordinarySourceLiveBit χ.D k = true ∨ ordinarySourceLiveBit χ.D k = false := by
    intro k _ _; cases ordinarySourceLiveBit χ.D k <;> simp
  have e : ∀ k (hb : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun k hb => dite_eq_left hb
  intro jj hj0 hjj c hc0' hcw
  lift jj to ℕ using hj0.le
  lift c to ℕ using hc0'
  have hjj' : jj < span χ.D := by exact_mod_cast hjj
  have hj0' : 0 < jj := by exact_mod_cast hj0
  have hcw' : c ≤ χ.ω.width := by exact_mod_cast hcw
  have hcast : ((jj : ℤ) * (χ.ω.period.toNat : ℤ) + (c : ℤ)) =
      ((jj * χ.ω.period.toNat + c : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  rcases hbit jj hj0' hjj' with hb | hb
  · left
    have hupper : ∀ i k : Fin (χ.ω.width + 1), i ≤ k →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width jj i k =
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j₀ i k := by
      intro i k hik
      have h1 := congrFun (congrFun (hband jj hj0' hjj') i) k
      have h2 := congrFun (congrFun (hband j₀ hj₀ hjM₀) i) k
      rw [hb] at h1
      rw [hlf₀] at h2
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at h1 h2
      rw [h1, h2, hX jj hjj'.le i k hik, hX j₀ hjM₀.le i k hik]
    obtain ⟨e1, e2⟩ := pin_words_eq_of_upper hH hNH hN hpw cH hj0' hjj' hj₀ hjM₀ hupper c hcw'
    obtain ⟨u1, u2⟩ := hwords₀ c hcw'
    exact ⟨e1.trans u1, e2.trans u2⟩
  · right
    have hupper : ∀ i k : Fin (χ.ω.width + 1), i ≤ k →
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow (hfit jj hjj'))
            (strideWindow (hfit jj hjj')) i k =
          (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse i k := by
      intro i k hik
      have h1 := congrFun (congrFun (hband jj hj0' hjj') i) k
      rw [hb] at h1
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at h1
      rw [← e jj (hfit jj hjj'), h1, hX jj hjj'.le i k hik]
      simp [eloopBit]
    obtain ⟨hrw, hcw2⟩ := window_flags_of_upper_board H hTop (κ := positiveRawEmbedding
      (ordinaryBalancedRaw χ.ω.width α)) ht0 hl0 hc0 (mappedReading Ra) hcr hcc (hfit jj hjj')
      (cH.1 jj hj0' hjj'.le) (by have := cH.2 jj hjj'; rwa [← Nat.add_assoc])
      (mappedReading Ra).zero hupper
    have hx := hrw ⟨c, by omega⟩
    have hy := hcw2 ⟨c, by omega⟩
    rw [window_row_mem_iff H hH hTop (hfit jj hjj') ⟨c, by omega⟩] at hx
    rw [window_col_mem_iff H hH hTop (hfit jj hjj') ⟨c, by omega⟩] at hy
    have hpos : 1 ≤ jj * χ.ω.period.toNat := Nat.mul_pos hj0' hp0
    have hxz : (⟨c, by omega⟩ : Fin (χ.ω.width + 1)) ∈ (mappedReading Ra).zero.rows ↔
        (c : ℤ) ∈ betaX U ∧ (c : ℤ) ≠ a.val := by
      rw [show (mappedReading Ra).zero.rows = Ra.zero.rows from rfl, hZr, Finset.mem_erase,
        (hV _).1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => h1 (Fin.ext (by exact_mod_cast h))⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by rw [← h]), h1⟩
    have hyz : (⟨c, by omega⟩ : Fin (χ.ω.width + 1)) ∈ (mappedReading Ra).zero.cols ↔
        (c : ℤ) ∈ betaY U ∧ (c : ℤ) ≠ (χ.ω.width : ℤ) - b.val := by
      rw [show (mappedReading Ra).zero.cols = Ra.zero.cols from rfl, hZc, Finset.mem_erase,
        (hV _).2]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun h => h1 (Fin.ext ?_)⟩
        rw [Fin.val_rev]
        have := b.isLt
        change c = χ.ω.width + 1 - (b.val + 1)
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => h2 ?_, h1⟩
        have h3 := congrArg Fin.val h
        rw [Fin.val_rev] at h3
        have := b.isLt
        change c = χ.ω.width + 1 - (b.val + 1) at h3
        omega
    have bx : (c : ℤ) ∈ betaX U ↔ Xw U (c : ℤ) = 1 :=
      (native_beta_words hU (by positivity) (by rw [hUw]; exact_mod_cast hcw')).1
    have by' : (c : ℤ) ∈ betaY U ↔ Yw U (c : ℤ) = 1 :=
      (native_beta_words hU (by positivity) (by rw [hUw]; exact_mod_cast hcw')).2
    have hXU := Xw_bit hU (by positivity : (0 : ℤ) ≤ c) (by rw [hUw]; exact_mod_cast hcw')
    have hYU := Yw_bit hU (by positivity : (0 : ℤ) ≤ c) (by rw [hUw]; exact_mod_cast hcw')
    have hspan : (span H : ℤ) = ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hNH
    have hXH := Xw_bit hH (by positivity : (0 : ℤ) ≤ ((jj * χ.ω.period.toNat + c : ℕ) : ℤ))
      (by rw [hspan]; have := hfit jj hjj'; push_cast; omega)
    have hYH := Yw_bit hH (by positivity : (0 : ℤ) ≤ ((jj * χ.ω.period.toNat + c : ℕ) : ℤ))
      (by rw [hspan]; have := hfit jj hjj'; push_cast; omega)
    have hXa : Xw U (a.val : ℤ) = 1 := (native_beta_words hU (by positivity)
      (by rw [hUw]; exact_mod_cast Nat.lt_succ_iff.mp a.isLt)).1.mp hax
    have hYb : Yw U ((χ.ω.width : ℤ) - b.val) = 1 := (native_beta_words hU
      (by have := b.isLt; omega) (by rw [hUw]; omega)).2.mp hbY
    rw [hxz, bx] at hx
    rw [hyz, by'] at hy
    have hx2 : Xw H ((jj * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔
        (Xw U (c : ℤ) = 1 ∧ (c : ℤ) ≠ a.val) :=
      ⟨fun h => hx.mpr ⟨by omega, h⟩, fun h => (hx.mp h).2⟩
    have hy2 : Yw H ((jj * χ.ω.period.toNat + c : ℕ) : ℤ) = 1 ↔
        (Yw U (c : ℤ) = 1 ∧ (c : ℤ) ≠ (χ.ω.width : ℤ) - b.val) :=
      ⟨fun h => hy.mpr ⟨by omega, h⟩, fun h => (hy.mp h).2⟩
    constructor
    · by_cases hca : (c : ℤ) = a.val
      · rw [if_pos hca]
        have hXUc : Xw U (c : ℤ) = 1 := by rw [hca]; exact hXa
        rcases hXH with h | h
        · rw [h, hXUc]; norm_num
        · exact absurd ((hx2.mp h).2) (not_not.mpr hca)
      · rw [if_neg hca]
        rcases hXH with h | h <;> rcases hXU with h' | h'
        · rw [h, h']; norm_num
        · exact absurd (hx2.mpr ⟨h', hca⟩) (by rw [h]; norm_num)
        · exact absurd (hx2.mp h).1 (by rw [h']; norm_num)
        · rw [h, h']; norm_num
    · by_cases hcb : (c : ℤ) = (χ.ω.width : ℤ) - b.val
      · rw [if_pos hcb]
        have hYUc : Yw U (c : ℤ) = 1 := by rw [hcb]; exact hYb
        rcases hYH with h | h
        · rw [h, hYUc]; norm_num
        · exact absurd ((hy2.mp h).2) (not_not.mpr hcb)
      · rw [if_neg hcb]
        rcases hYH with h | h <;> rcases hYU with h' | h'
        · rw [h, h']; norm_num
        · exact absurd (hy2.mpr ⟨h', hcb⟩) (by rw [h]; norm_num)
        · exact absurd (hy2.mp h).1 (by rw [h']; norm_num)
        · rw [h, h']; norm_num

/-- **The balanced pin words at every calibrated overlap.**  The overlap of the live site with its
slots is a calibrated overlap of the mate, and a calibrated overlap is unique on words and slots,
so the pin words hold at every calibrated `(U', x, y)`. -/
theorem balanced_pin_words_calibrated {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {α : markedCapLowerField χ.ω.width}
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width) (ordinaryBalancedRaw χ.ω.width α))
    (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hwords₀ : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
        Yw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ))
    (hax : (a.val : ℤ) ∈ betaX U) (hbY : ((χ.ω.width : ℤ) - b.val) ∈ betaY U)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
      (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Ra.zero.rows = Ra.live.rows.erase a) (hZc : Ra.zero.cols = Ra.live.cols.erase b.rev)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hcap : Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard)
    (hband : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb + X k)
    (hX : ∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)
    (hfirst : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H k = Xw U k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw U k)
    (hlast : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H ((span χ.D : ℤ) * χ.ω.period.toNat + k) = Xw U k ∧
        Yw H ((span χ.D : ℤ) * χ.ω.period.toNat + k) =
          Yw U k - (if k = (χ.ω.width : ℤ) - b.val then 1 else 0)) :
    ∀ (U' : Diagram) (x y : ℤ), IsConnectedSkew U' → span U' = χ.ω.width →
      OrdinaryCapCalibratedWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
  intro U' x y hU' hU'w hcal
  have hpw := balanced_pin_words hχ hW hI hH hs hNF hNH U hU hUw a b Ra Rb X hj₀ hjM₀ hlf₀ hwords₀
    hax hbY hV hZr hZc hd₀ hcap hband hX
  obtain ⟨hUU, hxa, hyb⟩ := calibration_unique hcal hfirst hlast
  intro j hj hjM c hc0 hcw
  rcases hpw j hj hjM c hc0 hcw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    obtain ⟨u1, u2⟩ := hUU c hc0 hcw
    exact ⟨h1.trans u1.symm, h2.trans u2.symm⟩
  · right
    obtain ⟨u1, u2⟩ := hUU c hc0 hcw
    rw [hxa, hyb]
    exact ⟨h1.trans (by rw [u1]), h2.trans (by rw [u2])⟩

end SkewRestorationBash
