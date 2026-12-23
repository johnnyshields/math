/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedPrivate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords
import SkewRestorationBash.Exit.SpanningZeroGradient
import SkewRestorationBash.Exit.CapOmitsRowWords
import SkewRestorationBash.Exit.LiveSiteExitUnconditional

/-!
# The two-tail balanced live pin with a spanning zero board, with no exclusion premise

The cap of each reading is the closed flags of the overlap with one row and the exterior column
omitted, so it sits in the zero candidate board by the flag inclusions of a literal cap.  The
first rows of the two normalized zero references therefore differ by the cap log-gradient
(`board_pair_zero_gradient`), the cap ranks agree, and the exclusion at the active span is
`balanced_cap_gradient_excluded`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first-window words of the half-turn.**  If the last window of a diagram has the words of
`U` with the column slot `y` deleted, the first window of its half-turn has the words of the
half-turn of `U` with the row slot `w - y` deleted. -/
theorem rotate_first_window_words {H U : Diagram} (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    {M p w : ℕ} (hUw : span U = w) (hspan : (span H : ℤ) = (M : ℤ) * p + w) {y : ℤ}
    (hcal : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H ((M : ℤ) * p + k) = Xw U k ∧
        Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) :
    ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw (rotate H) k = Xw (rotate U) k - (if k = (w : ℤ) - y then 1 else 0) ∧
        Yw (rotate H) k = Yw (rotate U) k := by
  intro k h0 h1
  lift k to ℕ using h0
  have hc : k ≤ w := by exact_mod_cast h1
  obtain ⟨hr1, hr2⟩ := tts_turned_words_reflect hH (M := M) (p := p) (w := w) (k := 0) (c := k)
    hspan (Nat.zero_le _) hc
  have e0 : ((0 * p + k : ℕ) : ℤ) = k := by simp
  have e1 : (((M - 0) * p + (w - k) : ℕ) : ℤ) = (M : ℤ) * p + ((w : ℤ) - k) := by
    push_cast [Nat.sub_zero, Nat.cast_sub hc]; ring
  rw [e0, e1] at hr1 hr2
  have hwk0 : (0 : ℤ) ≤ (w : ℤ) - k := by omega
  have hwk1 : (w : ℤ) - k ≤ w := by omega
  obtain ⟨hx1, hy1⟩ := hcal ((w : ℤ) - k) hwk0 hwk1
  have hUwZ : (span U : ℤ) = w := by exact_mod_cast hUw
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hkU : (k : ℤ) ≤ span U := by rw [hUwZ]; exact h1
  have hXr := Xw_rotate_eq hU hk0 hkU
  have hYr := Yw_rotate_eq hU hk0 hkU
  rw [hUwZ] at hXr hYr
  refine ⟨?_, ?_⟩
  · rw [hr1, hy1, hXr]
    by_cases hky : (k : ℤ) = (w : ℤ) - y
    · have : (w : ℤ) - k = y := by omega
      rw [ite_eq_left this, ite_eq_left hky]
    · have : (w : ℤ) - k ≠ y := fun h => hky (by omega)
      rw [ite_eq_right this, ite_eq_right hky]
  · rw [hr2, hx1, hYr]

/-- **Private stationarity of the mate at a balanced live pin with a spanning zero board.** -/
theorem tts_balanced_private_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  classical
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hωL.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨U, x, y, a, t', V, Z, Vo, Zo, hgF, hgR, hU, hUw, hcal, ha, ht', hxU, hyU, hV, hZr, hZc,
      hVo, hZo, hVt, hZt, hVt', hZt', hbands⟩ :=
    tts_balanced_pin_bands hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
  obtain ⟨hgF', hgR', hgap⟩ := tts_candidate_gaps_equal hH hU
    (oneTailOriginalRead H hH hNH false).top (oneTailOriginalRead H hH hNH true).top hN hpw
    (by omega) cH cHr hUw hSH hxU hyU hcal a t' ha ht' V Z Vo Zo hV hZr hZc hVo hZo hVt hVt' hZt
    hZt'
  let Gf := toeplitzGaugeUnit (χ.ω.width + 1) hgF
  let Gr := toeplitzGaugeUnit (χ.ω.width + 1) hgR
  let K : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField :=
    normalizedInverse Gf V.physicalInverse - normalizedInverse Gf Z.physicalInverse
  have hKt : normalizedInverse Gr Vo.physicalInverse -
      normalizedInverse Gr Zo.physicalInverse = K := hgap.symm
  -- the bands in the form of the marked-band decomposition
  have hband : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          normalizedInverse Gf Z.physicalInverse -
            (fun k => if ordinarySourceLiveBit χ.D k = true then (1 : CohField) else 0) k • (-K) +
            (fun _ : ℕ => (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)) k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          normalizedInverse Gr Zo.physicalInverse -
            (fun k => if ordinarySourceLiveBit χ.D k = true then (1 : CohField) else 0) k • (-K) -
            (fun _ : ℕ => (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)) k := by
    intro k hk hkM
    beta_reduce
    obtain ⟨hl, hz⟩ := hbands k hk hkM
    cases hb : ordinarySourceLiveBit χ.D k
    · obtain ⟨b1, b2⟩ := hz hb
      simp only [Bool.false_eq_true, ite_false, zero_smul, sub_zero, add_zero]
      exact ⟨b1, b2⟩
    · obtain ⟨b1, b2⟩ := hl hb
      simp only [ite_true, one_smul, add_zero, sub_zero]
      constructor
      · rw [b1]; simp only [K]; abel
      · rw [b2, ← hKt]; abel
  have hup : ∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
      (fun _ : ℕ => (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)) j x y = 0 :=
    fun _ _ _ _ _ => rfl
  -- the caps
  have hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (oneTailOriginalRead H hH hNH false).top
  have hTr : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) (by omega)
  have hwN : χ.ω.width < N + 1 := by omega
  obtain ⟨hgF2, C, hCw, -, hcrF⟩ := tts_cap_board_words hH hT hN hpw (by omega) cH
  obtain ⟨hgR2, Co, hCow, -, hcrR⟩ := tts_cap_board_words (isConnectedSkew_rotate hH) hTr
    (by rw [hN]) hpw (by omega) cHr
  have hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [hNH]; exact hN
  obtain ⟨hc0, hco0, hrV, hrZ, hcV, hcZ, hrVo, hrZo, hcVo, hcZo, -, -⟩ :=
    tts_candidate_containments rfl hH hU hUw hspan hxU hyU hcal a t' ha ht' C Co V Z Vo Zo hCw
      hCow hV hZr hZc hVo hZo
  -- the actual caps have the flags of `C` and `Co`
  let capf := (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
  let capr := (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
  let capfP := capf.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map χ.ω.width)
  let caprP := capr.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map χ.ω.width)
  have hflf := cap_flags_of_words hH hT hwN hd₀
  have hflr := cap_flags_of_words (isConnectedSkew_rotate hH) hTr hwN hd₁
  have hrf : capfP.rows = C.rows := by
    ext i; rw [(hCw i).1]; exact (hflf i).1
  have hcf : capfP.cols = C.cols := by
    ext i; rw [(hCw i).2]; exact (hflf i).2
  have hrr : caprP.rows = Co.rows := by
    ext i; rw [(hCow i).1]; exact (hflr i).1
  have hcr : caprP.cols = Co.cols := by
    ext i; rw [(hCow i).2]; exact (hflr i).2
  have hinvf : capfP.physicalInverse = C.physicalInverse := by
    have h1 := normalized_inverse_eq_of_board_flags capfP C 1 hrf hcf
    simpa [normalizedInverse] using h1
  have hinvr : caprP.physicalInverse = Co.physicalInverse := by
    have h1 := normalized_inverse_eq_of_board_flags caprP Co 1 hrr hcr
    simpa [normalizedInverse] using h1
  -- the zero references read the cap log-gradient
  have hd : ∀ q : Fin (χ.ω.width + 1),
      (normalizedInverse Gf Z.physicalInverse - normalizedInverse Gr Zo.physicalInverse) 0 q =
        capLogGradient capf capr q := by
    intro q
    rw [Matrix.sub_apply]
    exact board_pair_zero_gradient capfP caprP Z Zo hgF hgR
      (by rw [hcf]; exact hc0) (by rw [hcr]; exact hco0)
      (by rw [hinvf]; exact hcrF) (by rw [hinvr]; exact hcrR)
      (by rw [hrf]; exact hrZ) (by rw [hrr]; exact hrZo)
      (fun i hi hne => by
        rw [hcf]
        rcases Finset.mem_insert.mp (hcZ hi) with h | h
        · exact absurd h hne
        · exact h)
      (fun i hi hne => by
        rw [hcr]
        rcases Finset.mem_insert.mp (hcZo hi) with h | h
        · exact absurd h hne
        · exact h)
      hZt q
  -- the cap ranks agree
  have hUwZ : (span U : ℤ) = χ.ω.width := by exact_mod_cast hUw
  have hB := cap_omitsRow_of_words hH hU hUw hT hwN hd₀ a ha hxU hcal.1
  have hUr : IsConnectedSkew (rotate U) := isConnectedSkew_rotate hU
  have hUrw : span (rotate U) = χ.ω.width := span_rotate.trans hUw
  have hspanZ : (span H : ℤ) = ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + χ.ω.width := by
    exact_mod_cast hspan
  have hyY := (mem_betaY_iff_Yw hU y).mp hyU
  rw [hUwZ] at hyY
  have hwy : (1 : ℤ) ≤ (χ.ω.width : ℤ) - y := by omega
  let b : Fin (χ.ω.width + 1) := ⟨((χ.ω.width : ℤ) - y).toNat, by omega⟩
  have hb : (b.val : ℤ) = (χ.ω.width : ℤ) - y := by simp only [b]; omega
  have hbU : ((χ.ω.width : ℤ) - y) ∈ betaX (rotate U) := by
    rw [mem_betaX_iff_Xw hUr, span_rotate, hUw]
    refine ⟨hwy, by omega, ?_⟩
    have := Xw_rotate_eq hU (k := (χ.ω.width : ℤ) - y) (by omega) (by omega)
    rw [this, hUwZ]
    have e : (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - y) = y := by ring
    rw [e]; exact hyY.2.2
  have hC := cap_omitsRow_of_words (isConnectedSkew_rotate hH) hUr hUrw hTr (by omega) hd₁ b hb hbU
    (rotate_first_window_words hH hU hUw hspanZ hcal.2)
  have hrank := caps_mapped_rank_eq hU hUw hd₀ hd₁ hB hC
  -- the link and the exclusion
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := by
    intro k hk hkM
    exact ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hlink : ∀ k, 0 < k → k < span χ.D → ∀ (q : ℕ) (hq : q ≤ χ.ω.width),
      noTailConnection (oneTailOriginalRead H hH hNH false) (k * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (k * χ.ω.period.toNat) q 0 =
        capLogGradient capf capr ⟨q, Nat.lt_succ_of_le hq⟩ := by
    intro k hk hkM q hq
    have h := connection_stride_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
      (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
      (normalizedInverse Gf Z.physicalInverse) (normalizedInverse Gr Zo.physicalInverse) (-K)
      (fun _ => 0) (fun k => if ordinarySourceLiveBit χ.D k = true then 1 else 0) hfit hcut hband
      hup k hk hkM q
    rw [h]
    simp only [hq, ↓reduceDIte]
    exact hd ⟨q, Nat.lt_succ_of_le hq⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hwpZ : (χ.ω.width : ℤ) < χ.ω.period := hωL.width_lt_period
  have hgrid := balanced_grid_data_of_chart hχ hW hHH hI hph hH hs hNF hNH
  have hExcl : BalancedGradientExcluded χ.ω χ.D H hH hNH (fun q => capLogGradient capf capr q) :=
    balanced_cap_gradient_excluded hH hNH hd₀ hd₁ hF hs hwpZ hrank
      (fun B hB _ _ _ => hlink 1 Nat.one_pos (by omega) B hB)
      hgrid (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hωL hχ.1.1)
  exact ordinary_private_stationary_of_marked_bands_gradient hωL hp2 hph hχ.1.1 hI hM hH hs hNF hNH
    (normalizedInverse Gf Z.physicalInverse) (normalizedInverse Gr Zo.physicalInverse) (-K)
    (fun _ => 0) (fun k => if ordinarySourceLiveBit χ.D k = true then 1 else 0)
    (fun q => capLogGradient capf capr q) hd hband hup hExcl

/-- **The chart of the mate of a balanced source with a spanning zero board and a live pin.** -/
theorem tts_balanced_chart_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) :=
  tts_balanced_chart_of_private hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
    (tts_balanced_private_unconditional hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf)

end SkewRestorationBash
