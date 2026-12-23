/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterTrial.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TrialBoardDev
import SkewRestorationClock.Operators.TiedMiddleSource
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Compensation.Comp2PairInitial
import SkewRestorationClock.Compensation.Comp2PairChartRun

/-!
# Cuts and mirror blocks of the entering trial

These facts concern the literal coarse layout, independently of the private return on either
marked composite. The coarse height is one in a gap, and every free internal coarse head has
the same two bits. This determines the cuts and the equality of the full mirror blocks, not
merely equality of their positive rows.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Probes
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Domino SkewRestorationClock.Cell
  SkewRestorationClock.Windows PowerSeries Matrix

/-- A coarse index outside every closed child interval of the literal layout. -/
def TrialHeadFree (r : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) (j : ℕ) : Prop :=
  ∀ k, k < r → ¬ (a k ≤ j ∧ j ≤ a k + span (D k))

private theorem trial_gap_cuts {ω : MarkedInner} {r p M m : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hlay : TrialLayout r M a D)
    (hspan : Prof.span (trialProf ω r M a D) = m) {j : ℕ} (hj : j < M)
    (hgap : ∀ k, k < r → ¬ (a k ≤ j ∧ j < a k + span (D k))) :
    IsCut (castBoard (trialProf ω r M a D) hspan) (j * p + (ω.width + 1)) ∧
      IsCut (castBoard (trialProf ω r M a D) hspan) ((j + 1) * p) := by
  have hA := trialOuter_connected hlay
  have hC := hω.isConnectedSkew_compose hA
  have hAs := trialOuter_span hlay
  have hFine : span (ω.compose (trialOuter r M a D)) = M * p + ω.width := trial_span hω hp hlay
  have hN : Prof.span (trialProf ω r M a D) = M * p + ω.width :=
    (span_cellProfile hC).trans hFine
  have hp0 : 0 < p := by omega
  have hjp : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
  have hjp' : j * p + p ≤ M * p := by simpa only [Nat.add_mul, one_mul] using hjp
  have hgap1 := heightB_trialOuter_free hlay hj hgap
  have hjA : j < span (trialOuter r M a D) := hAs.symm ▸ hj
  have hFirst : IsCut (Prof.properPaddedInverse (trialProf ω r M a D)) (j * p + (ω.width + 1)) := by
    refine isCut_properPadded_generic _ (by omega) (by rw [Nat.add_mul, one_mul] at hjp; omega) ?_
    rw [heightB_cellProfile hC (k := j * p + (ω.width + 1) - 1) (by rw [hFine]; omega)]
    rw [show j * p + (ω.width + 1) - 1 = j * p + ω.width by omega,
      heightB_compose_head hω hp hp2 hA hjA]
    exact hgap1
  have hSecond : IsCut (Prof.properPaddedInverse (trialProf ω r M a D)) ((j + 1) * p) := by
    refine isCut_properPadded_generic _ (Nat.mul_pos (Nat.succ_pos j) hp0) (by omega) ?_
    rw [heightB_cellProfile hC (k := (j + 1) * p - 1) (by rw [hFine]; omega),
      heightB_compose_private hω hp hp2 hA hjA]
    exact hgap1
  exact ⟨n17_cast_cut _ hspan hFirst, n17_cast_cut _ hspan hSecond⟩

/-- The cuts needed for the two entering reads follow from the two free sites of the same
literal trial; at a free site's predecessor only its after-cut is needed. -/
theorem entering_trial_cuts {ω : MarkedInner} {r p M m i : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hlay : TrialLayout r M a D)
    (hspan : Prof.span (trialProf ω r M a D) = m) (hi : 1 ≤ i) (hiM : i < M)
    (hf : TrialHeadFree r a D i) (hf' : TrialHeadFree r a D (M - i)) :
    let L := castBoard (trialProf ω r M a D) hspan
    (IsCut L (ω.width + 1) ∧ IsCut (antiT L) (ω.width + 1)) ∧
    (IsCut L p ∧ IsCut (antiT L) p) ∧
    (IsCut L ((i - 1) * p + (ω.width + 1)) ∧ IsCut (antiT L) ((i - 1) * p + (ω.width + 1))) ∧
    (IsCut L (i * p) ∧ IsCut L (i * p + (ω.width + 1)) ∧
      IsCut (antiT L) ((M - i) * p) ∧ IsCut (antiT L) ((M - i) * p + (ω.width + 1)) ∧
      IsCut (antiT L) (i * p) ∧ IsCut (antiT L) (i * p + (ω.width + 1))) := by
  intro L
  have hm := hspan.symm.trans ((span_cellProfile (hω.isConnectedSkew_compose
    (trialOuter_connected hlay))).trans (trial_span hω hp hlay))
  have hmirror : (M - i) * p + i * p = M * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hiM.le]
  have hStart := trial_gap_cuts hω hp hp2 hlay hspan (j := 0) (by omega) (fun k hk h => by
    have := hlay.start k hk
    omega)
  simp only [zero_mul, zero_add, one_mul] at hStart
  have hEnd := trial_gap_cuts hω hp hp2 hlay hspan (j := M - 1) (by omega) (fun k hk h => by
    have := hlay.fin k hk
    omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at hEnd
  have gaps (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (h : TrialHeadFree r a D j) :=
    And.intro (trial_gap_cuts hω hp hp2 hlay hspan (j := j - 1) (by omega)
        (fun k hk hcross => h k hk ⟨by omega, by omega⟩))
      (trial_gap_cuts hω hp hp2 hlay hspan (j := j) hjM
        (fun k hk hcross => h k hk ⟨hcross.1, hcross.2.le⟩))
  obtain ⟨hb, ha⟩ := gaps i (by omega) hiM hf
  obtain ⟨hb', ha'⟩ := gaps (M - i) (by omega) (by omega) hf'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hb
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M - i)] at hb'
  have hpred : (i - 1) * p + p = i * p := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, Nat.add_mul, one_mul]
  have hnext : ((M - i) + 1) * p = (M - i) * p + p := by rw [Nat.add_mul, one_mul]
  have hfinal : (M - 1) * p + p = M * p := by
    conv_rhs => rw [show M = (M - 1) + 1 by omega, Nat.add_mul, one_mul]
  have turn (d e : ℕ) (he : d + e = m + 1) (hc : IsCut L e) : IsCut (antiT L) d := by
    apply Ribbon.isCut_antiT_of L (by omega)
    rwa [show m + 1 - d = e by omega]
  exact ⟨⟨hStart.1, turn _ _ (by omega) hEnd.2⟩,
    ⟨hStart.2, turn _ _ (by omega) hEnd.1⟩,
    ⟨hb.1, turn _ _ (by omega) ha'.2⟩,
    hb.2, ha.1, turn _ _ (by omega) ha.1, turn _ _ (by omega) hb.2,
    turn _ _ (by omega) ha'.1, turn _ _ (by omega) hb'.2⟩

set_option maxHeartbeats 1000000 in
/-- The literal trial has equal full principal turned blocks at the two mirrored free
heads. Both free coarse heads have bits `(0, 0)`, so their cut squares have identical selections. -/
theorem entering_trial_mirror {ω : MarkedInner} {r p M m i : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hlay : TrialLayout r M a D)
    (hspan : Prof.span (trialProf ω r M a D) = m) (hi : 2 ≤ i) (hiM : i < M)
    (hf : TrialHeadFree r a D i) (hf' : TrialHeadFree r a D (M - i)) :
    let L := castBoard (trialProf ω r M a D) hspan
    blk (projOp m (antiT L) jtSeries) ((M - i) * p) ((M - i) * p) (ω.width + 1) =
      blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (ω.width + 1) := by
  subst m
  intro L
  let T := trialOuter r M a D
  let P := trialProf ω r M a D
  have hA := trialOuter_connected hlay
  have hAs := trialOuter_span hlay
  have hC := hω.isConnectedSkew_compose hA
  have hm : Prof.span P = M * p + ω.width :=
    (span_cellProfile hC).trans (trial_span hω hp hlay)
  have hp0 : 0 < p := by omega
  obtain ⟨_, _, _, ci, ci', cmi, cmi', cai, cai'⟩ :=
    entering_trial_cuts hω hp hp2 hlay (m := Prof.span P) rfl (by omega : 1 ≤ i) hiM hf hf'
  have hround : M - (M - i) = i := by omega
  obtain ⟨_, _, _, hcmi, hcmi', _⟩ := entering_trial_cuts hω hp hp2 hlay
    (m := Prof.span P) (i := M - i) rfl (by omega) (by omega) hf'
    (by simpa only [hround] using hf)
  have hmc (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (h : TrialHeadFree r a D j) :
      wordX T j = 0 ∧ wordY T j = 0 := by
    obtain ⟨hx, hy⟩ := trialOuter_words hlay (k := j) hjM.le
    rw [hx, hy]
    exact ⟨trialX_of_free (by omega) h, trialY_of_free (by omega) h⟩
  have hbits := hmc i (by omega) hiM hf
  have hbits' := hmc (M - i) (by omega) (by omega) hf'
  obtain ⟨s₀, t₀, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs₀, -, ht₀, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs₀
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht₀
  have hwords (b : ℕ) (hb : b ≤ ω.width) :
      wordX P.cells (i * p + b) = wordX P.cells ((M - i) * p + b) ∧
      wordY P.cells (i * p + b) = wordY P.cells ((M - i) * p + b) := by
    rw [← wordX_cellProfile hC, ← wordX_cellProfile hC,
      ← wordY_cellProfile hC, ← wordY_cellProfile hC]
    exact compose_head_words_agree hω hp hp2 hph hA hA (by rw [hAs]; omega)
      (by rw [hAs]; omega) (hbits.1.trans hbits'.1.symm) (hbits.2.trans hbits'.2.symm) hb
  have hiP := Nat.mul_lt_mul_of_pos_right hiM hp0
  have hmirP := Nat.mul_lt_mul_of_pos_right (show M - i < M by omega) hp0
  have hi0 : 0 < i * p := Nat.mul_pos (by omega) hp0
  have hmir0 : 0 < (M - i) * p := Nat.mul_pos (by omega) hp0
  have hwi : i * p + (ω.width + 1) ≤ Prof.span P + 1 := by omega
  have hwm : (M - i) * p + (ω.width + 1) ≤ Prof.span P + 1 := by omega
  have hCeq : winSel (i * p) ω.width hwi (Finset.univ.image (Prof.properCol P)) =
      winSel ((M - i) * p) ω.width hwm (Finset.univ.image (Prof.properCol P)) := by
    ext b
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol P hwi b (by omega), word_iff_mem_properCol P hwm b (by omega),
      (hwords b (Nat.lt_succ_iff.mp b.2)).2]
  have hIeq : winSel (i * p) ω.width hwi (Finset.univ.image (Prof.properRow P)) =
      winSel ((M - i) * p) ω.width hwm (Finset.univ.image (Prof.properRow P)) := by
    ext b
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properRow P hwi b (by have := b.2; omega),
      word_iff_mem_properRow P hwm b (by have := b.2; omega),
      (hwords b (Nat.lt_succ_iff.mp b.2)).1]
  have hmirror : (M - i) * p + i * p = M * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hiM.le]
  have hRaw := blk_eq_of_winSel (Prof.isPaddedInverse_properPaddedInverse P)
    hwi hwm ci ci' hcmi hcmi' hCeq hIeq
  have hA : i * p + (ω.width + 1) + (M - i) * p = Prof.span P + 1 := by omega
  have hB : (M - i) * p + (ω.width + 1) + i * p = Prof.span P + 1 := by omega
  unfold projOp
  rw [blk_projOpOf _ _ _ hwm cmi cmi', blk_projOpOf _ _ _ hwi cai cai',
    blk_antiT _ hA, blk_antiT _ hB]
  let U := unitU (Prof.span P) (antiT L) jtSeries
  change mulMat ω.width U⁻¹ * antiT (blk L (i * p) (i * p) (ω.width + 1)) *
      mulMat ω.width (jtSeries * U) =
    mulMat ω.width U⁻¹ * antiT (blk L ((M - i) * p) ((M - i) * p) (ω.width + 1)) *
      mulMat ω.width (jtSeries * U)
  have hRawL : blk L (i * p) (i * p) (ω.width + 1) =
      blk L ((M - i) * p) ((M - i) * p) (ω.width + 1) := hRaw
  rw [hRawL]

/-- The neutral trial heads agree with their respective initial caps off the first row. -/
theorem entering_trial_caps {ω : MarkedInner} {r p M m i : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hlay : TrialLayout r M a D)
    (hspan : Prof.span (trialProf ω r M a D) = m) (hi : 1 ≤ i) (hiM : i < M) :
    let L := castBoard (trialProf ω r M a D) hspan
    InitialCap (blk (projOp m L jtSeries) 0 0 (ω.width + 1))
        (blk (projOp m L jtSeries) (i * p) (i * p) (ω.width + 1)) ∧
      InitialCap (blk (projOp m (antiT L) jtSeries) 0 0 (ω.width + 1))
        (blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (ω.width + 1)) := by
  subst m
  intro L
  obtain ⟨hdevP, hdevM⟩ := trial_dev_zero hω hp hp2 hlay (by omega) hi hiM
  exact ⟨fun j k hj => sub_eq_zero.mp ((headDev_zero_iff_rows _ _ _ _).mp hdevP j hj k),
    fun j k hj => sub_eq_zero.mp ((headDev_zero_iff_rows _ _ _ _).mp hdevM j hj k)⟩

/-- The initial paired sum of the mate is that of an E-trial: the Schur comparison is only
between source and mate; the source and trial share the end windows of their literal mark. -/
theorem entering_trial_initial_sum {r p w M : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hwidth : χ.ω.width = w) (hspD : span χ.D = M) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hm : Prof.span PF = M * p + w)
    {T : Diagram} (hT : IsConnectedSkew T) (hspT : span T = M)
    (hspanZ : Prof.span (cellProfile (χ.ω.compose T)).2 = Prof.span PF) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let LZ := castBoard (cellProfile (χ.ω.compose T)).2 hspanZ
    (IsCut LZ (w + 1) ∧ IsCut (antiT LZ) (w + 1)) →
    blk (projOp m LH jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
      blk (projOp m LZ jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1) := by
  intro m LH LZ hcutZ
  have hω := hχ.1.2.2.2
  obtain ⟨_, -, hM, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch
  rw [hspD] at hM
  rw [hwidth] at hwp
  obtain ⟨v, hv⟩ := hch
  have hwinF := windowsAgree_composite_inner hω hχ.1.1 hχ.2 hv
  have hwinZ := windowsAgree_composite_inner hω hT hχ.2
    (u := 0) (show χ.ω.compose T = translate 0 (χ.ω.compose T) from translate_zero.symm)
  have hZT := hω.isConnectedSkew_compose hT
  have hsF : span PF.cells = M * p + w := (Prof.span_cells (P := PF)).trans hm
  have hsZ : span (χ.ω.compose T) = M * p + w := by
    rw [span_compose_nat hω hχ.2 hT, hspT, hwidth]
  have hpp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  obtain ⟨hwF, hwL⟩ := wordsFL_of_windowsAgree PF.isConnectedSkew_cells hZT
    hwp (by omega) (by omega) (hwinF.trans hwinZ.symm)
  have hM' : 1 ≤ M - 1 := by omega
  have hlen : span PF.cells = (M - 1 + 1) * p + w := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have hcutF := (chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 ⟨v, hv⟩ hχ.2
    hwidth hp2 hM' hwp hlen).1
  have hsPF : Prof.span PF = span PF.cells := (Prof.span_cells (P := PF)).symm
  have hInit := hini_of_window_words PF (cellProfile (χ.ω.compose T)).2 hspanZ (by omega)
    hcutF.1 hcutF.2 hcutZ.1 hcutZ.2
    (fun j hj => by
      rw [← wordX_cellProfile hZT, ← wordY_cellProfile hZT]
      exact hwF j hj)
    (fun j hj => by
      rw [hsPF, span_cellProfile hZT,
        ← wordX_cellProfile hZT, ← wordY_cellProfile hZT]
      exact hwL j hj)
  obtain ⟨_, _, _, hH, h0H, hlastH, _, _⟩ := castBoardPair PH hspan
  have hPair := common_P_sum (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlastH
    (by rw [constantCoeff_jtSeries]; exact one_ne_zero) (chi_of_profiles PF PH hS hspan)
    (exists_letter_derivation m) (exists_variation m)
  have hB := congrArg (fun P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField =>
    blk P 0 0 (w + 1)) hPair
  simp only [blk_add] at hB
  exact hB.symm.trans (congrArg₂ (· + ·) hInit.1 hInit.2)

end SkewRestorationClock.Compensation
