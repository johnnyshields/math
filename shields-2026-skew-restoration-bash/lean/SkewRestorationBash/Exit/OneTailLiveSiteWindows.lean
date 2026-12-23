/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPinFlags
import SkewRestorationBash.Exit.OneTailCapFlags
import SkewRestorationBash.Exit.OneTailPairedData
import SkewRestorationBash.Exit.OneTailSourceBoundary
import SkewRestorationBash.Exit.LiveSitePaths
import SkewRestorationBash.Exit.LiveSiteTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDec
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain
import SkewRestorationBash.Exit.ReadingsCap

/-!
# The windows of the padded whole at a source pin are the reading's normalizations

At a pin \(0<j<M\) the stride window of the padded normalized forward whole is the normalization of
the live board of the reading when the source bit is live, and of the zero board when it is not;
likewise for the half-turn with the bit of the half-turned source.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)
open SkewCofactorIndependence (BetaDiagram)

/-- **A forward window against the boards of a reading.** -/
theorem forward_window_eq_reading {χ : Chart} {N : ℕ} {s : ℤ} {κ : CohField}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (0 + (χ.ω.width + 1)))
    (S : OrdinaryBalancedReading (physicalRawMatrix (χ.ω.width + 1)) κ)
    (a : Fin (χ.ω.width + 1)) (ha : (a.val : ℤ) = s)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht0 : 0 + (χ.ω.width + 1) ≤ N + 1) (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (hcr : ∀ x : Fin (χ.ω.width + 1), x ∈ S.cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop))
    (hcc : ∀ x : Fin (χ.ω.width + 1), x ∈ S.cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop))
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ S.live.rows ↔ (i.val : ℤ) ∈ betaX χ.ω.W) ∧
      (i ∈ S.live.cols ↔ (i.val : ℤ) ∈ betaY χ.ω.W))
    (hZr : S.zero.rows = S.live.rows.erase a) (hZc : S.zero.cols = S.live.cols.erase 0) :
    (ordinarySourceLiveBit χ.D j = true →
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hTop).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j = S.normalized S.live.physicalInverse) ∧
    (ordinarySourceLiveBit χ.D j = false →
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hTop).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j = S.normalized S.zero.physicalInverse) := by
  have hpad : padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hTop).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j =
      (emptyRibbonPhysicalQ (χ.ω.compose χ.D) hTop).submatrix (strideWindow ht) (strideWindow ht) := by
    have h1 := padWin_eq_band_false hF hNF hTop (p := χ.ω.period.toNat) (w := χ.ω.width) (j := j) ht
    rw [oneTailBand_eq_window _ j ht] at h1
    exact h1
  have hl : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (j * χ.ω.period.toNat) :=
    cF.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := cF.2 j hjM
    rwa [← Nat.add_assoc]
  have hl0 : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hlive, hzero⟩ := forward_pin_flags hχ hW hHH hI hph hF hTop hj hjM ht S.live S.zero a ha
    hV hZr hZc
  constructor
  · intro hb
    rw [hpad]
    exact window_eq_reading (χ := κ) (χ.ω.compose χ.D) hTop ht0 hl0 hc₀ S hcr hcc ht hl hr
      S.live (hlive hb).1 (hlive hb).2
  · intro hb
    rw [hpad]
    exact window_eq_reading (χ := κ) (χ.ω.compose χ.D) hTop ht0 hl0 hc₀ S hcr hcc ht hl hr
      S.zero (hzero hb).1 (hzero hb).2

/-- **A turned window against the boards of a reading.** -/
theorem turned_window_eq_reading {χ : Chart} {N : ℕ} {s : ℤ} {κ : CohField}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (0 + (χ.ω.width + 1)))
    (S : OrdinaryBalancedReading (physicalRawMatrix (χ.ω.width + 1)) κ)
    (a : Fin (χ.ω.width + 1)) (ha : (a.val : ℤ) = s)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht0 : 0 + (χ.ω.width + 1) ≤ N + 1) (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (hcr : ∀ x : Fin (χ.ω.width + 1), x ∈ S.cap.rows ↔ strideWindow ht0 x ∈ Set.range
      (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top))
    (hcc : ∀ x : Fin (χ.ω.width + 1), x ∈ S.cap.cols ↔ strideWindow ht0 x ∈ Set.range
      (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top))
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ S.live.rows ↔ (i.val : ℤ) ∈ betaX (rotate χ.ω.W)) ∧
      (i ∈ S.live.cols ↔ (i.val : ℤ) ∈ betaY (rotate χ.ω.W)))
    (hZr : S.zero.rows = S.live.rows.erase (Fin.last _)) (hZc : S.zero.cols = S.live.cols.erase a.rev) :
    (ordinarySourceLiveBit (rotate χ.D) j = true →
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
        ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hTop)).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j = S.normalized S.live.physicalInverse) ∧
    (ordinarySourceLiveBit (rotate χ.D) j = false →
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
        ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hTop)).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j = S.normalized S.zero.physicalInverse) := by
  have hTr := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hpad : padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
        ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hTop)).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j =
      (emptyRibbonPhysicalQ (rotate (χ.ω.compose χ.D)) hTr).submatrix (strideWindow ht)
        (strideWindow ht) := by
    have h1 := padWin_eq_band_true hF hNF hTop (p := χ.ω.period.toNat) (w := χ.ω.width) (j := j) ht
    rw [oneTailBand_eq_window _ j ht] at h1
    exact h1
  have hl : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (j * χ.ω.period.toNat) :=
    cFr.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := cFr.2 j hjM
    rwa [← Nat.add_assoc]
  have hl0 : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hlive, hzero⟩ := turned_pin_flags hχ hW hHH hI hph (isConnectedSkew_rotate hF) hTr hj hjM ht S.live S.zero a ha
    hV hZr hZc
  constructor
  · intro hb
    rw [hpad]
    exact window_eq_reading (χ := κ) (rotate (χ.ω.compose χ.D)) hTr ht0 hl0 hc₁ S hcr hcc ht hl hr
      S.live (hlive hb).1 (hlive hb).2
  · intro hb
    rw [hpad]
    exact window_eq_reading (χ := κ) (rotate (χ.ω.compose χ.D)) hTr ht0 hl0 hc₁ S hcr hcc ht hl hr
      S.zero (hzero hb).1 (hzero hb).2

section Assemble

/-- The reading of the physical letters, mapped to the coherent field. -/
noncomputable abbrev mappedReading {w : ℕ} {α : markedCapLowerField w}
    (R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α)) :
    OrdinaryBalancedReading (physicalRawMatrix (w + 1))
      (positiveRawEmbedding (ordinaryBalancedRaw w α)) :=
  R.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)

/-- The common rank-one correction between the live and zero references of a mapped pair. -/
noncomputable def liveSiteCorrection {w : ℕ} {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  (positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
    Matrix.vecMulVec (Pi.single 0 1)
      (coframeRow w ((mappedReading Ra).gauge * (mappedReading Rb).gauge :
        PowerSeries CohField))

theorem coframeColumn_one_single {R : Type*} [CommRing R] {w : ℕ} :
    coframeColumn w (1 : PowerSeries R) = (Pi.single 0 1 : Fin (w + 1) → R) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [coframeColumn]
  · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [coframeColumn, PowerSeries.coeff_one, hi, hn]

/-- **The live and zero references of a mapped pair differ by the common correction.** -/
theorem mapped_pair_references {w : ℕ} (hw : 0 < w) {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hL : ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse)
    (hZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse) :
    (mappedReading Ra).normalized (mappedReading Ra).live.physicalInverse =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          liveSiteCorrection Ra Rb ∧
      (mappedReading Rb).normalized (mappedReading Rb).live.physicalInverse =
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
          liveSiteCorrection Ra Rb := by
  have hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 := balancedRaw_embed_ne_zero hw α
  have hmap (B : OrdinaryGapBoard (rawBeforePole w)) :
      (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).physicalInverse = B.physicalInverse.map positiveRawEmbedding :=
    OrdinaryGapBoard.mapBy_physicalInverse _ _ B
  have htL : ordinaryCapTurn (mappedReading Rb).live.physicalInverse =
      (mappedReading Ra).live.physicalInverse := by
    change ordinaryCapTurn ((Rb.live.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (Ra.live.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [hmap, hmap, ordinaryCapTurn_map, hL]
  have htZ : ordinaryCapTurn (mappedReading Rb).zero.physicalInverse =
      (mappedReading Ra).zero.physicalInverse := by
    change ordinaryCapTurn ((Rb.zero.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (Ra.zero.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [hmap, hmap, ordinaryCapTurn_map, hZ]
  obtain ⟨-, -, hg, hgo⟩ := ordinary_one_tail_reference_inverses (mappedReading Ra)
    (mappedReading Rb) hχ htL htZ
  have hE : coframeTensor w 1 (((mappedReading Ra).gauge : PowerSeries CohField) *
      ((mappedReading Rb).gauge : PowerSeries CohField)) =
      Matrix.vecMulVec (Pi.single 0 1) (coframeRow w ((mappedReading Ra).gauge *
        (mappedReading Rb).gauge : PowerSeries CohField)) := by
    unfold coframeTensor
    rw [coframeColumn_one_single]
  have hc : liveSiteCorrection Ra Rb = (positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ •
      coframeTensor w 1 (((mappedReading Ra).gauge : PowerSeries CohField) *
        ((mappedReading Rb).gauge : PowerSeries CohField)) := by
    unfold liveSiteCorrection
    rw [hE]
  rw [hc]
  constructor
  · rw [hg]; abel
  · rw [hgo]; abel

end Assemble

/-- **The windows of the padded whole at the pins of the source.**  There are paired readings of the
two actual caps such that, at every pin \(0<j<M\), the stride window of the padded normalized
forward whole is the zero reference of the mapped reading minus the common correction when the
source bit is live, and the zero reference when it is not; likewise for the half-turn, with the
bit of the half-turned source and the other mapped reading. -/
theorem source_live_site_windows {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
        (ordinaryBalancedRaw χ.ω.width α),
      Rb.s = Fin.last χ.ω.width ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
      ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
      ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
      Ra.center = ordinaryMappedCapCenter (χ.ω.compose χ.D) χ.ω.width α ∧
      Ra.slope = ordinaryMappedCapSlope (χ.ω.compose χ.D) χ.ω.width ∧
      Rb.center = ordinaryMappedCapCenter (rotate (χ.ω.compose χ.D)) χ.ω.width α ∧
      Rb.slope = ordinaryMappedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width ∧
      Ra.cap = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).physicalBoard ∧
      Ra.gauge = ordinaryMarkedCapUnit (χ.ω.compose χ.D) χ.ω.width hc₀ ∧
      Rb.cap = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).physicalBoard ∧
      Rb.gauge = ordinaryMarkedCapUnit (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁ ∧
      ∀ j : ℕ, 0 < j → j < span χ.D →
        padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hTop).normalized
            χ.ω.period.toNat (χ.ω.width + 1) j =
          (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
            (if ordinarySourceLiveBit χ.D j = true then (1 : CohField) else 0) •
              liveSiteCorrection Ra Rb ∧
        padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
            ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hTop)).normalized
            χ.ω.period.toNat (χ.ω.width + 1) j =
          (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
            (if ordinarySourceLiveBit (rotate χ.D) j = true then (1 : CohField) else 0) •
              liveSiteCorrection Ra Rb := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hD
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  obtain ⟨hspanP, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp2 hD hI
  have hM0 : 0 < span χ.D := by exact_mod_cast span_pos hD
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hp' : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hp'] at h
    exact_mod_cast h
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have ht0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 ≤ span χ.D by omega)
    omega
  obtain ⟨Ra, Rb, hRb, hl, hr, hq1, hq2, hRL, hRZ, hRc, hRsl, hRc', hRsl', hg, hg', hcap, hcap',
      a, ha0, hRa, hV, hZr, hZc, hV', hZr', hZc'⟩ :=
    source_paired_readings_data hχ hW hHH hI hph hshort hNF α hα hc₀ hc₁
  obtain ⟨hpair1, hpair2⟩ := mapped_pair_references hw Ra Rb hRL hRZ
  refine ⟨Ra, Rb, hRb, hl, hr, hq1, hq2, hRL, hRZ, hRc, hRsl, hRc', hRsl', hcap, hg, hcap', hg',
    fun j hj hjM => ?_⟩
  have ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hAc := cap_window_flags (χ.ω.compose χ.D) hTop ht0 (by simpa using hc₀)
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
  have hTr := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hAc' := cap_window_flags (rotate (χ.ω.compose χ.D)) hTr ht0 (by simpa using hc₁)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hcr : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Ra).cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop) :=
    fun x => by
    change x ∈ Ra.cap.rows ↔ _
    rw [hcap]
    exact hAc.1 x
  have hcc : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Ra).cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop) :=
    fun x => by
    change x ∈ Ra.cap.cols ↔ _
    rw [hcap]
    exact hAc.2 x
  have hcr' : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Rb).cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top) :=
    fun x => by
    change x ∈ Rb.cap.rows ↔ _
    rw [hcap']
    exact hAc'.1 x
  have hcc' : ∀ x : Fin (χ.ω.width + 1), x ∈ (mappedReading Rb).cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top) :=
    fun x => by
    change x ∈ Rb.cap.cols ↔ _
    rw [hcap']
    exact hAc'.2 x
  obtain ⟨hF1, hF2⟩ := forward_window_eq_reading hχ hW hHH hI hph hF hNF hTop cF
    (by simpa using hc₀) (mappedReading Ra) a ha0 hj hjM ht0 ht hcr hcc hV hZr hZc
  obtain ⟨hT1, hT2⟩ := turned_window_eq_reading hχ hW hHH hI hph hF hNF hTop cFr
    (by simpa using hc₁) (mappedReading Rb) a ha0 hj hjM ht0 ht hcr' hcc' hV' hZr' hZc'
  constructor
  · cases hb : ordinarySourceLiveBit χ.D j
    · rw [hF2 hb]; simp
    · rw [hF1 hb, hpair1]; simp
  · cases hb : ordinarySourceLiveBit (rotate χ.D) j
    · rw [hT2 hb]; simp
    · rw [hT1 hb, hpair2]; simp

/-- The source band decomposition of the balanced entrance, in `oneTailBand` form, with the live
board the zero reference minus the common correction and the zero board the zero reference. -/
theorem source_band_decomposition_balanced {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
        (ordinaryBalancedRaw χ.ω.width α),
      Rb.s = Fin.last χ.ω.width ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
      ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
      ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
      ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
      ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
      Ra.center = ordinaryMappedCapCenter (χ.ω.compose χ.D) χ.ω.width α ∧
      Ra.slope = ordinaryMappedCapSlope (χ.ω.compose χ.D) χ.ω.width ∧
      Rb.center = ordinaryMappedCapCenter (rotate (χ.ω.compose χ.D)) χ.ω.width α ∧
      Rb.slope = ordinaryMappedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width ∧
      Ra.cap = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).physicalBoard ∧
      Ra.gauge = ordinaryMarkedCapUnit (χ.ω.compose χ.D) χ.ω.width hc₀ ∧
      Rb.cap = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).physicalBoard ∧
      Rb.gauge = ordinaryMarkedCapUnit (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁ ∧
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
        (liveSiteCorrection Ra Rb)
        (fun σ => if σ then (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse
          else (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
        (sourceBits χ.D) := by
  have hTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨Ra, Rb, hRb, hl, hr, hq1, hq2, hRL, hRZ, hRc, hRsl, hRc', hRsl', hcap, hg, hcap', hg', H⟩ :=
    source_live_site_windows hχ hW hHH hI hph hshort hNF hTop α hα hc₀ hc₁
  refine ⟨Ra, Rb, hRb, hl, hr, hq1, hq2, hRL, hRZ, ?_, ?_, hRc, hRsl, hRc', hRsl', hcap, hg, hcap',
    hg', ?_⟩
  · rw [← hRL, ordinaryCapTurn_involutive]
  · rw [← hRZ, ordinaryCapTurn_involutive]
  intro σ k hk hkM
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hspanP, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp2 hχ.1.1 hI
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hp' : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hp'] at h
    exact_mod_cast h
  have ht : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨H1, H2⟩ := H k hk hkM
  have e1 := padWin_eq_band_false hF hNF hTop (p := χ.ω.period.toNat) (w := χ.ω.width) (j := k) ht
  have e2 := padWin_eq_band_true hF hNF hTop (p := χ.ω.period.toNat) (w := χ.ω.width) (j := k) ht
  cases σ
  · have hband : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        χ.ω.period.toNat χ.ω.width k =
        padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) k := e1.symm
    have hs : sourceBits χ.D false k = ordinarySourceLiveBit χ.D k := rfl
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hs] at hb
      rw [hband, H1]
      simp [hb]
    · rw [hs] at hb
      rw [hband, H1]
      simp [hb]
  · have hband : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width k =
        padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
          ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) k := e2.symm
    have hs : sourceBits χ.D true k = ordinarySourceLiveBit (rotate χ.D) k := rfl
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hs] at hb
      rw [hband, H2]
      simp [hb]
    · rw [hs] at hb
      rw [hband, H2]
      simp [hb]

/-- **A window whose closed words are those of a connected overlap is the live normalization of a
reading whose live board carries the flags of the overlap.** -/
theorem window_eq_live_reading {N w p j : ℕ} {κ : CohField} (D : Diagram)
    (hDc : IsConnectedSkew D) (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
    (ht0 : 0 + (w + 1) ≤ N + 1) (ht : j * p + (w + 1) ≤ N + 1) (hj : 1 ≤ j * p)
    (hc₀ : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (hl : HasPhysicalSquareCutBefore D (j * p))
    (hr : HasPhysicalSquareCutBefore D (j * p + (w + 1)))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((j * p + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
      Yw D ((j * p + k : ℕ) : ℤ) = Yw U (k : ℤ))
    (S : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) κ) (A : OneTailActualCap D w)
    (hcap : S.cap.rows = A.rows ∧ S.cap.cols = A.cols)
    (hlive : ∀ i : Fin (w + 1), (i ∈ S.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
      (i ∈ S.live.cols ↔ (i.val : ℤ) ∈ betaY U)) :
    (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
      S.normalized S.live.physicalInverse := by
  have hAc := cap_window_flags D hD ht0 (by simpa using hc₀) A
  have hl0 : HasPhysicalSquareCutBefore D 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hxw : ∀ x : Fin (w + 1), (x.val : ℤ) ≤ span U := fun x => by
    rw [hUw]; exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have hxk : ∀ x : Fin (w + 1), x.val ≤ w := fun x => Nat.lt_succ_iff.mp x.isLt
  refine window_eq_reading (χ := κ) D hD ht0 hl0 hc₀ S ?_ ?_ ht hl hr S.live ?_ ?_
  · intro x; rw [hcap.1]; exact hAc.1 x
  · intro x; rw [hcap.2]; exact hAc.2 x
  · intro x
    rw [(hlive x).1, window_row_mem_iff D hDc hD ht x,
      (native_beta_words hU (by positivity) (hxw x)).1, (hwords x.val (hxk x)).1]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · intro x
    rw [(hlive x).2, window_col_mem_iff D hDc hD ht x,
      (native_beta_words hU (by positivity) (hxw x)).2, (hwords x.val (hxk x)).2]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- Two connected diagrams with the same row flags have the same row word below both spans. -/
theorem Xw_eq_of_betaX {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {k : ℤ}
    (h0 : 0 ≤ k) (hkA : k ≤ span A) (hkB : k ≤ span B) (h : k ∈ betaX A ↔ k ∈ betaX B) :
    Xw A k = Xw B k := by
  have e1 := (native_beta_words hA h0 hkA).1
  have e2 := (native_beta_words hB h0 hkB).1
  rcases Xw_bit hA h0 hkA with a | a <;> rcases Xw_bit hB h0 hkB with b | b
  · rw [a, b]
  · exfalso; have := e2.mpr b; have := h.mpr this; rw [e1] at this; omega
  · exfalso; have := e1.mpr a; have := h.mp this; rw [e2] at this; omega
  · rw [a, b]

theorem Yw_eq_of_betaY {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {k : ℤ}
    (h0 : 0 ≤ k) (hkA : k ≤ span A) (hkB : k ≤ span B) (h : k ∈ betaY A ↔ k ∈ betaY B) :
    Yw A k = Yw B k := by
  have e1 := (native_beta_words hA h0 hkA).2
  have e2 := (native_beta_words hB h0 hkB).2
  rcases Yw_bit hA h0 hkA with a | a <;> rcases Yw_bit hB h0 hkB with b | b
  · rw [a, b]
  · exfalso; have := e2.mpr b; have := h.mpr this; rw [e1] at this; omega
  · exfalso; have := e1.mpr a; have := h.mp this; rw [e2] at this; omega
  · rw [a, b]

/-- **The mate's bands at a pin live in both readings of the source, with the words and flags.**  Either the two zero
positions span, or there are paired readings of the mate's two actual caps (with their cap boards
and gauges named) at which the mate's band at the pin is the zero reference minus the common
correction, for the mate and for its half-turn. -/
theorem mate_live_site_data {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width) (a b : Fin (χ.ω.width + 1)),
      (∀ k : ℕ, k ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
          Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ)) ∧
        (a.val : ℤ) ∈ betaX U ∧ ((χ.ω.width : ℤ) - b.val) ∈ betaY U ∧
        (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
          (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a ∧
        (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
          (span_rotate.trans hUw)).OmitsRow
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b ∧
        noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
          noTailPanelMonic (cellProfile U).2 ∧
        (OrdinaryZeroSpans U (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) ∨

        ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
            (ordinaryBalancedRaw χ.ω.width α),
          (Ra.s = a ∧ Rb.s = b ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
          ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
          ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
          ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
          ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
          Ra.center = ordinaryMappedCapCenter H χ.ω.width α ∧
          Ra.slope = ordinaryMappedCapSlope H χ.ω.width ∧
          Rb.center = ordinaryMappedCapCenter (rotate H) χ.ω.width α ∧
          Rb.slope = ordinaryMappedCapSlope (rotate H) χ.ω.width ∧
          Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard ∧
          Ra.gauge = ordinaryMarkedCapUnit H χ.ω.width hd₀ ∧
          Rb.cap = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ∧
          Rb.gauge = ordinaryMarkedCapUnit (rotate H) χ.ω.width hd₁ ∧
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
            (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
              liveSiteCorrection Ra Rb ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
            (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
              liveSiteCorrection Ra Rb) ∧
            ((∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
              (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
              Ra.zero.rows = Ra.live.rows.erase a ∧ Ra.zero.cols = Ra.live.cols.erase b.rev)) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  obtain ⟨hM, hw', hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have ht0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hjp : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨⟨hcols0, s0, hs0mem, -, hrows0⟩, ⟨hcols1, s1, hs1mem, -, hrows1⟩⟩,
      ⟨hU₀, hU₁, hcW₀, hcW₁, hsp₀, hsp₁, hsch₀, hsch₁, hwords₀, hwords₁⟩, hU₀', hU₁', hprof⟩ :=
    mate_both_live_flags hχ hW hHH hI hH hs hph hshort hNF hNH α hα hj hjM hlf hlt hd₀ hd₁
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  have hs0' : s0 ∈ insert (SkewCoframeRigidity.Coframe.span U₀) (rowSet U₀) := by
    rw [hUs₀]; exact hs0mem
  have hs1' : s1 ∈ insert (SkewCoframeRigidity.Coframe.span U₁) (rowSet U₁) := by
    rw [hUs₁]; exact hs1mem
  obtain ⟨-, hs0w⟩ := bounds_of_mem_insert_rowSet U₀ hs0'
  obtain ⟨-, hs1w⟩ := bounds_of_mem_insert_rowSet U₁ hs1'
  rw [hUs₀] at hs0w
  rw [hUs₁] at hs1w
  have ha₀ := omitsRow_of_cap_flags U₀ hU₀ hUs₀ (OneTailActualCap.ofCut H χ.ω.width hd₀)
    hrows0 hcols0 hs0mem hs0w hsp₀
  have ha₁ := omitsRow_of_cap_flags U₁ hU₁ hUs₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
    hrows1 hcols1 hs1mem hs1w hsp₁
  have hsp₀' : span (rotate (betaRealize U₀ hU₀)) = χ.ω.width := span_rotate.trans hsp₀
  have hb := omitsRow_rotate_realize U₀ U₁ hU₀ hU₁ hUs₀ hprof hsp₁ hsp₀' ha₁
  have hα₀ : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile (betaRealize U₀ hU₀)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hcW₀ hsch₀.symm)
  have hax : ((⟨s0, by omega⟩ : Fin (χ.ω.width + 1)).val : ℤ) ∈ betaX (betaRealize U₀ hU₀) := by
    have := ha₀.1
    simpa [OneTailClosedFlags.ofSpan] using this
  have hbY : ((χ.ω.width : ℤ) - (⟨s1, by omega⟩ : Fin (χ.ω.width + 1)).val) ∈
      betaY (betaRealize U₀ hU₀) := by
    have h1 : ((⟨s1, by omega⟩ : Fin (χ.ω.width + 1)).val : ℤ) ∈
        betaX (rotate (betaRealize U₀ hU₀)) := by
      have := hb.1
      simpa [OneTailClosedFlags.ofSpan] using this
    have h2 := (SkewRibbonPeriod.mem_betaX_rotate hcW₀ _).mp h1
    rwa [hsp₀] at h2
  refine ⟨betaRealize U₀ hU₀, hcW₀, hsp₀, ⟨s0, by omega⟩, ⟨s1, by omega⟩,
    fun k hk => hwords₀ k hk, hax, hbY, ha₀, hb, hα₀, ?_⟩
  by_cases hn : OrdinaryZeroSpans (betaRealize U₀ hU₀)
      ((⟨s0, by omega⟩ : Fin (χ.ω.width + 1)).val : ℤ)
      ((χ.ω.width : ℤ) - (⟨s1, by omega⟩ : Fin (χ.ω.width + 1)).val)
  · exact Or.inl hn
  · refine Or.inr ?_
    obtain ⟨Ra, Rb, hRs, hRs', hl, hr, hq1, hq2, hRL, hRZ, hRL', hRZ', hRc, hRsl, hRc', hRsl', hg,
        hg', hcap, hcap', hV, hZr, hZc, hV', hZr', hZc'⟩ :=
      paired_readings_exist' (F := χ.ω.compose χ.D) (H := H)
        (U := betaRealize U₀ hU₀) (χ := χ) (s := s₀) hχ hW hHH hI hH hs hph hshort rfl hcW₀ hsp₀ hw
        (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
        hd₀ hd₁ ⟨s0, by omega⟩ ⟨s1, by omega⟩ ha₀ hb hn α hα₀
    obtain ⟨hP1, hP2⟩ := mapped_pair_references hw Ra Rb hRL hRZ
    have hTopH := (oneTailOriginalRead H hH hNH false).top
    have hTopR := (oneTailOriginalRead H hH hNH true).top
    -- the forward band
    have hF1 : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        (mappedReading Ra).normalized (mappedReading Ra).live.physicalInverse := by
      rw [oneTailBand_eq_window _ j ht]
      exact window_eq_live_reading (κ := positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))
        H hH hTopH (betaRealize U₀ hU₀) hcW₀ hsp₀ ht0 ht hjp (by simpa using hd₀)
        (cH.1 j hj hjM.le) (by have := cH.2 j hjM; rwa [← Nat.add_assoc])
        (fun k hk => hwords₀ k hk) (mappedReading Ra)
        (OneTailActualCap.ofCut H χ.ω.width hd₀)
        ⟨by rw [show (mappedReading Ra).cap.rows = Ra.cap.rows from rfl, hcap]; rfl,
          by rw [show (mappedReading Ra).cap.cols = Ra.cap.cols from rfl, hcap]; rfl⟩ hV
    have hF2 : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
        (mappedReading Rb).normalized (mappedReading Rb).live.physicalInverse := by
      rw [oneTailBand_eq_window _ j ht]
      refine window_eq_live_reading (κ := positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))
        (rotate H) (isConnectedSkew_rotate hH) hTopR (rotate (betaRealize U₀ hU₀))
        (isConnectedSkew_rotate hcW₀) hsp₀' ht0 ht hjp (by simpa using hd₁)
        (cHr.1 j hj hjM.le) (by have := cHr.2 j hjM; rwa [← Nat.add_assoc]) ?_
        (mappedReading Rb) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
        ⟨by rw [show (mappedReading Rb).cap.rows = Rb.cap.rows from rfl, hcap']; rfl,
          by rw [show (mappedReading Rb).cap.cols = Rb.cap.cols from rfl, hcap']; rfl⟩ hV'
      intro k hk
      have hkz : (k : ℤ) ≤ span (rotate (betaRealize U₀ hU₀)) := by
        rw [hsp₀']; exact_mod_cast hk
      have hkz' : (k : ℤ) ≤ span (betaRealize U₁ hU₁) := by
        rw [hsp₁]; exact_mod_cast hk
      obtain ⟨hx, hy⟩ := hwords₁ k hk
      refine ⟨hx.trans (Xw_eq_of_betaX (betaRealize_connected U₁ hU₁)
        (isConnectedSkew_rotate hcW₀) (by positivity) hkz' hkz ?_), hy.trans
        (Yw_eq_of_betaY (betaRealize_connected U₁ hU₁) (isConnectedSkew_rotate hcW₀)
        (by positivity) hkz' hkz ?_)⟩
      · exact (betaX_rotate_realize U₀ U₁ hU₀ hU₁ hUs₀ hprof k).symm
      · exact (betaY_rotate_realize U₀ U₁ hU₀ hU₁ hUs₀ hprof k).symm
    refine ⟨Ra, Rb, ⟨hRs, hRs', hl, hr, hq1, hq2, hRL, hRZ, hRL', hRZ', hRc, hRsl, hRc', hRsl',
      hcap, hg, hcap', hg', ?_, ?_⟩, hV, hZr, hZc⟩
    · rw [hF1, hP1]
    · rw [hF2, hP2]

/-- **The mate's bands at a pin live in both readings of the source.** -/
theorem mate_live_site_windows {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width) (a b : Fin (χ.ω.width + 1)),
      (OrdinaryZeroSpans U (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) ∨
        ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
            (ordinaryBalancedRaw χ.ω.width α),
          Ra.s = a ∧ Rb.s = b ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
          (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
          ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
          ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
          ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
          ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
          Ra.center = ordinaryMappedCapCenter H χ.ω.width α ∧
          Ra.slope = ordinaryMappedCapSlope H χ.ω.width ∧
          Rb.center = ordinaryMappedCapCenter (rotate H) χ.ω.width α ∧
          Rb.slope = ordinaryMappedCapSlope (rotate H) χ.ω.width ∧
          Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard ∧
          Ra.gauge = ordinaryMarkedCapUnit H χ.ω.width hd₀ ∧
          Rb.cap = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ∧
          Rb.gauge = ordinaryMarkedCapUnit (rotate H) χ.ω.width hd₁ ∧
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
            (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
              liveSiteCorrection Ra Rb ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
            (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
              liveSiteCorrection Ra Rb) := by
  obtain ⟨U, hU, hUw, a, b, -, -, -, -, -, -, h⟩ := mate_live_site_data hχ hW hHH hI hH hs hph hshort hNF hNH
    α hα hj hjM hlf hlt hd₀ hd₁
  refine ⟨U, hU, hUw, a, b, ?_⟩
  rcases h with h | ⟨Ra, Rb, hold, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨Ra, Rb, hold⟩

end SkewRestorationBash
