/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCompensatedAlgebra
import SkewRestorationBash.Exit.CompensatedTrace
import SkewRestorationBash.Exit.TwoTailSplitCapEdge
import SkewRestorationBash.Exit.TwoTailSplitPivots
import SkewRestorationBash.Exit.TwoTailSplitOwnerData
import SkewRestorationBash.Exit.TwoTailSplitRowZero
/-!
# The upper agreement of the first band with the cap window, split-zero mate

Split-zero analog of `mixed_c_hupper_forward` and `mixed_c_hupper_turned`: in the false reading the
change `band1 - band0` from the cap window to the first marked band vanishes in every non-first row on
and above the diagonal.  The compensated entering trace gives it for every owner start, with no
restriction on the owner start against `d`: rows through `d` vanish (`symmetric_E_rows`), and
`compensated_strict_lower_fr` applies with the first-row source increments of both readings
(`tts_split_source_owner_data`), the ceiling (`tts_split_cap_edge_ceiling_forward`), the three pivots
(`tts_split_c_pivots_forward`) and the per-reading support of the first rows above `d`
(`tts_split_pivot_row0_above`).  The only premise beyond the ceiling's is the same exact-count
premise `hexact`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported board and window data of all four readings.
/-- **`hupper` for the split-zero mate with forward owner, from the compensated trace.** -/
theorem tts_split_hupper_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hSplit : TtsSplitCuts χ cf ct)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := tts_split_source_owner_data hχ hW hHH hI hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt hSplit
  have hband := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hSplit.1 hSplit.2
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - cf.val := by omega
  have hdw : w - cf.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - cf.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hband σ a b (by
      have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
      omega)
    rwa [band1, band0] at this
  -- the source increments
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow (f false) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w := by
    have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
    exact this
  have sf0 : noTailWindow (f false) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have stP : noTailWindow (f true) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have st0 : noTailWindow (f true) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hSt : noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [stP, st0]; exact hyS
  have hsF : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsF0 : (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0
      ⟨w - cf.val, by omega⟩ = 0 := by
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrd _ rfl
  have hsFa : ∀ j : Fin (w + 1), w - cf.val < j.val →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0 j = 0 := by
    intro j hj
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrs j hj
  have hsT : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSt]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hcs : ∀ i j : Fin (w + 1), i.val + (w - cf.val) < j.val →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
      exact hys j (by simpa using hij)
    · exact hsT i j hi
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - cf.val, by omega⟩ : Fin (w + 1)).val = w - cf.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have ceilM := tts_split_cap_edge_ceiling_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hlt hSplit hexact
  have hIfs0 : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have hIzf : ∀ b : Fin (w + 1), noTailWindow (h false) 0 (w + 1) 0 b = 0 := fun b => hIz false b
  have hIzt : ∀ b : Fin (w + 1), noTailWindow (h true) 0 (w + 1) 0 b = 0 := fun b => hIz true b
  have hrow0 := tts_split_pivot_row0_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hSplit.1 hSplit.2
  have hceilcorner : ∀ σ : Bool,
      oneTailBand (h σ) p w 1 cf (Fin.last w) = noTailWindow (h σ) 0 (w + 1) cf (Fin.last w) := by
    intro σ
    have h0 := ceilM σ cf (Fin.last w) hcf0 (by simp only [Fin.val_last]; omega)
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    rw [band1]; exact h0
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, -⟩ := tts_split_owner_package_forward hχ hW hHH hI hph ht0 hF
    hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hSplit
  obtain ⟨hD0d, hDhi, hDcap⟩ := tts_split_c_pivots_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hcut hcutr hcf hct htf hst hlt hSplit U hU hcN hwN hspanU hprime hceilcorner
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hcut)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hcutr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below_of_vanish hw0 _ _ _ _ hPair hcf
    (fun a ha => (hct.column hw0).1 a (by omega))
  have hXc : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      (∀ a : Fin (w + 1), a.val < cf.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc = oneTailBand R p w 0 →
      ∀ a : Fin (w + 1), a.val < cf.val → noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
    intro R cap hvanR hcm a ha
    have h1 := congrFun (congrFun hcm a) (Fin.last w)
    rw [hz0 R]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
  have hXf := hXc (h false) (OneTailActualCap.ofCut H w hcutH) (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map (h false) hN hwp hM cH
      (OneTailActualCap.ofCut H w hcutH))
  have hXt := hXc (h true) (OneTailActualCap.ofCut (rotate H) w hcutHr) (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map (h true) hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  have hcuts2 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) :=
    fun D hD => ⟨(hcuts D hD).1, (hcuts D hD).2.1⟩
  have hsrc : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 ∧
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 :=
    fun i j hi => ⟨hsF i j hi, hsT i j hi⟩
  have hceilD : ∀ σ : Bool, ∀ i j : Fin (w + 1), 0 < i.val → i.val + (w - cf.val) ≤ j.val →
      noTailWindow (h σ) p (w + 1) i j = noTailWindow (h σ) 0 (w + 1) i j := by
    intro σ i j hi hij
    have := ceilM σ i j hi hij
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have hcd : cf.val + (w - cf.val) = w := by omega
  have hrows := symmetric_E_rows (w := w) (c := cf.val) (d := w - cf.val) hcd
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (symmetric_hedge h f hEq hpos (Fin.last w) (by simp [Fin.last]; omega) ha hcuts2)
    hsrc hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    (fun a b ha hb => by
      have ha' : a = cf := Fin.ext ha
      have hb' : b = Fin.last w := Fin.ext hb
      rw [ha', hb']
      have h0 := hDcap
      change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) cf (Fin.last w) ≠ 0 at h0
      simpa only [band1, Matrix.sub_apply] using h0)
    (fun a b ha hb => by
      have hb' : b = Fin.last w := Fin.ext hb
      by_cases ha0 : a = 0
      · have h0 := hDhi b (by rw [hb]; omega)
        change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0 b = 0 at h0
        rw [ha0, hb']
        rw [hb'] at h0
        simpa only [band1, Matrix.sub_apply] using h0
      · have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        have eF := hceilD false a (Fin.last w) hapos (by simp [Fin.last]; omega)
        have eT := hceilD true a (Fin.last w) hapos (by simp [Fin.last]; omega)
        rw [hb', Matrix.sub_apply, eF, eT, hXf a ha, hXt a ha, sub_zero])
  have hsup : ∀ b : Fin (w + 1), w - cf.val < b.val →
      noTailWindow (h false) p (w + 1) 0 b = 0 ∧ noTailWindow (h true) p (w + 1) 0 b = 0 ∧
        noTailWindow (f true) p (w + 1) 0 b = 0 ∧ noTailWindow (f false) p (w + 1) 0 b = 0 := by
    intro b hb
    have hb' : max (w - cf.val) (w - ct.val) < b.val := by omega
    obtain ⟨e1, e2⟩ := hrow0 b hb'
    change oneTailBand (h false) p w 1 0 b = 0 at e1
    change oneTailBand (h true) p w 1 0 b = 0 at e2
    refine ⟨by rw [← band1]; exact e1, by rw [← band1]; exact e2, ?_, ?_⟩
    · have := hcs 0 b (by simpa using hb)
      rw [Matrix.sub_apply, hIzs b, sub_zero] at this
      exact this
    · have := hsFa b hb
      rw [Matrix.sub_apply, hIfs0 b, sub_zero] at this
      exact this
  have hcdne : noTailWindow (h false) p (w + 1) 0 ⟨w - cf.val, by omega⟩ -
      noTailWindow (h true) p (w + 1) 0 ⟨w - cf.val, by omega⟩ ≠ 0 := by
    have := hD0d
    change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0
      ⟨w - cf.val, by omega⟩ ≠ 0 at this
    simpa only [band1, Matrix.sub_apply] using this
  have hN1 : 1 < N + 1 := by omega
  have hcutLp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := fun D hD => (hcuts D hD).1
  have hcutRp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := fun D hD => (hcuts D hD).2.1
  have hcutL0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram 0 := fun D _ => cut0 D
  have hcutR0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + (w + 1)) := fun D hD => by
    simpa using (hcuts D hD).2.2
  have hdle : w - cf.val ≤ w := by omega
  have hmain := compensated_strict_lower_fr (w := w) (d := w - cf.val) hdle
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    hIzf hIzt hIfs0 hIzs hsF hsT hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    hrows hsup hcdne
    (fun v hv => mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨w - cf.val, by omega⟩
      (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v (w - cf.val) hdle hd0)
      (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v (w - cf.val) hdle hd0)
      (cap_edge_entM_pair h f hEq hpos ⟨w - cf.val, by omega⟩ ha hcuts2)
      (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · subst hv0
        exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨0, by omega⟩ ⟨0, by omega⟩
          (cap_self_pair_zero h f hEq (a := p) ha hN1 hcutLp hcutRp)
          (cap_self_pair_zero h f hEq (a := 0) hfit0 hN1 hcutL0 hcutR0)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
      · exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨v, by omega⟩
          (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v v (by omega) hvpos)
          (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v v (by omega) hvpos)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨w - cf.val, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨v, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
  intro i k hi hik
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
  have := hmain i k (by exact_mod_cast hik)
  simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply] at this
  simpa only [oneTailBand, Nat.zero_mul, Nat.one_mul] using this

set_option maxHeartbeats 12800000 in
-- The assembly runs through the exported board and window data of all four readings.
/-- **`hupper` for the split-zero mate with turned owner, from the compensated trace.** -/
theorem tts_split_hupper_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hSplit : TtsSplitCuts χ cf ct)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := tts_split_source_owner_data_turned hχ hW hHH hI
      hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt hSplit
  have hband := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hSplit.1 hSplit.2
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hct.pos
  have hcfw := hct.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - ct.val := by omega
  have hdw : w - ct.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - ct.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hband σ a b (by
      have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
      omega)
    rwa [band1, band0] at this
  -- the source increments
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow (f false) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w := by
    have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
    exact this
  have sf0 : noTailWindow (f false) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have stP : noTailWindow (f true) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have st0 : noTailWindow (f true) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hSt : noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [stP, st0]; exact hyS
  have hsFf : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsFt : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSt]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsF0 : (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) 0
      ⟨w - ct.val, by omega⟩ = 0 := by
    rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrd _ rfl
  have hsFa : ∀ j : Fin (w + 1), w - ct.val < j.val →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) 0 j = 0 := by
    intro j hj
    rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hys j hj
  have hcs : ∀ i j : Fin (w + 1), i.val + (w - ct.val) < j.val →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
      exact hrs j (by simpa using hij)
    · exact hsFf i j hi
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - ct.val, by omega⟩ : Fin (w + 1)).val = w - ct.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have ceilM := tts_split_cap_edge_ceiling_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst hlt hSplit hexact
  have hIfs0 : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have hIts0 : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have hIzf : ∀ b : Fin (w + 1), noTailWindow (h false) 0 (w + 1) 0 b = 0 := fun b => hIz false b
  have hIzt : ∀ b : Fin (w + 1), noTailWindow (h true) 0 (w + 1) 0 b = 0 := fun b => hIz true b
  have hrow0 := tts_split_pivot_row0_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hSplit.1 hSplit.2
  have hceilcorner : ∀ σ : Bool,
      oneTailBand (h σ) p w 1 ct (Fin.last w) = noTailWindow (h σ) 0 (w + 1) ct (Fin.last w) := by
    intro σ
    have h0 := ceilM σ ct (Fin.last w) hct.pos (by simp only [Fin.val_last]; omega)
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    rw [band1]; exact h0
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, -⟩ := tts_split_owner_package_turned hχ hW hHH hI hph ht0 hF
    hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hSplit
  obtain ⟨hD0d, hDhi, hDcap⟩ := tts_split_c_pivots_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hcut hcutr hcf hct htf hst hlt hSplit U hU hcN hwN hspanU hprime hceilcorner
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hcut)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hcutr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan0 := fun a (ha : a.val < ct.val) => BlockCorner.pair_support_below_of_vanish hw0 _ _ _ _
    ((add_comm _ _).trans (hPair.trans (add_comm _ _))) hct
    (fun a' ha' => (hcf.column hw0).1 a' (by omega)) a ha
  have hvan := fun a (ha : a.val < ct.val) => (⟨(hvan0 a ha).2, (hvan0 a ha).1⟩ : _ ∧ _)
  have hXc : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      (∀ a : Fin (w + 1), a.val < ct.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc = oneTailBand R p w 0 →
      ∀ a : Fin (w + 1), a.val < ct.val → noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
    intro R cap hvanR hcm a ha
    have h1 := congrFun (congrFun hcm a) (Fin.last w)
    rw [hz0 R]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
  have hXf := hXc (h false) (OneTailActualCap.ofCut H w hcutH) (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map (h false) hN hwp hM cH
      (OneTailActualCap.ofCut H w hcutH))
  have hXt := hXc (h true) (OneTailActualCap.ofCut (rotate H) w hcutHr) (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map (h true) hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  have hcuts2 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) :=
    fun D hD => ⟨(hcuts D hD).1, (hcuts D hD).2.1⟩
  have hsrc : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 ∧
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 :=
    fun i j hi => ⟨hsFf i j hi, hsFt i j hi⟩
  have hceilD : ∀ σ : Bool, ∀ i j : Fin (w + 1), 0 < i.val → i.val + (w - ct.val) ≤ j.val →
      noTailWindow (h σ) p (w + 1) i j = noTailWindow (h σ) 0 (w + 1) i j := by
    intro σ i j hi hij
    have := ceilM σ i j hi hij
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have hcd : ct.val + (w - ct.val) = w := by omega
  have hrows := symmetric_E_rows (w := w) (c := ct.val) (d := w - ct.val) hcd
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (symmetric_hedge h f hEq hpos (Fin.last w) (by simp [Fin.last]; omega) ha hcuts2)
    hsrc hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    (fun a b ha hb => by
      have ha' : a = ct := Fin.ext ha
      have hb' : b = Fin.last w := Fin.ext hb
      rw [ha', hb']
      have h0 := hDcap
      change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) ct (Fin.last w) ≠ 0 at h0
      simpa only [band1, Matrix.sub_apply] using h0)
    (fun a b ha hb => by
      have hb' : b = Fin.last w := Fin.ext hb
      by_cases ha0 : a = 0
      · have h0 := hDhi b (by rw [hb]; omega)
        change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0 b = 0 at h0
        rw [ha0, hb']
        rw [hb'] at h0
        simpa only [band1, Matrix.sub_apply] using h0
      · have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        have eF := hceilD false a (Fin.last w) hapos (by simp [Fin.last]; omega)
        have eT := hceilD true a (Fin.last w) hapos (by simp [Fin.last]; omega)
        rw [hb', Matrix.sub_apply, eF, eT, hXf a ha, hXt a ha, sub_zero])
  have hsup : ∀ b : Fin (w + 1), w - ct.val < b.val →
      noTailWindow (h false) p (w + 1) 0 b = 0 ∧ noTailWindow (h true) p (w + 1) 0 b = 0 ∧
        noTailWindow (f true) p (w + 1) 0 b = 0 ∧ noTailWindow (f false) p (w + 1) 0 b = 0 := by
    intro b hb
    have hb' : max (w - cf.val) (w - ct.val) < b.val := by omega
    obtain ⟨e1, e2⟩ := hrow0 b hb'
    change oneTailBand (h false) p w 1 0 b = 0 at e1
    change oneTailBand (h true) p w 1 0 b = 0 at e2
    refine ⟨by rw [← band1]; exact e1, by rw [← band1]; exact e2, ?_, ?_⟩
    · have := hsFa b hb
      rw [Matrix.sub_apply, hIts0 b, sub_zero] at this
      exact this
    · have := hcs 0 b (by simpa using hb)
      rw [Matrix.sub_apply, hIfs0 b, sub_zero] at this
      exact this
  have hcdne : noTailWindow (h false) p (w + 1) 0 ⟨w - ct.val, by omega⟩ -
      noTailWindow (h true) p (w + 1) 0 ⟨w - ct.val, by omega⟩ ≠ 0 := by
    have := hD0d
    change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0
      ⟨w - ct.val, by omega⟩ ≠ 0 at this
    simpa only [band1, Matrix.sub_apply] using this
  have hN1 : 1 < N + 1 := by omega
  have hcutLp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := fun D hD => (hcuts D hD).1
  have hcutRp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := fun D hD => (hcuts D hD).2.1
  have hcutL0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram 0 := fun D _ => cut0 D
  have hcutR0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + (w + 1)) := fun D hD => by
    simpa using (hcuts D hD).2.2
  have hdle : w - ct.val ≤ w := by omega
  have hmain := compensated_strict_lower_fr (w := w) (d := w - ct.val) hdle
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    hIzf hIzt hIfs0 hIts0 hsFf hsFt hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    hrows hsup hcdne
    (fun v hv => mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨w - ct.val, by omega⟩
      (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v (w - ct.val) hdle hd0)
      (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v (w - ct.val) hdle hd0)
      (cap_edge_entM_pair h f hEq hpos ⟨w - ct.val, by omega⟩ ha hcuts2)
      (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · subst hv0
        exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨0, by omega⟩ ⟨0, by omega⟩
          (cap_self_pair_zero h f hEq (a := p) ha hN1 hcutLp hcutRp)
          (cap_self_pair_zero h f hEq (a := 0) hfit0 hN1 hcutL0 hcutR0)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
      · exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨v, by omega⟩
          (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v v (by omega) hvpos)
          (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v v (by omega) hvpos)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨w - ct.val, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨v, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
  intro i k hi hik
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
  have := hmain i k (by exact_mod_cast hik)
  simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply] at this
  simpa only [oneTailBand, Nat.zero_mul, Nat.one_mul] using this

end SkewRestorationBash
