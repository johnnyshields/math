/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedETO
import SkewRestorationBash.Exit.CommutantOfETO
import SkewRestorationBash.Exit.MixedMateHeads
import SkewRestorationBash.Exit.MixedSourceTurned

/-!
# The interior edge equation of the mixed (c) mate

The marked edge equations of the all-east chain hold verbatim for the mixed (c) source, because
the source's first and second windows differ in row zero only (`mixed_c_source_row_support`) and a
matrix with vanishing first column kills a row-zero tensor: the difference of the internal edge and
the cap edge, summed over the two readings, has the same source value, which is zero
(`mixed_c_interior_eto`).  With the pivots of the short commutant test this gives the vanishing of
the first-row-removed cap difference (`mixed_c_interior_E_zero`), and the two readings' differences
are opposite off row zero (`mixed_c_pair_rows`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

private theorem cut_zero' (D : Diagram) : HasPhysicalSquareCutBefore D 0 := by
  unfold HasPhysicalSquareCutBefore
  intro B i
  exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩

set_option maxHeartbeats 3200000 in
theorem mixed_c_interior_eto {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D) {q : ℕ}
    (hq : q ≤ χ.ω.width)
    (hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2) :
    ((oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) *
        ordinaryStrideShift CohField (χ.ω.width + 1) q -
      (Shields.toeplitzLower
          (noTailConnection (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat q)
          (χ.ω.width + 1) -
        Shields.toeplitzLower
          (noTailConnection (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat q)
          (χ.ω.width + 1))) *
      dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hpos : 0 < p := by omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have h3p : 3 * p ≤ M * p := Nat.mul_le_mul_right p hM3
  have ha0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hb1 : 0 + p + (w + 1) ≤ N + 1 := by omega
  have ha1 : p + (w + 1) ≤ N + 1 := by omega
  have hb2 : p + p + (w + 1) ≤ N + 1 := by omega
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram M p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have c_p : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := by
    intro D hD
    simpa using (hGrid D hD).1 1 (by omega) (by omega)
  have c_01 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + p + (w + 1)) := by
    intro D hD
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 0 + p + (w + 1) = 1 * p + w + 1 by omega]
  have c_12 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + p + (w + 1)) := by
    intro D hD
    have := (hGrid D hD).2 2 (by omega)
    rwa [show p + p + (w + 1) = 2 * p + w + 1 by omega]
  have e01 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      (matrixDerivative (rawLetterDerivation (p + q)) D.Q).submatrix (strideWindow hb1)
          (strideWindow ha0) =
        pathEdge (ordinaryStrideShift CohField (w + 1) q)
          (Shields.toeplitzLower (noTailConnection D p q) (w + 1))
          (noTailWindow D 0 (w + 1)) (noTailWindow D (0 + p) (w + 1)) :=
    fun D hD => marked_edge D hpos hq ha0 hb1 (cut_zero' _) (c_01 D hD) (c_p D hD)
  have e12 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      (matrixDerivative (rawLetterDerivation (p + q)) D.Q).submatrix (strideWindow hb2)
          (strideWindow ha1) =
        pathEdge (ordinaryStrideShift CohField (w + 1) q)
          (Shields.toeplitzLower (noTailConnection D p q) (w + 1))
          (noTailWindow D p (w + 1)) (noTailWindow D (p + p) (w + 1)) :=
    fun D hD => marked_edge D hpos hq ha1 hb2 (c_p D hD) (c_12 D hD) (c_p D hD)
  have o01 := no_tail_differentiate_pair h f hEq (p + q) (strideWindow ha0) (strideWindow hb1)
  have o12 := no_tail_differentiate_pair h f hEq (p + q) (strideWindow ha1) (strideWindow hb2)
  dsimp only at o01 o12
  rw [e01 (h false) (by simp), e01 (h true) (by simp), e01 (f false) (by simp),
    e01 (f true) (by simp)] at o01
  rw [e12 (h false) (by simp), e12 (h true) (by simp), e12 (f false) (by simp),
    e12 (f true) (by simp)] at o12
  have w0 : ∀ D : NoTailRead N, noTailWindow D 0 (w + 1) = oneTailBand D p w 0 := by
    intro D; simp [oneTailBand]
  have w1 : ∀ D : NoTailRead N, noTailWindow D (0 + p) (w + 1) = oneTailBand D p w 1 := by
    intro D; simp [oneTailBand]
  have w1' : ∀ D : NoTailRead N, noTailWindow D p (w + 1) = oneTailBand D p w 1 := by
    intro D; simp [oneTailBand]
  have w2 : ∀ D : NoTailRead N, noTailWindow D (p + p) (w + 1) = oneTailBand D p w 2 := by
    intro D; unfold oneTailBand; rw [two_mul]
  simp only [w0, w1] at o01
  simp only [w1', w2] at o12
  -- the source windows
  have fit : ∀ k, k ≤ 2 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    omega
  have conv : ∀ (σ : Bool) (k : ℕ), k * p + (w + 1) ≤ N + 1 →
      oneTailBand (f σ) p w k =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ) (k * p) w := by
    intro σ k hk
    cases σ
    · exact (padWin_eq_band_false hF hNF hFTop hk).symm
    · exact (padWin_eq_band_true hF hNF hFTop hk).symm
  have hbit1 : ordinarySourceLiveBit χ.D 1 = false := hAE 1 (by omega) (by omega)
  have hbit1' : ordinarySourceLiveBit χ.D ((span χ.D - 1 : ℕ) : ℤ) = false :=
    hAE (span χ.D - 1) (by omega) (by omega)
  have sf2 : oneTailBand (f false) p w 2 = oneTailBand (f false) p w 1 := by
    have := mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF
      (j := 2) (j' := 1) (by omega) (by omega) (by omega) (by omega)
      (by rw [hAE 2 (by omega) (by omega), hAE 1 (by omega) (by omega)])
    exact this
  have st2 : oneTailBand (f true) p w 2 = oneTailBand (f true) p w 1 := by
    have hFc := isConnectedSkew_rotate hF
    have hspF : span (χ.ω.compose χ.D) = span χ.D * p + w := hFspan
    have hbM2 : ordinarySourceLiveBit χ.D (span χ.D - 2 : ℕ) = false :=
      hAE (span χ.D - 2) (by omega) (by omega)
    have hbM1 : ordinarySourceLiveBit χ.D (span χ.D - 1 : ℕ) = false :=
      hAE (span χ.D - 1) (by omega) (by omega)
    refine oneTailBand_eq_of_words (f true) hFc cFr (by omega) (by omega) (by omega) (by omega)
      ?_ (fun j hj => by
        show j * p + (w + 1) ≤ N + 1
        have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
        rw [Nat.add_mul, one_mul] at this
        omega) hpos
    intro k hk
    have t2 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF (j := 2) (k := k) (by omega) hk
    have t1 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF (j := 1) (k := k) (by omega) hk
    have e := mixed_c_source_pin_words_eq hχ hW hc hI hph (j := M - 2) (j' := M - 1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hbM2, hbM1]) (w - k) (by omega)
    show Xw (rotate (χ.ω.compose χ.D)) ((2 * p + k : ℕ) : ℤ) = Xw (rotate (χ.ω.compose χ.D)) ((1 * p + k : ℕ) : ℤ) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((2 * p + k : ℕ) : ℤ) = Yw (rotate (χ.ω.compose χ.D)) ((1 * p + k : ℕ) : ℤ)
    rw [t2.1, t2.2, t1.1, t1.2]
    exact ⟨e.2, e.1⟩
  have hsrcf : ∀ a b : Fin (w + 1), a ≠ 0 →
      (oneTailBand (f false) p w 1 - oneTailBand (f false) p w 0) a b = 0 := by
    intro a b hab
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_interior_surgery hχ hW hc hI hph hF hFTop hN hwp
      (by omega) cF (j := 1) (by omega) (by omega) hbit1
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ p w 1 - oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ p w 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]
  have hsrct : ∀ a b : Fin (w + 1), a ≠ 0 →
      (oneTailBand (f true) p w 1 - oneTailBand (f true) p w 0) a b = 0 := by
    intro a b hab
    have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (f true).top
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_turned_surgery hχ hW hc hI hph hF hGr hN hwp
      (by omega) cFr (k := 1) (by omega) (by omega) hbit1'
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ p w 1 -
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ p w 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]
  -- the paired window sums
  have hwsum : ∀ j, j * p + (w + 1) ≤ N + 1 →
      oneTailBand (h false) p w j + oneTailBand (h true) p w j =
        oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hB1 := hwsum 1 (fit 1 (by omega))
  have hB0 := hwsum 0 (fit 0 (by omega))
  have hZ' := hZ
  rw [← hZ false, ← hZ true] at o12
  rw [sf2] at o12
  rw [st2] at o12
  refine eto_of_edges (ordinaryStrideShift CohField (w + 1) q)
    (oneTailBand (h false) p w 1) (oneTailBand (h false) p w 0)
    (Shields.toeplitzLower (noTailConnection (h false) p q) (w + 1))
    (oneTailBand (h true) p w 1) (oneTailBand (h true) p w 0)
    (Shields.toeplitzLower (noTailConnection (h true) p q) (w + 1))
    (oneTailBand (f false) p w 1) (oneTailBand (f false) p w 0)
    (Shields.toeplitzLower (noTailConnection (f false) p q) (w + 1))
    (oneTailBand (f true) p w 1) (oneTailBand (f true) p w 0)
    (Shields.toeplitzLower (noTailConnection (f true) p q) (w + 1)) ?_ ?_ ?_ ?_
  · rw [← pathEdge_diag_sub, ← pathEdge_diag_sub, ← pathEdge_diag_sub, ← pathEdge_diag_sub]
    calc _ = (pathEdge _ _ (oneTailBand (h false) p w 1) (oneTailBand (h false) p w 1) +
              pathEdge _ _ (oneTailBand (h true) p w 1) (oneTailBand (h true) p w 1)) -
            (pathEdge _ _ (oneTailBand (h false) p w 0) (oneTailBand (h false) p w 1) +
              pathEdge _ _ (oneTailBand (h true) p w 0) (oneTailBand (h true) p w 1)) := by abel
      _ = _ := by rw [o12, o01]; abel
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← w1']; exact window_connection_first_column (h false) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (h true) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (f false) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (f true) (a := p) hq rfl ha1 i
  · intro i j hi
    exact ⟨hsrcf i j hi, hsrct i j hi⟩
  · have e1 := hB1
    have e0 := hB0
    calc _ = (oneTailBand (h false) p w 1 + oneTailBand (h true) p w 1) -
          (oneTailBand (h false) p w 0 + oneTailBand (h true) p w 0) := by abel
      _ = _ := by rw [e1, e0]; abel

/-- **The first and second windows of the mixed (c) source differ in row zero only**, in both
readings. -/
theorem mixed_c_source_row_support {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 2 ≤ span χ.D) :
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) ∧
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hbit1 : ordinarySourceLiveBit χ.D 1 = false := hAE 1 (by omega) (by omega)
  have hbit1' : ordinarySourceLiveBit χ.D ((span χ.D - 1 : ℕ) : ℤ) = false :=
    hAE (span χ.D - 1) (by omega) (by omega)
  constructor
  · intro a b hab
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_interior_surgery hχ hW hc hI hph hF hFTop hN hwp
      (by omega) cF (j := 1) (by omega) (by omega) hbit1
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]
  · intro a b hab
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_turned_surgery hχ hW hc hI hph hF hGr hN hwp
      (by omega) cFr (k := 1) (by omega) (by omega) hbit1'
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]

/-- **The first-row-removed cap differences of the two readings of the mate are opposite.** -/
theorem mixed_c_pair_rows {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 2 ≤ span χ.D) :
    ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) a b +
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) a b = 0 := by
  classical
  obtain ⟨hf, ht⟩ := mixed_c_source_row_support hχ hW hc hI hph hF hNF hAE hM3
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hEq : (oneTailOriginalRead H hH hNH false).Q + (oneTailOriginalRead H hH hNH true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
  have hwsum : ∀ j, j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j +
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j +
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have h1 := hwsum 1 (by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega)
  have h0 := hwsum 0 (by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 0 + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega)
  intro a b hab
  have e1 := congrFun (congrFun h1 a) b
  have e0 := congrFun (congrFun h0 a) b
  have fa := hf a b hab
  have ta := ht a b hab
  simp only [Matrix.add_apply, Matrix.sub_apply] at e1 e0 fa ta ⊢
  linear_combination e1 - e0 + fa + ta

set_option maxHeartbeats 1600000 in
/-- **The first-row-removed cap difference of the mixed (c) mate vanishes.**  From the literal
stationarity of the interior bands and the three pivots of the short commutant test. -/
theorem mixed_c_interior_E_zero {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D)
    (hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2)
    {c₀ d : ℕ} (hcd : c₀ ≤ d) (hcw : c₀ + d = χ.ω.width)
    (hD0d : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨d, by omega⟩ ≠ 0)
    (hD0hi : ∀ b : Fin (χ.ω.width + 1), d < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0)
    (hDcw : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ⟨c₀, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0) :
    dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h3p : 3 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM3
  have ha : p + (w + 1) ≤ N + 1 := by omega
  let h := oneTailOriginalRead H hH hNH
  let Zf := oneTailBand (h false) p w 1
  let Zt := oneTailBand (h true) p w 1
  let If := oneTailBand (h false) p w 0
  have heto : ∀ q : Fin (w + 1),
      ((Zf - Zt) * ordinaryStrideShift CohField (w + 1) q.val -
        lowerToeplitz w (colFn (Zf - Zt) q)) * dropFirstRow (Zf - If) = 0 := by
    intro q
    have := mixed_c_interior_eto hχ hW hc hI hph hF hNF hH hs hNH hAE hM3
      (q := q.val) (by omega) hZ
    rw [connection_eq_colFn (h false) (by omega) ha, connection_eq_colFn (h true) (by omega) ha,
      ← lowerToeplitz_sub, ← colFn_sub] at this
    have w1' : ∀ D : NoTailRead N, noTailWindow D p (w + 1) = oneTailBand D p w 1 := by
      intro D; simp [oneTailBand]
    rw [w1' (h false), w1' (h true)] at this
    exact this
  have hcol : ∀ j : Fin (w + 1), colFn (dropFirstRow (Zf - If)) j = 0 := by
    intro j
    have hcomm := commutant_of_eto (Zf - Zt) (dropFirstRow (Zf - If)) heto j
    have hu0 : colFn (dropFirstRow (Zf - If)) j 0 = 0 := by
      have h0 : dropFirstRow (Zf - If) 0 j = 0 := by simp [dropFirstRow]
      exact (colFn_apply (dropFirstRow (Zf - If)) j 0).trans h0
    have := toeplitz_commutant_zero hcd hcw (Zf - Zt) hD0d hD0hi hDcw
      (colFn (dropFirstRow (Zf - If)) j) hu0 hcomm
    funext n
    by_cases hn : n ≤ w
    · exact this n hn
    · simp [colFn, show ¬ n < w + 1 by omega]
  ext i j
  have := congrFun (hcol j) i.val
  rw [colFn_apply] at this
  simpa using this

end SkewRestorationBash
