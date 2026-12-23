/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSelectedDriver.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial
import SkewRestorationClock.Grid.TwoMarkFullDriverAssembly

/-!
# Native compensated action of the selected trial

The positive rows of the trial in the reflected head determine the nonpivot columns of the
first kernel block. This comparison uses the actual selected trial and the neutral frame in
the mate's gauges, without requiring a free square inside the trial.
-/

namespace SkewRestorationClock.Grid

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Probes

private theorem weight_turn {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    bW m (antiT L) = bW m L := by
  unfold bW
  rw [antiT_antiT]
  ac_rfl

private theorem low_ratio_eq_one {p : ℕ} {R : LambdaField⟦X⟧} (h0 : constantCoeff R = 1)
    (hg : GriddedBelow p p R) : AgreeBelow p R 1 := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, constantCoeff_one]
  · rw [hg k hk (fun h => (Nat.not_le_of_lt hk) (Nat.le_of_dvd hk0 h)), coeff_one,
      if_neg hk0.ne']

private theorem trial_first_kernel_action {m p w M : ℕ}
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hm : m = M * p + w) (hM : 1 < M) (hw : w < p)
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0)
    (hV : constantCoeff (unitU m T jtSeries) ≠ 0)
    (hV' : constantCoeff (unitU m (antiT T) jtSeries) ≠ 0)
    (hW : AgreeBelow p (bW m T) (bW m L))
    (hrow : NoLaterRows m w ((M - 1) * p) (antiT T))
    (hdev : Cell.headDev (antiT T) p w (M - 1) = 0)
    (hinit : pB m (antiT L) 0 w = pB m (antiT T) 0 w)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hcap : InitialCap (pB m (antiT L) 0 w)
      (projOpOf (antiT Z) jtSeries (unitU m (antiT L) jtSeries)))
    (v : Fin (w + 1) → LambdaField) (hv : rhoRow w (bW m L) ⬝ᵥ v = 0) :
    blk (kOp T (unitU m T jtSeries) (unitU m (antiT T) jtSeries)) p p (w + 1) *ᵥ
      coeffVec w (bSeries (bW m L) w v) = projOpOf Z jtSeries (unitU m L jtSeries) *ᵥ v := by
  let a := (M - 1) * p
  let U := unitU m L jtSeries
  let U' := unitU m (antiT L) jtSeries
  let V := unitU m T jtSeries
  let V' := unitU m (antiT T) jtSeries
  let W := bW m L
  let W₀ := bW m T
  let A := projOpOf Z jtSeries U
  let B := projOpOf (antiT Z) jtSeries U'
  let KT := kOp T V V'
  let KZ := kOp Z U U'
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hW0 : constantCoeff W₀ ≠ 0 := by
    change constantCoeff (jtSeries * V * V') ≠ 0
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hV) hV'
  have hW1 : constantCoeff W ≠ 0 := by
    change constantCoeff (jtSeries * U * U') ≠ 0
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have ha : a + p = M * p := calc
    _ = (M - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
    _ = M * p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have hwin : a + (w + 1) ≤ m + 1 := by omega
  have hAlign : p + (w + 1) + a = m + 1 := by omega
  have hKT : projOp m (antiT T) jtSeries * mulMat m W₀⁻¹ = kOp (antiT T) V' V := by
    have h := projOpOf_mul_inv_wOf (antiT T) hH hV' hV
    rw [wOf_comm] at h
    simpa only [projOp, W₀, bW, wOf, ← mul_assoc] using h
  have hKB : B * mulMat w W⁻¹ = kOp (antiT Z) U' U := by
    have h := projOpOf_mul_inv_wOf (antiT Z) hH hU' hU
    rw [wOf_comm] at h
    simpa only [B, W, bW, wOf, ← mul_assoc] using h
  have hKA : A * mulMat w W⁻¹ = KZ := by
    simpa only [A, W, bW, KZ, wOf, ← mul_assoc] using projOpOf_mul_inv_wOf Z hH hU hU'
  have hprod := block_mul_row (projOp m (antiT T) jtSeries) (mulMat m W₀⁻¹) a a a (w + 1) hwin
    (by
      intro u v hu b hb
      rcases hb with hb | hb
      · rw [ext_mulMat, if_neg (by omega), mul_zero]
      · rw [hrow (a + u) b (by omega) (by have := u.2; omega) hb, zero_mul])
  rw [blk_mulMat_diag _ hwin] at hprod
  obtain ⟨c, hc⟩ := firstRow_of_headDev (antiT T) p w (M - 1) hdev
  have hcapT : InitialCap (pB m (antiT T) 0 w) (pB m (antiT T) a w) :=
    initialCap_of_firstRow_diff hc
  have hrows : Cell.RowEq (pB m (antiT T) a w) B :=
    (initialCap_iff_rowEq.mp hcapT).trans' (by rw [← hinit]; exact (initialCap_iff_rowEq.mp hcap).symm')
  have hWt : mulMat w W₀⁻¹ = mulMat w W⁻¹ :=
    mulMat_congr (fun n hn => (hW.inv hW0 hW1) n (by omega))
  have hturned : Cell.RowEq (antiT (blk KT p p (w + 1))) (antiT KZ) := by
    rw [← blk_antiT KT (a := p) (a' := a) (ℓ := w + 1) hAlign]
    change Cell.RowEq (blk (antiT (kOp T V V')) a a (w + 1)) (antiT (kOp Z U U'))
    rw [antiT_kOp, antiT_kOp, ← hKT, ← hKB]
    exact hprod.trans' (by rw [hWt]; exact hrows.mul_right' _)
  have hb : coeff w (bSeries W w v) = 0 := coeff_bSeries_w_zero W w v hv
  have hact : blk KT p p (w + 1) *ᵥ coeffVec w (bSeries W w v) =
      KZ *ᵥ coeffVec w (bSeries W w v) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (Nat.lt_succ_iff.mp j.2).lt_or_eq with hj | hj
    · have hj' : ((j.rev : Fin (w + 1)) : ℕ) ≠ 0 := by rw [Fin.val_rev]; omega
      have e := hturned j.rev hj' i.rev
      simp only [antiT_apply, Fin.rev_rev] at e
      rw [e]
    · rw [hj, hb, mul_zero, mul_zero]
  change blk KT p p (w + 1) *ᵥ coeffVec w (bSeries W w v) = A *ᵥ v
  rw [hact, ← hKA, ← Matrix.mulVec_mulVec, mulMat_mulVec, mul_comm W⁻¹,
    coeffVec_compensated_driver hW1 v]

private theorem trial_first_kernel_action_turn {m p w M : ℕ}
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hm : m = M * p + w) (hM : 1 < M) (hw : w < p)
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0)
    (hV : constantCoeff (unitU m T jtSeries) ≠ 0)
    (hV' : constantCoeff (unitU m (antiT T) jtSeries) ≠ 0)
    (hW : AgreeBelow p (bW m T) (bW m L))
    (hrow : NoLaterRows m w ((M - 1) * p) T) (hdev : Cell.headDev T p w (M - 1) = 0)
    (hinit : pB m L 0 w = pB m T 0 w)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hcap : InitialCap (pB m L 0 w) (projOpOf Z jtSeries (unitU m L jtSeries)))
    (v : Fin (w + 1) → LambdaField) (hv : rhoRow w (bW m (antiT L)) ⬝ᵥ v = 0) :
    blk (kOp (antiT T) (unitU m (antiT T) jtSeries) (unitU m T jtSeries)) p p (w + 1) *ᵥ
      coeffVec w (bSeries (bW m (antiT L)) w v) =
        projOpOf (antiT Z) jtSeries (unitU m (antiT L) jtSeries) *ᵥ v := by
  have ht : AgreeBelow p (bW m (antiT T)) (bW m (antiT L)) := by
    simpa only [weight_turn] using hW
  have hcap' : InitialCap (pB m (antiT (antiT L)) 0 w)
      (projOpOf (antiT (antiT Z)) jtSeries (unitU m (antiT (antiT L)) jtSeries)) := by
    simpa only [antiT_antiT] using hcap
  have h := trial_first_kernel_action (m := m) (p := p) (w := w) (M := M)
    (L := antiT L) (T := antiT T) hm hM hw hU' (by simpa only [antiT_antiT] using hU)
    hV' (by simpa only [antiT_antiT] using hV) ht
    (by simpa only [antiT_antiT] using hrow) (by simpa only [antiT_antiT] using hdev)
    (by simpa only [antiT_antiT] using hinit) (antiT Z) hcap' v hv
  simpa only [antiT_antiT] using h

set_option maxHeartbeats 800000 in
-- The covered constructors normalize the double turn inside the transported trial and its gauges.
/-- The data of a first covered head use the grid prefix of the opposite ratio only through
its own whole. In particular, a shorter whole does not require a greatest-head return. -/
theorem selectedTrial_covered_first_drivers {r m p M r' : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram} (S : SelectedTrial PH ω p M r' a D)
    (hspan : Prof.span PH = m) (hm : Prof.span PH = M * p + ω.width)
    (hM : 1 < M) (hw : ω.width < p)
    (hgP : GriddedBelow p p (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p p (ratioM PH (ω.compose (trialOuter r' M a D))))
    (Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField)
    (hAp : InitialCap (pB m (castBoard PH hspan) 0 ω.width)
      (projOpOf Z jtSeries (unitU m (castBoard PH hspan) jtSeries)))
    (hAm : InitialCap (pB m (antiT (castBoard PH hspan)) 0 ω.width)
      (adj (gram ω.width (bW m (castBoard PH hspan)))
        (projOpOf Z jtSeries (unitU m (castBoard PH hspan) jtSeries)))) :
    let A := projOpOf Z jtSeries (unitU m (castBoard PH hspan) jtSeries)
    let B := adj (gram ω.width (bW m (castBoard PH hspan))) A
    (∀ b l, LargeComp PH p ω.width b l → b ≤ 1 → 1 ≤ b + l →
      GriddedBelow p (l * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D))) →
      FirstReadDriver (castBoard PH hspan) p M A) ∧
    (∀ b l, LargeComp PH.rotate p ω.width b l → b ≤ 1 → 1 ≤ b + l →
      GriddedBelow p (l * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))) →
      FirstReadDriver (antiT (castBoard PH hspan)) p M B) := by
  subst m
  let m := Prof.span PH
  let L := Prof.properPaddedInverse PH
  let w := ω.width
  let T := S.board
  let BT := ω.compose (trialOuter r' M a D)
  let A := projOpOf Z jtSeries (unitU m L jtSeries)
  let B := adj (gram w (bW m L)) A
  have hP0 : constantCoeff (ratioP PH BT) = 1 := ratio_p_const PH
  have hM0 : constantCoeff (ratioM PH BT) = 1 := ratio_m_const PH BT
  have agP := low_ratio_eq_one hP0 hgP
  have agM := low_ratio_eq_one hM0 hgM
  have hWt₀ : AgreeBelow p
      (wOf jtSeries (unitU m T jtSeries) (unitU m (antiT T) jtSeries))
      (wOf jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) := S.weightLow
  rw [wOf, wOf, ← mul_assoc, ← mul_assoc] at hWt₀
  have hWt : AgreeBelow p (bW m T) (bW m L) := hWt₀
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  obtain ⟨_, _, _, hT, h0T, hLastT, _, _⟩ := castBoardPair (trialProf ω r' M a D) S.span_eq
  obtain ⟨hT', h0T', _⟩ := board_antiT hT h0T hLastT
  have hV : constantCoeff (unitU m T jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]; exact one_ne_zero
  have hV' : constantCoeff (unitU m (antiT T) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT'.row_eq_zero 0 h0T')]; exact one_ne_zero
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hB : B = projOpOf (antiT Z) jtSeries (unitU m (antiT L) jtSeries) :=
    local_projOpOf_adj hH hU hU' Z
  have hcapA : InitialCap (pB m L 0 w) A := hAp
  have hcapB : InitialCap (pB m (antiT L) 0 w)
      (projOpOf (antiT Z) jtSeries (unitU m (antiT L) jtSeries)) := by
    rw [← hB]
    exact hAm
  have hindex : M - 1 < M := by omega
  have hindex' : 1 ≤ M - 1 := by omega
  have hrows := S.noLater (M - 1) hindex
  have hdev := S.headDev (M - 1) hindex' hindex
  have hNativeP (v : Fin (w + 1) → LambdaField) (hv : rhoRow w (bW m L) ⬝ᵥ v = 0) :=
    trial_first_kernel_action (m := m) (p := p) (w := w) (M := M) (L := L) (T := T)
      hm hM hw hU hU' hV hV' hWt hrows.2 hdev.2 S.initialM Z hcapB v hv
  have hNativeM (v : Fin (w + 1) → LambdaField)
      (hv : rhoRow w (bW m (antiT L)) ⬝ᵥ v = 0) :=
    (trial_first_kernel_action_turn (m := m) (p := p) (w := w) (M := M) (L := L) (T := T)
      hm hM hw hU hU' hV hV' hWt hrows.1 hdev.1 S.initialP Z hcapA v hv).trans
      (congrArg (· *ᵥ v) hB.symm)
  change (∀ b l, LargeComp PH p w b l → b ≤ 1 → 1 ≤ b + l →
      GriddedBelow p (l * p + w + 1) (ratioM PH BT) → FirstReadDriver L p M A) ∧
    (∀ b l, LargeComp PH.rotate p w b l → b ≤ 1 → 1 ≤ b + l →
      GriddedBelow p (l * p + w + 1) (ratioP PH BT) → FirstReadDriver (antiT L) p M B)
  constructor
  · intro b l hL hb _ hg
    have e : b = 1 := by have := hL.pos; omega
    subst b
    have hend := largeComp_end_lt (show 0 < p by omega) hm hL
    have hbound := Nat.mul_le_mul_right p (show 1 + l ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hbound
    have hcut := hcutH_of_largeComp PH p w 1 l hL
    exact FirstReadDriver.covered (LT := T) (large := LargeComp PH p w)
      (R := ratioP PH BT) (R' := ratioM PH BT) (l := l)
      S.returnP S.stripP hL (by omega) (by simpa only [one_mul] using hcut.1) agP hM0 hg hNativeP
  · intro b l hL hb _ hg
    have e : b = 1 := by have := hL.pos; omega
    subst b
    have hmR : Prof.span PH.rotate = M * p + w := (Domino.span_rotate_eq PH).trans hm
    have hend := largeComp_end_lt (show 0 < p by omega) hmR hL
    have hbound := Nat.mul_le_mul_right p (show 1 + l ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hbound
    have hcut := hcutH_of_largeComp PH.rotate p w 1 l hL
    have hPRM : PrivateReturn jtSeries
        (unitU m (antiT L) jtSeries) (unitU m (antiT T) jtSeries)
        (unitU m (antiT (antiT L)) jtSeries) (unitU m (antiT (antiT T)) jtSeries)
        (ratioM PH BT) (ratioP PH BT) (antiT L) (antiT T) p w (LargeComp PH.rotate p w) :=
      S.returnM
    have hSM : StripBounds (projOp m (antiT T) jtSeries)
        (kOp (antiT T) (unitU m (antiT T) jtSeries) (unitU m (antiT (antiT T)) jtSeries))
        p w M := S.stripM
    have hNM (v : Fin (w + 1) → LambdaField) (hv : rhoRow w (bW m (antiT L)) ⬝ᵥ v = 0) :
        blk (kOp (antiT T) (unitU m (antiT T) jtSeries) (unitU m (antiT (antiT T)) jtSeries))
          p p (w + 1) *ᵥ coeffVec w (bSeries (bW m (antiT L)) w v) = B *ᵥ v := by
      rw [show unitU m (antiT (antiT T)) jtSeries = unitU m T jtSeries by rw [antiT_antiT]]
      exact hNativeM v hv
    have hcutM : IsCut (antiT L) p :=
      (isCut_antiT_iff_rotate PH).mpr (by simpa only [one_mul] using hcut.1)
    exact FirstReadDriver.covered (LT := antiT T) (large := LargeComp PH.rotate p w)
      (R := ratioM PH BT) (R' := ratioP PH BT) (l := l) hPRM hSM hL (by omega) hcutM
      agM hP0 hg hNM

/-- A first covered whole is shorter than a greatest head that is still free in this read. -/
theorem first_whole_short_of_free_greatest {r p w l t : ℕ} {PH : Profile (r + 1)}
    (hL : LargeComp PH p w 1 l) (ht : 1 ≤ t) (hle : l ≤ t)
    (hfree : IsFreeForward PH p w t) : l < t := by
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact hfree ⟨1, l, hL, ht, by omega⟩

end SkewRestorationClock.Grid
