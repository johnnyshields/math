/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkEnterEdge
import SkewRestorationClock.Compensation.TwoMarkEnterTrial
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial
import SkewRestorationClock.Compensation.TwoMarkRunFullMotion
import SkewRestorationClock.Grid.TwoMarkRunGeometry
import SkewRestorationClock.Probes.CompositeLow
import SkewRestorationClock.Cell.FreeStopTurn

/-!
# Chart inputs for the entering edge

A covered predecessor of a free head is the closing head of its actual large component. Its
whole-interval private return and the already extended ratios determine the entering lift.
The first-driver `Zmat` equation gives the same projection observation on the first head.
-/

namespace SkewRestorationClock.Compensation

open Matrix PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewRestorationClock.Domino SkewGluing
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Probes

/-- A compensated lift at `s` has no earlier output and acts there by the indicated head. -/
def EnterLiftRead {m w : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (W : LambdaField⟦X⟧) (s : ℕ) (hs : s + (w + 1) ≤ m + 1)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  ∀ x : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w x = 0 →
    let ξ := X ^ s * bSeries W w (coeffVec w x) * W⁻¹
    (∀ k (hk : k < m + 1), k < s → (P *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) => (P *ᵥ coeffVec m ξ) (winEmb s w hs q)) = A *ᵥ coeffVec w x

/-- A `Zmat` observation records the whole head in column zero. A before-cut supplies the
vanishing part of the lift observation. -/
theorem enter_lift_read_of_zmat {m w s : ℕ} (hs : s + (w + 1) ≤ m + 1)
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hcut : CutAt P s)
    {W : LambdaField⟦X⟧} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hObs : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 →
      Zmat P (bSeries W w v * W⁻¹) s (w + 1) = mulMat w (ofVec w (A *ᵥ v))) :
    EnterLiftRead P W s hs A := by
  intro x hx ξ
  constructor
  · intro k hk hks
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : s ≤ (l : ℕ)
    · rw [hcut ⟨k, hk⟩ l hks hl, zero_mul]
    · change P ⟨k, hk⟩ l * coeff (l : ℕ) (X ^ s * bSeries W w (coeffVec w x) * W⁻¹) = 0
      rw [mul_assoc, coeff_X_pow_mul', if_neg hl, mul_zero]
  · funext q
    have h := congrFun (congrFun (hObs (coeffVec w x) hx) q) (0 : Fin (w + 1))
    simp only [Zmat, Matrix.of_apply, mulMat_apply, Fin.val_zero, zero_le, ite_true, Nat.sub_zero,
      coeff_ofVec_fin] at h
    have hq : s + (q : ℕ) < m + 1 := by have := q.2; omega
    rw [Nat.add_comm (q : ℕ) s, drive, coeff_ofVec_of_lt _ hq] at h
    simpa only [winEmb, ξ, mul_assoc] using h

/-- The run's full-driver hypothesis gives the two mate first-head evaluations required at
entry, with their earlier coefficients zero by the cuts before `J₁`. -/
theorem entering_first_reads_of_full_driver {m w p : ℕ} (hwin : p + (w + 1) ≤ m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hdriver : FullDriverAgrees LF LH p A B)
    (hcut : IsCut LH p ∧ IsCut (antiT LH) p) :
    EnterLiftRead (projOp m LH jtSeries) (bW m LH) p hwin A ∧
      EnterLiftRead (projOp m (antiT LH) jtSeries) (bW m LH) p hwin B := by
  obtain ⟨_, _, _, _, h⟩ := hdriver
  exact ⟨enter_lift_read_of_zmat hwin (cutAt_projOp_of_isCut LH jtSeries hcut.1)
    (fun v hv => (h v hv).2.2.1),
    enter_lift_read_of_zmat hwin (cutAt_projOp_of_isCut (antiT LH) jtSeries hcut.2)
      (fun v hv => (h v hv).2.2.2)⟩

/-- The covered predecessor in the actual profile: its large interval ends at `i - 1`,
its two endpoint cuts come from `LargeComp`, and the equality of whole kernels comes from the
private return. Restrict the already gridded ratios to that component's span. -/
theorem entering_covered_predecessor {r m p w M i a l t : ℕ} {PH : Profile (r + 1)}
    (hspan : Prof.span PH = m) (hm : m = M * p + w)
    (hp : 0 < p) (hwp : w < p) (hi : 2 ≤ i) (hiM : i < M)
    (hfree : IsFreeForward PH p w i) (hL : LargeComp PH p w a l)
    (hcov : a ≤ i - 1 ∧ i - 1 ≤ a + l) (hlt : l ≤ t)
    {LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CT IT : Finset (Fin (m + 1))}
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT) (h0T : (0 : Fin (m + 1)) ∉ CT)
    (hlastT : Fin.last m ∉ IT)
    (hcutT : IsCut LT (i * p) ∧ IsCut LT (i * p + (w + 1)))
    (hStrip : StripBounds (projOp m LT jtSeries)
      (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w M)
    (hRows : StripRows (projOp m (antiT LT) jtSeries) p M)
    (hPer : StripPeriodicFrom (projOp m (antiT LT) jtSeries) p M p)
    {R R' : LambdaField⟦X⟧} (hR0 : constantCoeff R = 1) (hR'0 : constantCoeff R' = 1)
    (hR : GriddedBelow p (t * p + w + 1) R) (hR' : GriddedBelow p (t * p + w + 1) R')
    (hPR : PrivateReturn jtSeries (unitU m (castBoard PH hspan) jtSeries) (unitU m LT jtSeries)
      (unitU m (antiT (castBoard PH hspan)) jtSeries) (unitU m (antiT LT) jtSeries) R R'
      (castBoard PH hspan) LT p w (LargeComp PH p w))
    (hW : ∀ n ≤ w, coeff n (bW m LT) = coeff n (bW m (castBoard PH hspan)))
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hA : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW m (castBoard PH hspan)) ⬝ᵥ v = 0 →
      blk (projOp m LT jtSeries) (i * p) (i * p) (w + 1) *ᵥ v = A *ᵥ v) :
    EnterLiftRead (projOp m (castBoard PH hspan) jtSeries) (bW m (castBoard PH hspan)) ((i - 1) * p)
      (by have := Nat.mul_le_mul_right p (show i - 1 ≤ M by omega); omega) A := by
  have he : a + l = i - 1 := largeComp_end_of_free_succ
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]; exact hfree) hL hcov.1 hcov.2
  have hl : 1 ≤ l := by
    by_contra! h
    have : l = 0 := by omega
    obtain ⟨_, _, _, hpLen, rfl, rfl⟩ := hL
    simp only [this, add_zero] at hpLen
    omega
  have hbound : a + l < M := by omega
  have hlen : l * p + w + 1 ≤ t * p + w + 1 := by
    have := Nat.mul_le_mul_right p hlt
    omega
  have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by
    have h := Nat.mul_le_mul_right p hbound.le
    rw [Nat.add_mul] at h
    omega
  obtain ⟨_, _, _, hH, h0H, hlastH, _, _⟩ := castBoardPair PH hspan
  obtain ⟨hc₁, hc₂⟩ := hcutH_of_largeComp PH p w a l hL
  intro x hx ξ
  have h := mate_nonpivot_head_of_private_end hm hp hwp hl hH h0H hlastH hT h0T hlastT
    (by omega : 1 ≤ i) hiM hbound (n17_cast_cut PH hspan hc₁) (n17_cast_cut PH hspan hc₂)
    hcutT.1 hcutT.2 hStrip hRows hPer hR0 hR'0 (hR.mono hlen) (hR'.mono hlen) hW
    (hPR.kernel a l hL hwin) (x := x) hx
  have hc := hA (coeffVec w x) hx
  dsimp only at h
  rw [hc] at h
  simpa only [ξ, bW, he, winEmb] using h

/-- A cut native predecessor is read on `R₀` independently of its corner. -/
theorem enter_lift_read_of_native {m w s : ℕ} (hs : s + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hcut : IsCut L s ∧ IsCut L (s + (w + 1)))
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hA : ∃ c : LambdaField, blk (projOp m L jtSeries) s s (w + 1) = A + c • E0 w W) :
    EnterLiftRead (projOp m L jtSeries) W s hs A := by
  obtain ⟨_, h⟩ := hA
  intro x hx
  simpa only [winEmb] using mate_nonpivot_head_of_native hs hcut.1 hcut.2 hW hx h

private theorem enter_weight_turn {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    bW m (antiT L) = bW m L := by
  unfold bW
  rw [antiT_antiT]
  ring

/-- The two strip estimates used to evaluate nonpivot lifts in each reading of a trial. -/
structure EnterReferenceStrip {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w M : ℕ) : Prop where
  plain : StripBounds (projOp m L jtSeries)
    (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) p w M
  turned : StripBounds (projOp m (antiT L) jtSeries)
    (kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries)) p w M
  plainPeriod : StripPeriodicFrom (projOp m L jtSeries) p M p
  turnedPeriod : StripPeriodicFrom (projOp m (antiT L) jtSeries) p M p

private theorem enter_strip_bounds_cast {n m p w M : ℕ} (Q : Profile n) (e : Prof.span Q = m)
    (h : StripBounds (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
      (kOp (Prof.properPaddedInverse Q)
        (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
        (unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries)) p w M) :
    StripBounds (projOp m (castBoard Q e) jtSeries)
      (kOp (castBoard Q e) (unitU m (castBoard Q e) jtSeries)
        (unitU m (antiT (castBoard Q e)) jtSeries)) p w M := by
  subst m
  exact h

set_option maxHeartbeats 1200000 in
/-- The strip on an actual charted trial through E. This does not require either the K trial or
a match of fine flags to the mate's children. -/
theorem enter_reference_strip_of_composite {ω : MarkedInner} {p M m : ℕ} {T : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p)
    (hT : IsConnectedSkew T) (hspT : span T = M)
    (hspan : Prof.span (cellProfile (ω.compose T)).2 = m) :
    EnterReferenceStrip (castBoard (cellProfile (ω.compose T)).2 hspan) p ω.width M := by
  let Q := (cellProfile (ω.compose T)).2
  let R := rowOuter (M + 1) (Nat.succ_pos M)
  have hR := rowOuter_connected (M + 1) (Nat.succ_pos M)
  have hspR := span_rowOuter (M + 1) (Nat.succ_pos M)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY R i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (Nat.succ_pos M) i hi
  obtain ⟨l, l', -, hl, hl', hs, hs', -, -, hb, -, ⟨s, t, hph, -, -⟩⟩ :=
    lem_strip hω hp hp2 hT hR hspT hspR (Nat.lt_succ_self M) hRrow
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr := (MarkedInner.period_rotate ω).trans hp
  obtain ⟨s₀, t₀, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs₀, -, ht₀, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨sr, rfl⟩ := Int.eq_ofNat_of_zero_le hs₀
  obtain ⟨tr, rfl⟩ := Int.eq_ofNat_of_zero_le ht₀
  have hsr : ∀ k < M * p, coeff k (diagU (ω.rotate.compose (rotate T))) =
      coeff k (diagU (ω.rotate.compose (rotate R)) * gridExpand p l') := by
    intro k hk
    rw [Probes.diagU_rotate_compose_gen hω hT, Probes.diagU_rotate_compose_gen hω hR]
    exact hs' k hk
  have hperiod := compositeStrip_full hω hp hp2 hph hph' hT hR hspT hspR
    (Nat.le_succ M) hRrow hl hl' hs hsr
  have hTr := isConnectedSkew_rotate hT
  have hspTr : span (rotate T) = M := by rwa [span_rotate]
  obtain ⟨_, _, _, -, -, -, -, -, -, hbRot, -, -⟩ :=
    lem_strip hωr hpr hp2 hTr hR hspTr hspR (Nat.lt_succ_self M) hRrow
  simp only [bdL, kPlus] at hbRot
  rw [MarkedInner.rotate_compose hT.2.1 ω, cellProfile_rotate (hω.isConnectedSkew_compose hT),
    MarkedInner.width_rotate] at hbRot
  have hmRot : Prof.span Q.rotate = m := (Domino.span_rotate_eq Q).trans hspan
  have hbTurn := enter_strip_bounds_cast Q.rotate hmRot hbRot
  rw [← antiT_castBoard_rotate Q hspan hmRot, antiT_antiT] at hbTurn
  have hperiod_cast : ∀ (m' : ℕ) (e : Prof.span Q = m'),
      StripPeriodicFrom (projOp m' (castBoard Q e) jtSeries) p M p ∧
      StripPeriodicFrom (projOp m' (antiT (castBoard Q e)) jtSeries) p M p := by
    intro m' e
    subst m'
    exact ⟨hperiod.1.2.mono (by omega), hperiod.2.2.mono (by omega)⟩
  exact ⟨enter_strip_bounds_cast Q hspan hb, hbTurn, (hperiod_cast m hspan).1,
    (hperiod_cast m hspan).2⟩

set_option maxHeartbeats 800000 in
/-- For a chart source and its Schur mate, the source-mark trial supplies all four reference
observations by the strip comparison. The mate first-head observations come from the full
driver; its predecessor observations concern the K layout, and are supplied separately in the
native or covered case. -/
theorem entering_edge_of_chart_reads {r p w M i : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hwidth : χ.ω.width = w)
    (hspD : span χ.D = M) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hm : Prof.span PF = M * p + w)
    (hi : 2 ≤ i) (hiM : i < M)
    {T : Diagram} (hT : IsConnectedSkew T) (hspT : span T = M)
    (hspanZ : Prof.span (cellProfile (χ.ω.compose T)).2 = Prof.span PF) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let LZ := castBoard (cellProfile (χ.ω.compose T)).2 hspanZ
    let W := bW m LH
    let A' := blk (projOp m LZ jtSeries) (i * p) (i * p) (w + 1)
    let B' := blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1)
    ∀ (S : HeadSplit w W M)
      {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
      {C_A I_A : Finset (Fin (w + 1))},
      IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A →
      S.A = projOpOf L_A jtSeries (unitU m LH jtSeries) →
      S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) →
      S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1) →
      (S.lamP i = 0 ∧ S.lamM i = 0) →
      (IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1)) →
      (IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
        IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1))) →
      (IsCut LZ (w + 1) ∧ IsCut (antiT LZ) (w + 1)) →
      (IsCut LZ (i * p) ∧ IsCut LZ (i * p + (w + 1)) ∧
        IsCut (antiT LZ) ((M - i) * p) ∧ IsCut (antiT LZ) ((M - i) * p + (w + 1)) ∧
        IsCut (antiT LZ) (i * p) ∧ IsCut (antiT LZ) (i * p + (w + 1))) →
      blk (projOp m (antiT LZ) jtSeries) ((M - i) * p) ((M - i) * p) (w + 1) = B' →
      (blk (projOp m LH jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
        blk (projOp m LZ jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1)) →
      InitialCap (blk (projOp m LH jtSeries) 0 0 (w + 1)) S.A →
      InitialCap (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) S.B →
      InitialCap (blk (projOp m LZ jtSeries) 0 0 (w + 1)) A' →
      InitialCap (blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1)) B' →
      EnterLiftRead (projOp m LH jtSeries) W ((i - 1) * p)
        (by have := Nat.mul_le_mul_right p (show i - 1 ≤ M by omega); omega) S.A →
      EnterLiftRead (projOp m (antiT LH) jtSeries) W ((i - 1) * p)
        (by have := Nat.mul_le_mul_right p (show i - 1 ≤ M by omega); omega) S.B →
      FullDriverAgrees (Prof.properPaddedInverse PF) LH p S.A S.B →
      (IsCut LH p ∧ IsCut (antiT LH) p) →
      (IsCut LZ p ∧ IsCut (antiT LZ) p) →
      (IsCut LZ ((i - 1) * p + (w + 1)) ∧ IsCut (antiT LZ) ((i - 1) * p + (w + 1))) →
      EnteringEdgeEntrance S i := by
  intro m LH LZ W A' B' S L_A C_A I_A hLA hSA hBp hBm hlam hcutH0 hcutHi hcutZ0 hcutZi hZsym
    hsum hCapA hCapB hCapA' hCapB' hPreH hPreHm hdriver hcutH1 hcutZ1 hcutZpre
  obtain ⟨_, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch
  rw [hwidth] at hwp
  have hp : 0 < p := by omega
  have hstrip : EnterReferenceStrip LZ p w M := by
    rw [← hwidth]
    exact enter_reference_strip_of_composite hχ.1.2.2.2 hχ.2 hp2 hT hspT hspanZ
  obtain ⟨hStripP, hStripM, hPerP, hPerM⟩ := hstrip
  have hRowP : StripRows (projOp m LZ jtSeries) p M := hStripP.rowP
  have hRowM : StripRows (projOp m (antiT LZ) jtSeries) p M := hStripM.rowP
  have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH hspan
  obtain ⟨_, _, _, hH, h0H, hlastH, _, _⟩ := castBoardPair PH hspan
  obtain ⟨_, _, _, hZ, h0Z, hlastZ, _, _⟩ := castBoardPair (cellProfile (χ.ω.compose T)).2 hspanZ
  obtain ⟨hZm, h0Zm, hlastZm⟩ := board_antiT hZ h0Z hlastZ
  have hpwin : p + (w + 1) ≤ m + 1 := by
    have := Nat.le_mul_of_pos_left p (show 0 < M by omega)
    omega
  obtain ⟨hFirstH, hFirstHm⟩ := entering_first_reads_of_full_driver hpwin hdriver hcutH1
  have hF : χ.IsChartOf PF.cells := hch
  have hFu : PF.cells = translate (0 : ℤ × ℤ) PF.cells := translate_zero.symm
  obtain ⟨hLow, hGrid, _⟩ := W_quotient_gridded_of_strip hχ hF hwidth hspD PF PH hFu hS
    hT hspT hspan hspanZ
  have hLowM : ∀ n ≤ w, coeff n (bW m (antiT LZ)) = coeff n W := by
    rw [enter_weight_turn]
    exact hLow
  have hGridM : GriddedBelow p (M * p) (bW m (antiT LZ) * W⁻¹) := by
    rw [enter_weight_turn]
    exact hGrid
  have hAgree (a : ℕ) (b : LambdaField⟦X⟧) (ha : 1 ≤ a) (hb : ∀ n, w ≤ n → coeff n b = 0) :=
    paired_proj_mate_trial_agree_below hχ hF hwidth hspD PF PH hFu hS hT hspT ha hb hspan hspanZ
  have hPreZ x hx := proj_nonpivot_cut_end hm hp hwp hZ h0Z hlastZ
    (j := i - 1) (i := i) (by omega) (by omega) (by omega) hiM
    hcutZpre.1 hcutZi.1 hcutZi.2.1 hStripP hRowM hPerM hW hLow hGrid (x := x) hx
  have hPreZm x hx := proj_nonpivot_cut_end hm hp hwp hZm h0Zm hlastZm
    (j := i - 1) (i := i) (by omega) (by omega) (by omega) hiM
    hcutZpre.2 hcutZi.2.2.2.2.1 hcutZi.2.2.2.2.2
    (by simpa only [antiT_antiT] using hStripM) (by simpa only [antiT_antiT] using hRowP)
    (by simpa only [antiT_antiT] using hPerP) hW hLowM hGridM (x := x) hx
  have hFirstZ u hu := proj_nonpivot_first hm hp hwp hZ h0Z hlastZ (i := i) (by omega) hiM
    hcutZ1.1 hcutZi.1 hcutZi.2.1 hStripP hRowM hPerM hW hLow hGrid (u := u) hu
  have hFirstZm u hu := proj_nonpivot_first hm hp hwp hZm h0Zm hlastZm (i := i) (by omega) hiM
    hcutZ1.2 hcutZi.2.2.2.2.1 hcutZi.2.2.2.2.2
    (by simpa only [antiT_antiT] using hStripM) (by simpa only [antiT_antiT] using hRowP)
    (by simpa only [antiT_antiT] using hPerP) hW hLowM hGridM (u := u) hu
  exact enteringEdgeEntrance_of_two_mark_boards hm hp hwp hi hiM hH h0H hlastH hZ h0Z hlastZ
    S hLA hSA hBp hBm hlam hcutH0 hcutHi hcutZ0 hcutZi hZsym hLow hsum hCapA hCapB hCapA' hCapB'
    hAgree (by simpa only [EnterLiftRead, winEmb] using hPreH)
    (by simpa only [EnterLiftRead, winEmb] using hPreHm) hPreZ hPreZm
    (by simpa only [EnterLiftRead, winEmb] using hFirstH)
    (by simpa only [EnterLiftRead, winEmb] using hFirstHm) hFirstZ hFirstZm

private theorem enter_weight_eq_wOf {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    bW m L = wOf jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries) := by
  rw [bW, wOf, mul_assoc]

private theorem selected_enter_weight_low {r p M n : ℕ} {PH : Profile (r + 1)}
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (sel : SelectedTrial PH ω p M n a D) {k : ℕ} (hk : k < p) :
    coeff k (bW (Prof.span PH) sel.board) =
      coeff k (bW (Prof.span PH) (Prof.properPaddedInverse PH)) := by
  rw [enter_weight_eq_wOf, enter_weight_eq_wOf]
  exact sel.weightLow k hk

private theorem trial_head_free_of_mate_free {r n p M j : ℕ} {PH : Profile (r + 1)}
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout n M a D) (hp : 0 < p)
    (hchildren : ∀ k < n, ChildData PH ω p (D k) (a k))
    (h : IsFreeForward PH p ω.width j) : TrialHeadFree n a D j := by
  intro k hk hI
  obtain ⟨_, hc⟩ := hchildren k hk
  have hlen : 1 ≤ span (D k) := span_pos_of_connected (hlay.conn k hk)
  have hpLen : p ≤ span (D k) * p := Nat.le_mul_of_pos_left p hlen
  have he : (a k + span (D k)) * p = a k * p + span (D k) * p := Nat.add_mul _ _ _
  exact h ⟨a k, span (D k), ⟨_, _, hc, by omega, rfl, rfl⟩, hI.1, hI.2⟩

/-- The free blocks of the selected K trial and the chosen mate references have the same
action on the mate's nonpivot input space, even for different choices of neutral corner. -/
theorem selected_trial_neutral_action {r p M j n : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p)
    (hm : Prof.span PH = M * p + ω.width) (hlay : TrialLayout n M a D)
    (sel : SelectedTrial PH ω p M n a D) (hj : 2 ≤ j) (hjM : j < M)
    (hf : TrialHeadFree n a D j) (hf' : TrialHeadFree n a D (M - j)) :
    let m := Prof.span PH
    let L := Prof.properPaddedInverse PH
    let T := sel.board
    let W := bW m L
    ∀ (A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField),
      InitialCap (pB m L 0 ω.width) A →
      InitialCap (pB m (antiT L) 0 ω.width) (adj (gram ω.width W) A) →
      ∀ v : Fin (ω.width + 1) → LambdaField, rhoRow ω.width W ⬝ᵥ v = 0 →
        pB m T (j * p) ω.width *ᵥ v = A *ᵥ v ∧
        pB m (antiT T) (j * p) ω.width *ᵥ v = adj (gram ω.width W) A *ᵥ v := by
  intro m L T W A hcapA hcapB v hv
  let AT := pB m T (j * p) ω.width
  let BT := pB m (antiT T) (j * p) ω.width
  obtain ⟨cT, cT', dT, dT', _, _⟩ :=
    (entering_trial_cuts hω hp hp2 hlay sel.span_eq (by omega : 1 ≤ j) hjM hf hf').2.2.2
  have hsym := entering_trial_mirror hω hp hp2 hlay sel.span_eq hj hjM hf hf'
  obtain ⟨hAT, hBT⟩ := entering_trial_caps hω hp hp2 hlay sel.span_eq (by omega : 1 ≤ j) hjM
  have hcutP : InitialCap (pB m L 0 ω.width) AT := by
    have h : pB m L 0 ω.width = pB m T 0 ω.width := sel.initialP
    rw [h]
    exact hAT
  have hcutM : InitialCap (pB m (antiT L) 0 ω.width) BT := by
    have h : pB m (antiT L) 0 ω.width = pB m (antiT T) 0 ω.width := sel.initialM
    rw [h]
    exact hBT
  have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH rfl
  have hwp := width_lt_of_legal hω hp
  have hWt : gram ω.width (bW m T) = gram ω.width W :=
    Operators.gram_congr (fun k hk => selected_enter_weight_low sel (hk.trans_lt hwp))
  obtain ⟨_, _, _, hT, h0T, hlastT, _, _⟩ := castBoardPair (trialProf ω n M a D) sel.span_eq
  obtain ⟨hTm, h0Tm, _⟩ := board_antiT hT h0T hlastT
  have hUT : constantCoeff (unitU m T jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]
    exact one_ne_zero
  have hUT' : constantCoeff (unitU m (antiT T) jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hTm.row_eq_zero 0 h0Tm)]
    exact one_ne_zero
  have hAlign : j * p + (ω.width + 1) + (M - j) * p = m + 1 := by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hjM.le]
    omega
  have hAdj : BT = adj (gram ω.width W) AT := by
    have h := blk_projOp_antiT_adj hAlign (L := T) cT cT' dT dT' hUT hUT'
    exact hsym.symm.trans (h.trans (by rw [hWt]))
  have hcapM' : InitialCap (pB m (antiT L) 0 ω.width) (adj (gram ω.width W) AT) := by
    rwa [← hAdj]
  obtain ⟨⟨c, hc⟩, hact⟩ := twoMark_neutral_congr_E0 hW hcapA hcutP hcapB hcapM'
  refine ⟨hact v hv, ?_⟩
  have hdel : BT - adj (gram ω.width W) A = c • E0 ω.width W := by
    rw [hAdj, ← adj_sub, hc, adj_smul, adj_E0 hW]
  have hz : (BT - adj (gram ω.width W) A) *ᵥ v = 0 := by
    rw [hdel, Matrix.smul_mulVec, E0_mulVec_of_mem W v hv, smul_zero]
  rwa [Matrix.sub_mulVec, sub_eq_zero] at hz

set_option maxHeartbeats 1200000 in
/-- In each read the predecessor of a doubly free head is either native already, or closes
a whole component of the selected trial. Only the free case needs a proof of predecessor
nativeness; the covered case uses the actual interval and the extended ratios. -/
theorem entering_predecessor_reads_of_selected {r p M i t n m : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p)
    (hspan : Prof.span PH = m) (hm : m = M * p + ω.width)
    (hlay : TrialLayout n M a D) (hchildren : ∀ k < n, ChildData PH ω p (D k) (a k))
    (sel : SelectedTrial PH ω p M n a D) (hi : 2 ≤ i) (hiM : i < M)
    (hf : IsDoublyFree PH p ω.width i)
    (hmax : ∀ b l, LargeComp PH p ω.width b l → l ≤ t)
    (hRP : GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter n M a D))))
    (hRM : GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter n M a D)))) :
    let L := castBoard PH hspan
    let W := bW m L
    let s := (i - 1) * p
    let hw : s + (ω.width + 1) ≤ m + 1 :=
      by have := Nat.mul_le_mul_right p (show i - 1 ≤ M by omega); omega
    ∀ A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField,
      let B := adj (gram ω.width W) A
      InitialCap (pB m L 0 ω.width) A → InitialCap (pB m (antiT L) 0 ω.width) B →
      (IsFreeForward PH p ω.width (i - 1) → IsCut L s ∧ IsCut L (s + (ω.width + 1)) ∧
        ∃ c : LambdaField, pB m L s ω.width = A + c • E0 ω.width W) →
      (IsFreeForward PH.rotate p ω.width (i - 1) → IsCut (antiT L) s ∧
        IsCut (antiT L) (s + (ω.width + 1)) ∧
        ∃ c : LambdaField, pB m (antiT L) s ω.width = B + c • E0 ω.width W) →
      EnterLiftRead (projOp m L jtSeries) W s hw A ∧
        EnterLiftRead (projOp m (antiT L) jtSeries) W s hw B := by
  subst m
  intro L W s hw A B hCapA hCapB hNativeP hNativeM
  classical
  let T := sel.board
  let BT := ω.compose (trialOuter n M a D)
  have hp0 : 0 < p := by omega
  have hwp := width_lt_of_legal hω hp
  have hFT := trial_head_free_of_mate_free hlay hp0 hchildren hf.1
  have hFT' := trial_head_free_of_mate_free hlay hp0 hchildren
    ((isFreeForward_rotate_iff hm hiM.le).1 hf.2)
  obtain ⟨cT, cT', _, _, cTm, cTm'⟩ :=
    (entering_trial_cuts hω hp hp2 hlay sel.span_eq (by omega : 1 ≤ i) hiM hFT hFT').2.2.2
  have hActs := selected_trial_neutral_action PH hω hp hp2 hm hlay sel hi hiM hFT hFT'
    A hCapA hCapB
  have hWeight : ∀ k ≤ ω.width, coeff k (bW (Prof.span PH) T) = coeff k W :=
    fun k hk => selected_enter_weight_low sel (hk.trans_lt hwp)
  have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH rfl
  obtain ⟨_, _, _, hT, hT0, hTlast, _, _⟩ := castBoardPair (trialProf ω n M a D) sel.span_eq
  obtain ⟨hTm, hTm0, hTmlast⟩ := board_antiT hT hT0 hTlast
  constructor
  · by_cases hfree : IsFreeForward PH p ω.width (i - 1)
    · obtain ⟨c, c', hN⟩ := hNativeP hfree
      exact enter_lift_read_of_native hw hW ⟨c, c'⟩ hN
    · obtain ⟨b, l, hL, h₁, h₂⟩ : ∃ b l, LargeComp PH p ω.width b l ∧ b ≤ i - 1 ∧ i - 1 ≤ b + l :=
        Classical.not_not.mp hfree
      exact entering_covered_predecessor rfl hm hp0 hwp hi hiM hf.1 hL ⟨h₁, h₂⟩ (hmax b l hL)
        hT hT0 hTlast ⟨cT, cT'⟩ sel.stripP sel.stripM.rowP sel.periodicM
        (ratio_p_const PH) (ratio_m_const PH BT) hRP hRM sel.returnP hWeight
        (fun v hv => (hActs v hv).1)
  · by_cases hfree : IsFreeForward PH.rotate p ω.width (i - 1)
    · obtain ⟨c, c', hN⟩ := hNativeM hfree
      exact enter_lift_read_of_native hw hW ⟨c, c'⟩ hN
    · obtain ⟨b, l, hL, h₁, h₂⟩ :
          ∃ b l, LargeComp PH.rotate p ω.width b l ∧ b ≤ i - 1 ∧ i - 1 ≤ b + l :=
        Classical.not_not.mp hfree
      obtain ⟨a₀, hL₀⟩ := (exists_largeComp_rotate_iff hm).mp ⟨b, hL⟩
      have hrot := Domino.span_rotate_eq PH
      have hLrot : castBoard PH.rotate hrot = antiT L := (antiT_castBoard_rotate PH rfl hrot).symm
      have hWrot : bW (Prof.span PH) (castBoard PH.rotate hrot) = W := by
        rw [hLrot, enter_weight_turn]
      have hWeight' : ∀ k ≤ ω.width,
          coeff k (bW (Prof.span PH) (antiT T)) = coeff k (bW (Prof.span PH) (castBoard PH.rotate hrot)) := by
        rw [enter_weight_turn, hWrot]
        exact hWeight
      let m := Prof.span PH
      let LR := castBoard PH.rotate hrot
      let TR := antiT T
      let R := ratioM PH BT
      let R' := ratioP PH BT
      let returnOn (N : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
        PrivateReturn jtSeries (unitU m N jtSeries) (unitU m TR jtSeries)
          (unitU m (antiT N) jtSeries) (unitU m (antiT TR) jtSeries)
          R R' N TR p ω.width (LargeComp PH.rotate p ω.width)
      have hReturn : returnOn (antiT L) := sel.returnM
      have hPRM : returnOn LR := (congrArg returnOn hLrot).mpr hReturn
      have hSM : StripBounds (projOp m TR jtSeries)
          (kOp TR (unitU m TR jtSeries) (unitU m (antiT TR) jtSeries)) p ω.width M :=
        sel.stripM
      have hRowOpp : StripRows (projOp m (antiT TR) jtSeries) p M := by
        change StripRows (projOp m (antiT (antiT T)) jtSeries) p M
        rw [antiT_antiT]
        exact sel.stripP.rowP
      have hPerOpp : StripPeriodicFrom (projOp m (antiT TR) jtSeries) p M p := by
        change StripPeriodicFrom (projOp m (antiT (antiT T)) jtSeries) p M p
        rw [antiT_antiT]
        exact sel.periodicP
      have hNativeAct (v : Fin (ω.width + 1) → LambdaField)
          (hv : rhoRow ω.width (bW m LR) ⬝ᵥ v = 0) :
          pB m TR (i * p) ω.width *ᵥ v = B *ᵥ v := by
        change rhoRow ω.width (bW m (castBoard PH.rotate hrot)) ⬝ᵥ v = 0 at hv
        rw [hWrot] at hv
        exact (hActs v hv).2
      have hR := entering_covered_predecessor (PH := PH.rotate) (m := m)
        (w := ω.width) (p := p) (M := M) (i := i) (a := b) (l := l) (t := t)
        (LT := TR) (A := B) (R := R) (R' := R')
        hrot hm hp0 hwp hi hiM hf.2 hL ⟨h₁, h₂⟩ (hmax a₀ l hL₀)
        hTm hTm0 hTmlast ⟨cTm, cTm'⟩ hSM hRowOpp hPerOpp
        (ratio_m_const PH BT) (ratio_p_const PH) hRM hRP hPRM hWeight' hNativeAct
      rw [hWrot, hLrot] at hR
      exact hR

set_option maxHeartbeats 1200000 in
/-- The compensated entrance on the literal layout. The K-trial controls the mate's
predecessor; the E-trial on the same coarse layout controls the comparison and all of its
observations. The separately supplied native predecessor state is used only when that read's
predecessor is free. -/
theorem entering_edge_of_selected_layout {r p M i t n : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hwidth : χ.ω.width = ω.width) (hspD : span χ.D = M) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hm : Prof.span PF = M * p + ω.width)
    (hω : ω.IsLegal) (hp : ω.period = p) (hlay : TrialLayout n M a D)
    (hchildren : ∀ k < n, ChildData PH ω p (D k) (a k)) (sel : SelectedTrial PH ω p M n a D)
    (hi : 2 ≤ i) (hiM : i < M) (hf : IsDoublyFree PH p ω.width i)
    (hmax : ∀ b l, LargeComp PH p ω.width b l → l ≤ t)
    (hRP : GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter n M a D))))
    (hRM : GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter n M a D)))) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let W := bW m LH
    let s := (i - 1) * p
    ∀ (S : HeadSplit ω.width W M)
      {L_A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField}
      {C_A I_A : Finset (Fin (ω.width + 1))},
      IsPaddedInverse (mulMat ω.width jtSeries) L_A C_A I_A →
      S.A = projOpOf L_A jtSeries (unitU m LH jtSeries) →
      (S.Bp i = pB m LH (i * p) ω.width ∧ S.Bm i = pB m (antiT LH) (i * p) ω.width) →
      (S.lamP i = 0 ∧ S.lamM i = 0) →
      InitialCap (pB m LH 0 ω.width) S.A → InitialCap (pB m (antiT LH) 0 ω.width) S.B →
      (IsCut LH (ω.width + 1) ∧ IsCut (antiT LH) (ω.width + 1)) →
      (IsCut LH (i * p) ∧ IsCut LH (i * p + (ω.width + 1)) ∧
        IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (ω.width + 1))) →
      (IsCut LH p ∧ IsCut (antiT LH) p) →
      FullDriverAgrees (Prof.properPaddedInverse PF) LH p S.A S.B →
      (IsFreeForward PH p ω.width (i - 1) → IsCut LH s ∧ IsCut LH (s + (ω.width + 1)) ∧
        ∃ c : LambdaField, pB m LH s ω.width = S.A + c • E0 ω.width W) →
      (IsFreeForward PH.rotate p ω.width (i - 1) → IsCut (antiT LH) s ∧
        IsCut (antiT LH) (s + (ω.width + 1)) ∧
        ∃ c : LambdaField, pB m (antiT LH) s ω.width = S.B + c • E0 ω.width W) →
      EnteringEdgeEntrance S i := by
  intro m LH W s S L_A C_A I_A hLA hSA hSplit hlam hCapA hCapB hcutH0 hcutHi hcutH1 hdriver hNP hNM
  obtain ⟨_, -, -, hp2, _⟩ := IsProperLegalOfPitch.span_data hχ hch
  have hp0 : 0 < p := by omega
  let T := trialOuter n M a D
  have hT : IsConnectedSkew T := trialOuter_connected hlay
  have hspT : span T = M := trialOuter_span hlay
  have hE := hχ.1.2.2.2
  have hspanZ : Prof.span (cellProfile (χ.ω.compose T)).2 = m := by
    rw [span_cellProfile (hE.isConnectedSkew_compose hT), span_compose_nat hE hχ.2 hT, hspT, hwidth]
    exact hm.symm
  have hFT := trial_head_free_of_mate_free hlay hp0 hchildren hf.1
  have hFT' := trial_head_free_of_mate_free hlay hp0 hchildren
    ((isFreeForward_rotate_iff (hspan.trans hm) hiM.le).1 hf.2)
  obtain ⟨hcutZ0, hcutZ1, hcutZpre, hcutZi⟩ :=
    entering_trial_cuts hE hχ.2 hp2 hlay hspanZ (by omega : 1 ≤ i) hiM hFT hFT'
  have hZsym := entering_trial_mirror hE hχ.2 hp2 hlay hspanZ hi hiM hFT hFT'
  obtain ⟨hCapZ, hCapZm⟩ := entering_trial_caps hE hχ.2 hp2 hlay hspanZ (by omega : 1 ≤ i) hiM
  rw [hwidth] at hcutZ0 hcutZpre hcutZi hZsym hCapZ hCapZm
  have hsum := entering_trial_initial_sum hχ hch hwidth hspD hS hspan hm hT hspT hspanZ hcutZ0
  obtain ⟨hPreH, hPreHm⟩ := entering_predecessor_reads_of_selected PH hω hp hp2 hspan hm
    hlay hchildren sel hi hiM hf hmax hRP hRM S.A hCapA hCapB hNP hNM
  exact entering_edge_of_chart_reads hχ hch hwidth hspD hS hspan hm hi hiM hT hspT hspanZ
    S hLA hSA hSplit.1 hSplit.2 hlam hcutH0 hcutHi hcutZ0 hcutZi hZsym hsum
    hCapA hCapB hCapZ hCapZm hPreH hPreHm hdriver hcutH1 hcutZ1 hcutZpre

end SkewRestorationClock.Compensation
