/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGreatestCovered.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkAll
import SkewRestorationClock.Grid.TwoMarkRunGeometry
import SkewRestorationClock.Grid.LastHeadRows
import SkewRestorationClock.Grid.TrialBoardDev
import SkewRestorationClock.Grid.CoveredFromTrial
import SkewRestorationClock.Grid.FreeActionTurnedComp
import SkewRestorationClock.Grid.FreeActionPairedAuto
import SkewRestorationClock.Compensation.Comp2PairZeroCases

/-!
# The greatest head covered in at least one read

Second sentence of `lem:free-action`. The selected trial supplies the positive rows in the covered
read by the one-sided projection formula on the whole covering interval. Subtracting in the paired
sum gives the positive rows in the other read, where the action on `R₀` identifies a free head as
native. Its ratio then extends across that free head, without a product comparison at the terminal.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

/-- A fully gridded one-sided ratio transfers the positive rows from the trial at any head of
its interval, including both endpoints. -/
private theorem headDev_of_coveredBlock_at {m p w M a l j : ℕ}
    {L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {R : LambdaField⟦X⟧}
    (hcb : CoveredBlock (projOp m L jtSeries) (projOp m LT jtSeries) R⁻¹ R p a l w M)
    (hR0 : constantCoeff R = 1) (hR : GriddedBelow p (l * p + w + 1) R)
    (ha : a ≤ j) (hj : j ≤ a + l)
    (hstart : Cell.headDev L p w a = 0)
    (hTstart : Cell.headDev LT p w a = 0) (hTj : Cell.headDev LT p w j = 0) :
    Cell.headDev L p w j = 0 := by
  have hRi := hR.inv hcb.hp.ne' (by rw [hR0]; exact one_ne_zero)
  have hRc : PowerSeries.coeff 0 R = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hR0]
  have hRic : PowerSeries.coeff 0 R⁻¹ = 1 := by
    simp [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hR0]
  have rows (k : ℕ) (hk : k ≤ l) (i c : Fin (w + 1)) (hi : i ≠ 0) :
      Operators.blk (projOp m L jtSeries) ((a + k) * p) ((a + k) * p) (w + 1) i c =
        Operators.blk (projOp m LT jtSeries) ((a + k) * p) ((a + k) * p) (w + 1) i c := by
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h := rows_eq_of_coveredBlock hcb hRic hRc hRi hR hk (by omega : 1 ≤ (i : ℕ))
      (by have := i.2; omega : (i : ℕ) ≤ w) (by have := c.2; omega : (c : ℕ) ≤ w)
    rw [blk_entry, blk_entry, Nat.add_mul]
    simpa only [Nat.add_assoc] using h
  rw [headDev_zero_iff_rows] at hstart hTstart hTj ⊢
  intro i hi c
  have e := rows (j - a) (by omega) i c hi
  rw [Nat.add_sub_of_le ha] at e
  have e₀ := rows 0 (Nat.zero_le _) i c hi
  rw [Nat.add_zero] at e₀
  have d := hstart i hi c
  have dT := hTstart i hi c
  have dj := hTj i hi c
  rw [Matrix.sub_apply, sub_eq_zero] at d dT dj ⊢
  rw [e, dj, ← dT, ← e₀, d]

/-- The first head of a forward component has the initial positive rows. -/
private theorem headDev_forward_of_comp {n p w a y : ℕ} (P : Profile n)
    (hpc : IsPosComp (profRows P, profCols P) (a * p) y) (hpy : a * p + p ≤ y)
    (hp : 0 < p) (hw : w < p)
    (cw : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ a * p + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ a * p + c ∈ profRows P)) :
    Cell.headDev (Prof.properPaddedInverse P) p w a = 0 := by
  have hy := rows_lt_span P (posComp_b hpc).1
  have hcuts := cuts_of_posComp P hpc.1 hy.le hpc
  have hcomp := compData_of_posComp P hpc.1 hy.le hpc hcuts.1 hcuts.2
  have h0 := Prof.properPadded_zero_notMem P
  have C (c : ℕ) (hc1 : 1 ≤ c) (hc : c < p) :
      c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔
        a * p + c ∈ posSet (Finset.univ.image (Prof.properCol P)) :=
    (Grid.mem_posSet_properCol P c).trans
      ((hC c hc1 hc).trans (Grid.mem_posSet_properCol P (a * p + c)).symm)
  have I (c : ℕ) (hc : c < p) :
      c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔
        a * p + c ∈ posSet (Finset.univ.image (Prof.properRow P)) :=
    (Grid.mem_posSet_properRow P c).trans
      ((hI c hc).trans (Grid.mem_posSet_properRow P (a * p + c)).symm)
  have hagree := compU_low_eq_pos hcomp (S := y - a * p) (p := p)
    (by change y = a * p + (y - a * p); omega) (by omega) (by omega) cp h0 C I
  have hcut := isCut_compInv_of_board_gen hcomp (p := p) (w := w) (d := w + 1)
    hpy (by omega) (by omega) h0 cw C I
  have rows := start_rows_initial_gen hcomp h0 hw hpy hagree hcut cw C I
    (by change a * p + w < Prof.span P + 1; omega)
  rw [headDev_zero_iff_rows]
  intro i hi c
  rw [Matrix.sub_apply, sub_eq_zero]
  exact rows i hi c

/-- For the selected trial, grid support through the span of a covering interval suffices for
zero row-deleted deviation in that read. The two reads use the same trial board. -/
theorem headDev_of_gridded_covered_trial_K {r p M r' : ℕ} (P : Profile (r + 1))
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p)
    (hM : 2 ≤ M) (hspan : Prof.span P = M * p + ω.width)
    (hwin : WindowsAgree p ω.E P.cells)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r' M a D)
    (hchd : ∀ i, i < r' → ChildData P ω p (D i) (a i))
    (hchildren : ∀ b l, LargeComp P p ω.width b l → ∃ i, i < r' ∧ a i = b ∧ span (D i) = l)
    (cw : IsCut (Prof.properPaddedInverse P) (ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (ω.width + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p ∧ IsCut (antiT (Prof.properPaddedInverse P)) p) :
    (∀ b l j, LargeComp P p ω.width b l → b ≤ j → j ≤ b + l →
      GriddedBelow p (l * p + ω.width + 1) (ratioP P (ω.compose (trialOuter r' M a D))) →
      Cell.headDev (Prof.properPaddedInverse P) p ω.width j = 0) ∧
    (∀ b l j, LargeComp P.rotate p ω.width b l → b ≤ j → j ≤ b + l →
      GriddedBelow p (l * p + ω.width + 1) (ratioM P (ω.compose (trialOuter r' M a D))) →
      Cell.headDev (antiT (Prof.properPaddedInverse P)) p ω.width j = 0) := by
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  have hTconn := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (Nat.succ_pos M)
  have hRs := span_rowOuter (M + 1) (Nat.succ_pos M)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (Nat.succ_pos M)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (Nat.succ_pos M) i hi
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ :=
    lem_strip hω hp hp2 hTconn hR hTs hRs (Nat.lt_succ_self M) hRrow
  obtain ⟨s₀, t₀, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs₀, -, ht₀, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s₀ to ℕ using hs₀
  lift t₀ to ℕ using ht₀
  obtain ⟨s₁, t₁, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases (MarkedInner.isLegal_rotate hω)
  obtain ⟨⟨hs₁, -, ht₁, -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hω) hph'
  lift s₁ to ℕ using hs₁
  lift t₁ to ℕ using ht₁
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcutT, hselT, -, hRw, hPer, -, hRwT,
    hPerT, hDev⟩ := trialBoardDev_of_mate P hω hp hp2 hph hph' hlay hspan hM
      (fun i hi => (hchd i hi).1) hR hRs (Nat.le_succ M) hRrow hlT hlT' sT sT'
  let B := ω.compose (trialOuter r' M a D)
  let L := Prof.properPaddedInverse P
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h0L := Prof.properPadded_zero_notMem P
  have hlastL := Prof.properPadded_last_notMem P
  have hrelP : unitU (Prof.span P) L jtSeries = ratioP P B * unitU (Prof.span P) LT jtSeries := by
    unfold ratioP
    rw [hUe, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe]; exact hUT), mul_one]
  have hrelM : unitU (Prof.span P) (antiT L) jtSeries =
      ratioM P B * unitU (Prof.span P) (antiT LT) jtSeries := by
    unfold ratioM
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe']; exact hUT'), mul_one]
  have hP0 : constantCoeff (ratioP P B) = 1 := ratio_p_const P
  have hM0 : constantCoeff (ratioM P B) = 1 := ratio_m_const P B
  have hspanR : Prof.span P.rotate = M * p + ω.width := (Domino.span_rotate_eq P).trans hspan
  have components (b l : ℕ) (hc : LargeComp P p ω.width b l) :
      ∃ i, i < r' ∧ a i = b ∧ span (D i) = l ∧
        IsCut LT (b * p) ∧ IsCut LT (b * p + (l * p + ω.width + 1)) ∧
        (∀ h : b * p + (l * p + ω.width + 1) ≤ Prof.span P + 1,
          winSel (b * p) (l * p + ω.width) h (Finset.univ.image (Prof.properCol P)) =
            winSel (b * p) (l * p + ω.width) h CT ∧
          winSel (b * p) (l * p + ω.width) h (Finset.univ.image (Prof.properRow P)) =
            winSel (b * p) (l * p + ω.width) h IT) := by
    obtain ⟨i, hi, ha, hD⟩ := hchildren b l hc
    refine ⟨i, hi, ha, hD, ?_⟩
    rw [← ha, ← hD]
    exact ⟨(hcutT i hi).1, (hcutT i hi).2, hselT i hi⟩
  have bounds (b l : ℕ) (hc : LargeComp P p ω.width b l) : b * p + p ≤ (b + l) * p + ω.width := by
    obtain ⟨A, B', _, hs, rfl, rfl⟩ := hc
    omega
  constructor
  · intro b l j hc hb hj hg
    obtain ⟨i, hi, ha, hD, ct₁, ct₂, hsel⟩ := components b l hc
    have hcuts := hcutH_of_largeComp P p ω.width b l hc
    have hend := largeComp_end_lt hp0 hspan hc
    have hg' := hg.inv hp0.ne' (by rw [hP0]; exact one_ne_zero)
    have hcb := coveredBlock_of_trial hL hT h0L h0T hlastL hlastT hp0 (by omega) hspan
      (by omega) hcuts.1 hcuts.2 ct₁ ct₂ hsel hrelP hP0 (hg.mono (by omega))
      (hg'.mono (by omega)) hRw hPer
    obtain ⟨hC, hI, -, -⟩ := component_flags_of_childData P hω hp (hlay.conn i hi) hwin (hchd i hi)
    rw [ha] at hC hI
    have hpc := (hchd i hi).2
    rw [ha, hD] at hpc
    have hb0 := hc.pos
    have hstart := headDev_forward_of_comp P hpc (bounds b l hc) hp0 hw cw.1 cp.1 hC hI
    exact headDev_of_coveredBlock_at hcb hP0 hg hb hj hstart
      (hDev b (by omega) (by omega)).1 (hDev j (by omega) (by omega)).1
  · intro b l j hc hb hj hg
    obtain ⟨hle, hc'⟩ := Strip.largeComp_rotate hspan hc
    let b' := M - b - l
    have hrefl : b' + l + b = M := by dsimp [b']; omega
    have hend := largeComp_end_lt hp0 hspanR hc
    obtain ⟨i, hi, ha, hD, ct₁, ct₂, hsel⟩ := components b' l hc'
    have hcuts := hcutH_of_largeComp P p ω.width b' l hc'
    have hg' := hg.inv hp0.ne' (by rw [hM0]; exact one_ne_zero)
    have hcb := coveredBlock_turned_of_trial hL hT h0L h0T hlastL hlastT hp0 (by omega) hspan
      hrefl (by omega) hcuts.1 hcuts.2 ct₁ ct₂ hsel hrelM hM0 (hg.mono (by omega))
      (hg'.mono (by omega)) hRwT hPerT
    have hflags := component_flags_of_childData P hω hp (hlay.conn i hi) hwin (hchd i hi)
    rw [ha, hD] at hflags
    obtain ⟨hC, hI, hCT, hIT⟩ := hflags
    have hpc := (hchd i hi).2
    rw [ha, hD] at hpc
    have hys := rows_lt_span P (posComp_b hpc).1
    have hy := bounds b' l hc'
    have hmul : M * p = (b' + l) * p + b * p :=
      (congrArg (fun k : ℕ => k * p) hrefl.symm).trans (Nat.add_mul (b' + l) b p)
    have heq : b * p = Prof.span P - ((b' + l) * p + ω.width) := by omega
    have hstart := headDev_turned_of_comp P (by omega) hys.le hpc hy hw heq cw.2 cp.2 hC hI hCT hIT
    have hb0 := hc.pos
    exact headDev_of_coveredBlock_at hcb hM0 hg hb hj hstart
      (hDev b (by omega) (by omega)).2 (hDev j (by omega) (by omega)).2

/-- The action theorem identifies the free greatest head after its positive rows have been found. -/
private theorem freeNative_of_large_span_dev_K {r p w M t : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    {ω : MarkedInner} (hω : ω.IsLegal) (hpω : ω.period = p) (hwω : ω.width = w)
    (hwin : WindowsAgree p ω.E P₂.cells) (hmax : ∃ b, LargeComp P₂ p w b t)
    (hfree : IsFreeForward P₂ p w t) (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w t = 0) :
    FreeNative P₂ ω p M t := by
  obtain ⟨b, A, B, hc, hl, hA, hB⟩ := hmax
  obtain ⟨v, hv⟩ := hch
  have hspan : t * p + w = B - A := by
    rw [hA, hB, Nat.add_mul]
    omega
  exact lem_free_action_native_closed_K hS hχ ⟨v, hv⟩ hper hwid hspD hc hl (Or.inr hspan)
    (fun _ _ h0 hlarge S k hk₁ hk₂ hs =>
      hIH_of_thmPitch hS ⟨hχ, hper⟩ hv hwid h0 hlarge ih S k hk₁ hk₂ hs)
    ω hω hpω hwω hwin (fun a l hL ⟨ha, hb⟩ => hfree ⟨a, l, hL, ha, hb⟩) hdev

/-- `lem:free-action` at the greatest head, when it is covered in either read. This form takes
the already selected true trial, retaining the same ratios for later comparisons. -/
theorem lem_free_action_gridded_of_covered_layout_K {r p w M t r' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    {ω : MarkedInner} (hω : ω.IsLegal) (hpω : ω.period = p) (hwω : ω.width = w)
    (hwin : WindowsAgree p ω.E P₂.cells) (ht : 1 ≤ t)
    (hmax : ∃ b, LargeComp P₂ p w b t) (hgreatest : ∀ b l, LargeComp P₂ p w b l → l ≤ t)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r' M a D)
    (hchd : ∀ i, i < r' → ChildData P₂ ω p (D i) (a i))
    (hchildren : ∀ b l, LargeComp P₂ p w b l → ∃ i, i < r' ∧ a i = b ∧ span (D i) = l)
    (hgP : GriddedBelow p (t * p + 1) (ratioP P₂ (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p (t * p + 1) (ratioM P₂ (ω.compose (trialOuter r' M a D))))
    (hextP : ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ω.compose (trialOuter r' M a D))))
    (hextM : ExtendsThrough p w (LargeComp P₂.rotate p w) (ratioM P₂ (ω.compose (trialOuter r' M a D))))
    (hcovered : (∃ b l, LargeComp P₂ p w b l ∧ b ≤ t ∧ t ≤ b + l) ∨
      ∃ b l, LargeComp P₂.rotate p w b l ∧ b ≤ t ∧ t ≤ b + l) :
    GriddedBelow p (t * p + w + 1) (ratioP P₂ (ω.compose (trialOuter r' M a D))) ∧
      GriddedBelow p (t * p + w + 1) (ratioM P₂ (ω.compose (trialOuter r' M a D))) := by
  classical
  subst hwω
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hw
  rw [hspD] at hM
  rw [hspD, hwid] at hspanF
  have hm := span_eq_of_schur_eq' P₂ P₁ hS.symm
  have hs₁ : Prof.span P₁ = M * p + ω.width := (Prof.span_cells (P := P₁)).symm.trans hspanF
  have hs₂ := hm.trans hs₁
  have hp0 : 0 < p := by omega
  have hM0 : 0 < Prof.span P₁ := by
    have : 0 < M * p := Nat.mul_pos (by omega) hp0
    omega
  have htM : t < M := by
    obtain ⟨b, hb⟩ := hmax
    have := largeComp_end_lt hp0 hs₂ hb
    omega
  have hsrc := source_headDev_zero hχ hper hch ht (by rw [hspD]; exact htM)
  rw [hwid] at hsrc
  have hsum₀ := pairedSumAt_of_profiles hS hm hM0 p ω.width 0
  have hsumt := pairedSumAt_of_profiles hS hm hM0 p ω.width t
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨cw, cp, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') hS hχ hch hper hwid hp2
    (by omega) hw (by rw [← hM']; exact hspanF)
  obtain ⟨hrowsP, hrowsM⟩ := headDev_of_gridded_covered_trial_K P₂ hω hpω hp2 hM hs₂ hwin
    hlay hchd hchildren cw cp
  have gP : (∃ b l, LargeComp P₂ p ω.width b l ∧ b ≤ t ∧ t ≤ b + l) →
      GriddedBelow p (t * p + ω.width + 1) (ratioP P₂ (ω.compose (trialOuter r' M a D))) :=
    fun hc => gridded_through_of_covered_exists hextP (fun _ _ h => h.pos) hc hgP
  have gM : (∃ b l, LargeComp P₂.rotate p ω.width b l ∧ b ≤ t ∧ t ≤ b + l) →
      GriddedBelow p (t * p + ω.width + 1) (ratioM P₂ (ω.compose (trialOuter r' M a D))) :=
    fun hc => gridded_through_of_covered_exists hextM (fun _ _ h => h.pos) hc hgM
  have hT := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  rcases hcovered with hcovP | hcovM
  · refine ⟨gP hcovP, ?_⟩
    by_cases hcovM : ∃ b l, LargeComp P₂.rotate p ω.width b l ∧ b ≤ t ∧ t ≤ b + l
    · exact gM hcovM
    obtain ⟨b, l, hb, hbt, htb⟩ := hcovP
    have hlp := Nat.mul_le_mul_right p (hgreatest b l hb)
    have hdP := hrowsP b l t hb hbt htb ((gP ⟨b, l, hb, hbt, htb⟩).mono (by omega))
    have hdM := headDev_turned_zero_of_pairedSum hsum₀ hsumt hsrc.1 hsrc.2 hdP
    have hdR : Cell.headDev (Prof.properPaddedInverse P₂.rotate) p ω.width t = 0 :=
      (headDev_rotate P₂ p ω.width t).trans hdM
    have hωR := MarkedInner.isLegal_rotate hω
    have hpR := (MarkedInner.period_rotate ω).trans hpω
    have hwR := MarkedInner.width_rotate ω
    have hwinR : WindowsAgree p ω.rotate.E P₂.rotate.cells := by
      have h := windowsAgree_rotate hω.1.1 P₂.isConnectedSkew_cells hwin
      obtain ⟨u, hu⟩ := rotate_mate_cells P₂ (H := P₂.cells) (v := 0) (by rw [translate_zero])
      have h' := windowsAgree_translate_right (isConnectedSkew_rotate P₂.isConnectedSkew_cells).2.1 (-u) h
      rwa [hu, translate_translate_eq, neg_add_cancel, translate_zero] at h'
    have hnat := freeNative_of_large_span_dev_K (P₁ := P₁) (P₂ := P₂.rotate)
      (by rw [Profile.schur_rotate]; exact hS) hχ hch hper hwid hspD ih hωR hpR hwR hwinR
      ((exists_largeComp_rotate_iff hs₂).mpr hmax) hcovM hdR
    have hfr := extends_of_freeNative hωR hpR hp2 (isConnectedSkew_rotate hT)
      (by rw [span_rotate]; exact hTs) hnat
    rw [MarkedInner.rotate_compose hT.2.1 ω,
      ratioM_eq_ratioP_rotate P₂ (hω.isConnectedSkew_compose hT), hwR] at hfr
    exact gridded_through_of_free hfr ⟨rfl, rfl⟩ (by omega) hgM
  · refine ⟨?_, gM hcovM⟩
    by_cases hcovP : ∃ b l, LargeComp P₂ p ω.width b l ∧ b ≤ t ∧ t ≤ b + l
    · exact gP hcovP
    obtain ⟨b, l, hb, hbt, htb⟩ := hcovM
    obtain ⟨-, hb'⟩ := Strip.largeComp_rotate hs₂ hb
    have hlp := Nat.mul_le_mul_right p (hgreatest _ _ hb')
    have hdM := hrowsM b l t hb hbt htb ((gM ⟨b, l, hb, hbt, htb⟩).mono (by omega))
    have hdP := headDev_zero_of_pairedSum hsum₀ hsumt hsrc.1 hsrc.2 hdM
    have hnat := freeNative_of_large_span_dev_K hS hχ hch hper hwid hspD ih hω hpω rfl hwin
      hmax hcovP hdP
    exact gridded_through_of_free (extends_of_freeNative hω hpω hp2 hT hTs hnat)
      ⟨rfl, rfl⟩ (by omega) hgP

/-- A selected calibrated trial has both ratios gridded through `t * p + w` if the greatest head
is covered in either read. -/
theorem lem_free_action_gridded_covered_K {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    {ω : MarkedInner} (hω : ω.IsLegal) (hpω : ω.period = p) (hwω : ω.width = w)
    (hwin : WindowsAgree p ω.E P₂.cells) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ b, LargeComp P₂ p w b t) ∧
      (∀ b l, LargeComp P₂ p w b l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram), TrialLayout r' M a D ∧
        (((∃ b l, LargeComp P₂ p w b l ∧ b ≤ t ∧ t ≤ b + l) ∨
            ∃ b l, LargeComp P₂.rotate p w b l ∧ b ≤ t ∧ t ≤ b + l) →
          GriddedBelow p (t * p + w + 1) (ratioP P₂ (ω.compose (trialOuter r' M a D))) ∧
            GriddedBelow p (t * p + w + 1) (ratioM P₂ (ω.compose (trialOuter r' M a D)))) := by
  obtain ⟨v, hv⟩ := hch
  have hKspan : span ω.E = p + w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hpω, hwω] at h
    exact_mod_cast h
  obtain ⟨t, ht, hmax, hgreatest, r', a, D, hlay, hchd, hchildren, hgP, hgM, hextP, hextM⟩ :=
    calibration_layout_nofree hS hχ ⟨v, hv⟩ hper hwid hspD hlarge
      (fun _ _ h0 hl S k hk₁ hk₂ hs =>
        hIH_of_thmPitch hS ⟨hχ, hper⟩ hv hwid h0 hl ih S k hk₁ hk₂ hs)
      hω hpω hKspan hwin
  exact ⟨t, ht, hmax, hgreatest, r', a, D, hlay,
    lem_free_action_gridded_of_covered_layout_K hS hχ ⟨v, hv⟩ hper hwid hspD ih hω hpω hwω hwin
      ht hmax hgreatest hlay hchd hchildren hgP hgM hextP hextM⟩

end SkewRestorationClock.Grid
