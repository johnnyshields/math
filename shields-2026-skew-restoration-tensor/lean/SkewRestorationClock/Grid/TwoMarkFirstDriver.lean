/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkFirstDriver.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkSelectedDriver
import SkewRestorationClock.Grid.TwoMarkTrialPrefixes
import SkewRestorationClock.Compensation.TwoMarkPairCaps
import SkewRestorationClock.Cell.SourceNeutralIncl
import SkewRestorationClock.Cell.FreeStopTurn

/-!
# The first driver in both readings of the mate

Formalizes `eq:connection` in `shields-2026-skew-restoration-clock.tex` (`sec:compensation`).
A free first head uses its tied action. A covered first head uses the same selected trial as the
calibration, with the opposite ratio gridded through the first whole.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation SkewRestorationClock.Cell SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Probes PowerSeries Matrix

private theorem adj_action_of_initial_caps {w : ℕ} {W : LambdaField⟦X⟧}
    {P A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hA : InitialCap P A) (hB : InitialCap P B) (v : Fin (w + 1) → LambdaField)
    (hv : rhoRow w W ⬝ᵥ v = 0) : adj (gram w W) A *ᵥ v = adj (gram w W) B *ᵥ v := by
  obtain ⟨f, hf⟩ := firstRow_diff_of_initialCap hA
  obtain ⟨g, hg⟩ := firstRow_diff_of_initialCap hB
  have h (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
      (c : Fin (w + 1) → LambdaField) (hc : Q - P = Matrix.vecMulVec (e0 w) c) :
      adj (gram w W) Q *ᵥ v = adj (gram w W) P *ᵥ v := by
    have hz := Cell.adj_vecMulVec_e_mulVec W c v hv
    rw [← e0_eq_coeffVec, ← hc, adj_sub, Matrix.sub_mulVec, sub_eq_zero] at hz
    exact hz
  exact (h A f hf).trans (h B g hg).symm

private theorem bW_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    bW m (antiT L) = bW m L := by
  unfold bW
  rw [antiT_antiT]
  ac_rfl

private theorem windowsAgree_rotate_profile {r p : ℕ} {PH : Profile (r + 1)} {ω : MarkedInner}
    (hω : ω.IsLegal) (hwin : WindowsAgree p ω.E PH.cells) :
    WindowsAgree p ω.rotate.E PH.rotate.cells := by
  have h := windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin
  obtain ⟨d, hd⟩ : ∃ d, SkewGluing.rotate PH.cells = translate d PH.rotate.cells :=
    ⟨_, Windows.rotate_cells_eq PH⟩
  have he := Domino.windowsAgree_translate_right
    (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1 (-d) h
  rwa [hd, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at he

set_option maxHeartbeats 1000000 in
-- The reflected board transport uses dependent Fin-indexed row and column sets.
/-- The full first-driver agreement on the chosen calibrated trial, with a separate cutoff
for each whole that starts at the first head. The free action is used only in a free read. -/
theorem full_driver_agrees_of_selected_trial {r p M r' : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hN : Prof.span PF = M * p + χ.ω.width) (hspD : span χ.D = M)
    {ω : MarkedInner} (hω : ω.IsLegal) (hperω : ω.period = p) (hwω : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrial PH ω p M r' a D)
    (hgP : GriddedBelow p p (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p p (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hfirstP : ∀ l, LargeComp PH p ω.width 1 l →
      GriddedBelow p (l * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hfirstM : ∀ l, LargeComp PH.rotate p ω.width 1 l →
      GriddedBelow p (l * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hfreeP : IsFreeForward PH p ω.width 1 →
      IsCut (Prof.properPaddedInverse PH) (p + (ω.width + 1)) ∧ FreeHeadActionTied PH p M 1 ω.width)
    (hfreeM : IsFreeForward PH.rotate p ω.width 1 →
      IsCut (Prof.properPaddedInverse PH.rotate) (p + (ω.width + 1)) ∧
        FreeHeadActionTied PH.rotate p M 1 ω.width)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p ω.width M = slotHead cs s t R C 1 0)
    (hBoth : ∀ x : ℤ, (x = 0 ∨ x = 1) →
      ∃ (Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField)
        (CZ IZ : Finset (Fin (ω.width + 1))), IsPaddedInverse (mulMat ω.width jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C x x)
    {Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField}
    {CZ IZ : Finset (Fin (ω.width + 1))} (hZ : IsPaddedInverse (mulMat ω.width jtSeries) Z CZ IZ)
    (hfZ : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1) :
    let L := castBoard PH hspan
    let A := projOpOf Z jtSeries (unitU (Prof.span PF) L jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) L p A (adj (gram ω.width (bW (Prof.span PF) L)) A) := by
  classical
  let w := ω.width
  let m := Prof.span PF
  let L := castBoard PH hspan
  let W := bW m L
  let A := projOpOf Z jtSeries (unitU m L jtSeries)
  let B := adj (gram w W) A
  change FullDriverAgrees (Prof.properPaddedInverse PF) L p A B
  obtain ⟨-, -, hM2, hp2, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [← hwω] at hw
  have hM : 1 < M := by omega
  have hm : Prof.span PH = M * p + w := hspan.trans (by rwa [← hwω] at hN)
  have hmF : Prof.span PF = M * p + w := hspan.symm.trans hm
  have hpos : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hmF' : span PF.cells = (M' + 1) * p + w := by
    rw [Prof.span_cells (P := PF), ← hM']; exact hmF
  obtain ⟨⟨c0, c0R⟩, ⟨c1, c1R⟩, _, ⟨cM, cMR⟩⟩ := chart_source_end_cuts_of_lt hS hχ hch
    hper hwω.symm hp2 (by omega) hw hmF'
  rw [← hM'] at cM cMR
  have hwin' : p + (w + 1) ≤ Prof.span PH + 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    rw [one_mul] at this
    omega
  have hflags : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p w 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p w M) (IZ.image Fin.val, CZ.image Fin.val) := by
    rw [hI, hT]
    rcases hfZ with hz | hz
    · rw [hz]; exact (neutral_between hb).1
    · rw [hz]; exact (neutral_between hb).2
  have caps (m' : ℕ) (e : Prof.span PH = m') :
      let L' := castBoard PH e
      let A' := projOpOf Z jtSeries (unitU m' L' jtSeries)
      InitialCap (pB m' L' 0 w) A' ∧
        InitialCap (pB m' (antiT L') 0 w) (adj (gram w (bW m' L')) A') := by
    subst m'
    exact paired_initial_caps_of_neutral_flags PH hm.symm hpos c0 c0R hZ hflags
  obtain ⟨hAp, hAm⟩ := caps m hspan
  obtain ⟨hCoveredP, hCoveredM⟩ := selectedTrial_covered_first_drivers PH T hspan hm hM hw
    hgP hgM Z hAp hAm
  have hP : FirstReadDriver L p M A := by
    by_cases hf : IsFreeForward PH p w 1
    · obtain ⟨c2, hact⟩ := hfreeP hf
      obtain ⟨Z0, C0, I0, hZ0, hf0⟩ := hBoth 0 (Or.inl rfl)
      obtain ⟨Z1, C1, I1, hZ1, hf1⟩ := hBoth 1 (Or.inr rfl)
      exact first_read_driver_free_of_tied_action PH hspan hm.symm hpos c0 cM c1 c2 hwin'
        hb hI hT hZ0 hf0 hZ1 hf1 hZ hfZ hact
    · unfold IsFreeForward at hf
      push Not at hf
      obtain ⟨b, l, hL, hb, hl⟩ := hf
      have e : b = 1 := by have := hL.pos; omega
      subst b
      exact hCoveredP 1 l hL hb hl (hfirstP l hL)
  have hK : FirstReadDriver (antiT L) p M B := by
    by_cases hf : IsFreeForward PH.rotate p w 1
    · obtain ⟨c2, hact⟩ := hfreeM hf
      have eR : Prof.span PH.rotate = Prof.span PH := Domino.span_rotate_eq PH
      have hmR : M * p + w = Prof.span PH.rotate := hm.symm.trans eR.symm
      have hspanR : Prof.span PH.rotate = m := eR.trans hspan
      have hLR : antiT L = castBoard PH.rotate hspanR := antiT_castBoard_rotate PH hspan hspanR
      have hc0 := (isCut_antiT_iff_rotate PH).1 c0R
      have hc0R := (isCut_antiT_rotate PH (w + 1)).2 c0
      have hc1 := (isCut_antiT_iff_rotate PH).1 c1R
      have hcM := (isCut_antiT_iff_rotate PH).1 cMR
      have hwinR := windowsAgree_rotate_profile hω hwin
      have hSchurR : PF.schur = PH.rotate.schur := by rw [Profile.schur_rotate]; exact hS
      have hwR : ω.rotate.width = w := (MarkedInner.width_rotate ω).trans rfl
      have hperR : ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate ω).trans hperω
      obtain ⟨cR, sR, tR, Rr, Cr, hbR, hiR, htR, hz0, hz1⟩ := chart_neutral_data_twoMark
        ⟨hχ, hper⟩ hch PF PH.rotate hSchurR 0 (by rw [SkewGluing.translate_zero])
        (MarkedInner.isLegal_rotate hω) hperR hwinR hwω.symm hwR (t := 1) le_rfl (by omega)
      obtain ⟨Y0, CY0, IY0, hY0, hf0⟩ := hz0
      obtain ⟨Y1, CY1, IY1, hY1, hf1⟩ := hz1
      rw [hspD] at htR
      let B' := projOpOf Y0 jtSeries (unitU m (antiT L) jtSeries)
      have hflagsR : BetweenCaps (headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p w 0)
          (headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p w M)
          (IY0.image Fin.val, CY0.image Fin.val) := by
        rw [hiR, htR, hf0]; exact (neutral_between hbR).1
      have pairedR (m' : ℕ) (e : Prof.span PH.rotate = m') :
          let L' := castBoard PH.rotate e
          let A' := projOpOf Y0 jtSeries (unitU m' L' jtSeries)
          InitialCap (pB m' (antiT L') 0 w) (adj (gram w (bW m' L')) A') := by
        subst m'
        exact (paired_initial_caps_of_neutral_flags PH.rotate hmR hpos hc0 hc0R hY0 hflagsR).2
      have hCap' := pairedR m hspanR
      change InitialCap (pB m (antiT (castBoard PH.rotate hspanR)) 0 w)
        (adj (gram w (bW m (castBoard PH.rotate hspanR)))
          (projOpOf Y0 jtSeries (unitU m (castBoard PH.rotate hspanR) jtSeries))) at hCap'
      rw [← hLR, Operators.antiT_antiT, bW_antiT] at hCap'
      have hActionR (m' : ℕ) (e : Prof.span PH.rotate = m') :
          let L' := castBoard PH.rotate e
          ∀ v, rhoRow w (bW m' L') ⬝ᵥ v = 0 →
            (pB m' L' p w - projOpOf Y0 jtSeries (unitU m' L' jtSeries)) *ᵥ v = 0 := by
        subst m'
        simpa only [one_mul, castBoard] using neutral_connection_of_tied_action (j := 1) PH.rotate hmR
          hpos hc0 hcM (by simpa only [one_mul] using hc1) (by simpa only [one_mul] using c2)
          (by rw [eR, one_mul]; exact hwin') hbR hiR htR hY0 hf0 hY1 hf1 hY0 (Or.inl hf0) hact
      have hAct := hActionR m hspanR
      dsimp only at hAct
      rw [← hLR, bW_antiT] at hAct
      have hCut : IsCut (antiT L) (p + (w + 1)) := by
        rw [hLR]
        exact (Compensation.isCut_cast hspanR _ _).2 c2
      refine .free hCut ?_
      intro v hv
      rw [bW_antiT] at hv
      have he := hAct v hv
      rw [Matrix.sub_mulVec, sub_eq_zero] at he ⊢
      have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH hspan
      have e := adj_action_of_initial_caps hCap' hAp v hv
      rw [adj_adj (isUnit_det_gram hW) (gram_symm W) B'] at e
      exact he.trans e
    · unfold IsFreeForward at hf
      push Not at hf
      obtain ⟨b, l, hL, hb, hl⟩ := hf
      have e : b = 1 := by have := hL.pos; omega
      subst b
      exact hCoveredM 1 l hL hb hl (hfirstM l hL)
  exact full_driver_agrees_of_chart hχ hper hch hwω.symm hspD hM hw hmF hspan hP hK

set_option maxHeartbeats 1000000 in
-- The same chart cut and tied action are elaborated on both the original and rotated mate.
/-- Construct the first driver on a chart trial. Before a doubly free greatest head is settled,
each first covered whole is short enough to use the strict calibration prefix. After settlement,
the full prefixes cover every first whole. -/
theorem full_driver_agrees_of_trial_prefixes {r p M t r' : ℕ}
    {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hN : Prof.span PF = M * p + χ.ω.width) (hspD : span χ.D = M)
    (ih : ∀ n < PF.cells.card, ThmPitchAt n)
    {ω : MarkedInner} (hω : ω.IsLegal) (hperω : ω.period = p) (hwω : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p M t r' a D)
    (hreg : IsDoublyFree PH p ω.width t ∨
      GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D))))
    {cs : AttachCase} {s u : ℕ} {R C : Finset ℕ} (hb : IsBase cs s u R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0 = slotHead cs s u R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p ω.width M = slotHead cs s u R C 1 0)
    (hBoth : ∀ x : ℤ, (x = 0 ∨ x = 1) →
      ∃ (Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField)
        (CZ IZ : Finset (Fin (ω.width + 1))), IsPaddedInverse (mulMat ω.width jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s u R C x x)
    {Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField}
    {CZ IZ : Finset (Fin (ω.width + 1))} (hZ : IsPaddedInverse (mulMat ω.width jtSeries) Z CZ IZ)
    (hfZ : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s u R C 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s u R C 1 1) :
    let L := castBoard PH hspan
    let A := projOpOf Z jtSeries (unitU (Prof.span PF) L jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) L p A (adj (gram ω.width (bW (Prof.span PF) L)) A) := by
  have hm : Prof.span PH = M * p + ω.width := hspan.trans (by rw [hwω, hN])
  obtain ⟨-, -, hM0, hp, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD] at hM0
  rw [← hwω] at hw
  have hlow : p ≤ t * p + 1 := by
    simpa only [one_mul] using (Nat.mul_le_mul_right p T.t_pos).trans (Nat.le_succ (t * p))
  have hFirst (Q : Profile (r + 1)) (hs : PF.schur = Q.schur)
      (ω' : MarkedInner) (hω' : ω'.IsLegal) (hper' : ω'.period = p) (hw' : ω'.width = ω.width)
      (hwin' : WindowsAgree p ω'.E Q.cells) (hlarge : ∃ b, LargeComp Q p ω.width b t)
      (hf : IsFreeForward Q p ω.width 1) :
      IsCut (Prof.properPaddedInverse Q) (p + (ω.width + 1)) ∧ FreeHeadActionTied Q p M 1 ω.width := by
    obtain ⟨b, B, E, h0, hl, -, -⟩ := hlarge
    obtain ⟨v, hv⟩ := hch
    have hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows Q, profCols Q) A B), p ≤ B - A →
        ∀ (S : Setting p ω.width (B - A) (compProfile h0).schur PF Q) (k : ℕ), 1 ≤ k →
        k ≤ S.O₂.r → p + ω.width < span (S.cellOf k) →
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = ω.width ∧
          χ'.IsChartOf (S.cellOf k) :=
      fun _ _ h0 hl S k hk1 hk2 hs' =>
        hIH_of_thmPitch hs ⟨hχ, hper⟩ hv hwω.symm h0 hl ih S k hk1 hk2 hs'
    have hwidth : span ω'.E = p + ω.width := by
      have h := hω'.1.span_eq
      rw [hper', hw'] at h
      exact_mod_cast h
    have hcuts := freeHeadCuts_chart_source hs hχ ⟨v, hv⟩ hper hwω.symm hspD ⟨B, E, h0, hl⟩
      hIH hω' hper' hwidth hwin'
    obtain ⟨_, c2⟩ := hcuts 1 (by omega)
      (fun ⟨a₀, l, hL, hb, hle⟩ => hf ⟨a₀, l, hL, hb, hle⟩)
    exact ⟨by simpa only [one_mul] using c2,
      lem_free_action_tied_K hs hχ ⟨v, hv⟩ hper hwω.symm hspD h0 hl (Or.inl rfl)
        hIH ω' hω' hper' hw' hwin' (fun a₀ l hL h => hf ⟨a₀, l, hL, h.1, h.2⟩)⟩
  have hwinR := windowsAgree_rotate_profile hω hwin
  refine full_driver_agrees_of_selected_trial hχ hper hch hS hspan hN hspD hω hperω hwω hwin
    T.trial (T.gridP.mono hlow) (T.gridM.mono hlow) ?_ ?_
    (hFirst PH hS ω hω hperω rfl hwin T.max_exists) ?_ hb hI hT hBoth hZ hfZ
  · intro l hl
    have hle := T.greatest 1 l hl
    refine first_whole_grid_of_calibration hw hle T.prefixM fun e => ?_
    rcases hreg with hf | hgrid
    · exact False.elim ((first_whole_short_of_free_greatest hl T.t_pos hle hf.1).ne e)
    · rw [e]; exact hgrid.2
  · intro l hl
    obtain ⟨b, hb⟩ := (exists_largeComp_rotate_iff hm).mp ⟨1, hl⟩
    have hle := T.greatest b l hb
    refine first_whole_grid_of_calibration hw hle T.prefixP fun e => ?_
    rcases hreg with hf | hgrid
    · exact False.elim ((first_whole_short_of_free_greatest hl T.t_pos hle hf.2).ne e)
    · rw [e]; exact hgrid.1
  · exact hFirst PH.rotate (by rw [Profile.schur_rotate]; exact hS) ω.rotate
      (MarkedInner.isLegal_rotate hω) ((MarkedInner.period_rotate ω).trans hperω)
      (MarkedInner.width_rotate ω) hwinR ((exists_largeComp_rotate_iff hm).mpr T.max_exists)

end SkewRestorationClock.Grid
