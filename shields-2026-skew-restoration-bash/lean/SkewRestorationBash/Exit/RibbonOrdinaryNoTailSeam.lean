/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailFlagCuts
import SkewRestorationBash.OrdinaryNoTailsOriginalRows

/-!
# No row flag at an interior seam of the mate

A row flag at an interior seam \(jp\) of a reading of the mate, together with the grid cut before
it, makes that seam a unit pair with a cut after it, so the diagonal entry of the window there is
\(-1\).  The first row of the window is either zero or the live row, whose entry at the seam is
a nonconstant multiple of the reciprocal pole.  Neither is \(-1\).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)

section Flags

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem seam_embedding_positions (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    (i : Fin (cellProfile D).1) :
    (wholeProperRows (cellProfile D).2 hD i).val = rowPos (profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  have hr := rowPos_cast B i
  change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  exact_mod_cast (whole_proper_row_int P hD i).trans hr.symm

/-- A row flag at a coordinate is a retained whole proper row at that coordinate. -/
theorem exists_wholeProperRow_of_rowSet (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    (x : Fin (n + 1)) (hx : x.val ∈ rowSet (profileBetaDiagram (cellProfile D).2)) :
    ∃ i, wholeProperRows (cellProfile D).2 hD i = x := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  exact ⟨i, Fin.ext ((seam_embedding_positions D hD i).trans hi)⟩

end Flags

local notation "Kphys" => PhysicalCoframeField

/-- The selected top pole is not a constant of the lower field. -/
theorem noTailTopEval_pole_ne_const {w : ℕ} (hw : 0 < w) (α c : markedCapLowerField w) :
    noTailTopEval w (X - C α) ≠ noTailLowerEmbedding w c := by
  intro h
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hc : noTailTopEval w (C c) = noTailLowerEmbedding w c := by
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C c)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField w) PhysicalCoframeField) c)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) c)
  have he : (X - C α : (markedCapLowerField w)[X]) = C c := hinj (h.trans hc.symm)
  have := congrArg (fun f : (markedCapLowerField w)[X] => f.coeff 1) he
  simp at this

/-- A unit diagonal cannot equal a multiple of the reciprocal pole by a lower-field constant. -/
theorem neg_one_ne_pole_row {w : ℕ} (hw : 0 < w) (α c : markedCapLowerField w) :
    (-1 : CohField) ≠ -((noTailTopEval w (X - C α))⁻¹ * noTailLowerEmbedding w c) := by
  intro h
  have h1 : (noTailTopEval w (X - C α))⁻¹ * noTailLowerEmbedding w c = 1 := by
    have := neg_inj.mp h
    exact this.symm
  have h0 : noTailTopEval w (X - C α) ≠ 0 := by
    have := noTailTopEval_pole_ne_const hw α 0
    rwa [map_zero] at this
  exact noTailTopEval_pole_ne_const hw α c ((inv_mul_eq_one₀ h0).mp h1)

/-- No row flag at an interior seam of either reading of the mate. -/
theorem ribbon_hh_no_tail_no_row_flag_at_seam {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) (σ : Bool) :
    j * ω.period.toNat ∉
      rowSet (profileBetaDiagram (cellProfile (if σ then rotate H else H)).2) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  have hpos : 0 < span (ω.compose D) := by
    rw [hspan]; have : 0 < ω.period.toNat := by omega
    have : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) this
    omega
  have hNF : span (ω.compose D) = (span (ω.compose D) - 1) + 1 := by omega
  have hNH : span H = (span (ω.compose D) - 1) + 1 :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hNF
  have hN : (span (ω.compose D) - 1) + 1 = span D * ω.period.toNat + ω.width := by omega
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  obtain ⟨α, g, A, ⟨P⟩, hα⟩ := ribbon_hh_no_tail_live_pole hω ha hp hph hD hI hrow
  obtain ⟨hrows, _⟩ := ordinary_no_tail_original_mate_rows (N := span (ω.compose D) - 1)
    hω ha hp hph hD hI hH hWhole hNF hNH hN hj hjM P hα
  intro hflag
  set p := ω.period.toNat with hpdef
  set w := ω.width with hwdef
  let R := oneTailOriginalRead (N := span (ω.compose D) - 1) H hH hNH σ
  have hRd : R.diagram = if σ then rotate H else H := by
    cases σ <;> simp [R, oneTailOriginalRead]
  have hcut : HasPhysicalSquareCutBefore R.diagram (j * p) := by
    rw [hRd]; cases σ
    · exact cH.1 j hj hjM.le
    · exact cHr.1 j hj hjM.le
  have hflag' : j * p ∈ rowSet (profileBetaDiagram (cellProfile R.diagram).2) := by
    rw [hRd]; exact hflag
  have hb : j * p + (w + 1) ≤ (span (ω.compose D) - 1) + 1 := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this
    omega
  have hxlt : j * p < (span (ω.compose D) - 1) + 1 := by omega
  obtain ⟨_, hafter⟩ := col_flag_and_cut_after_of_row_flag R.diagram (j * p) hcut hflag'
  have hdiag := empty_ribbon_grid_diagonal R.diagram R.top ⟨j * p, hxlt⟩ hcut hafter
  rw [if_pos (exists_wholeProperRow_of_rowSet R.diagram R.top ⟨j * p, hxlt⟩ hflag')] at hdiag
  have hband : oneTailBand R p w j 0 0 = -1 := by
    have e : oneTailBand R p w j = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
      dite_eq_left hb
    rw [e]
    exact hdiag
  have hr := hrows σ 0
  rw [hband] at hr
  split_ifs at hr with h0
  · exact absurd hr (neg_ne_zero.mpr one_ne_zero)
  · exact neg_one_ne_pole_row hw _ _ (by simpa [noTailLiveRow] using hr)

end SkewRestorationBash
