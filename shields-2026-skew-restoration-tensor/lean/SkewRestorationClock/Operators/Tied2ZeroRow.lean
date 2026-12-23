/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ZeroRow.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueIncl
import SkewRestorationClock.Operators.Tied2UniqueEnd
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Operators.Tied2SigS
import SkewRestorationClock.Cell.FirstHeadLower
import SkewRestorationClock.Operators.Tied2SelInclWire

/-!
# The nonspanning heads with no positive signature: the inclusion from `eq:polar` alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "The absent and unit cases use the same inclusion test directly."

When neither source read has a positive initial signature at an internal head, the bare first rows of the
internal heads vanish above `0`, in the mate as well, so the first-row difference of the two mate readings
is the single entry `D_{00}`.  If `D_{00} = 0` (equal numbers of units at the local position `0` in the two
readings, or none) `first_head_lower_of_zero_row` makes the deviation `Y` of `lem:enter` strictly lower, and
`incl_of_lower` gives the inclusions.  `incl_of_zero_row_window` is the window statement;
`ribbonSelIncl_noPosSig_branch` the statement at every internal head of a chart.  The input `D_{00} = 0`
is the case hypothesis; the case `D_{00} \ne 0` (exactly one unit) is not treated here.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

/-- **The inclusion of both readings at an internal window when the first-row difference is zero.** -/
theorem incl_of_zero_row_window {m w s : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L s) (cH2 : IsCut L (s + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) s) (cK2 : IsCut (antiT L) (s + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0)
    (hD00 : (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1))
      0 0 = 0) :
    Incl w s (by omega) hws C I ∧
      Incl w s (by omega) hws (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  have c0' : IsCut (antiT L) 0 := isCut_zero _
  have cK0z : IsCut (antiT L) (0 + (w + 1)) := by simpa using cK0
  obtain ⟨Y, hY0, hp, hm, hcomm, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2
    cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hz1 := proj_blk_first_row_zero (w := w) hL h0 hwm cH0
  have hz1' := proj_blk_first_row_zero (w := w) hL' h0' hwm cK0
  have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries)
    (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L 0 hrM
  have eP := projOp_head he hweak hL h0 hws cH1 cH2
  have eP0 := projOp_head he hweak hL h0 hwm c0 cH0z
  have eM := projOp_head he' hw' hL' h0' hws cK1 cK2
  rw [← eP] at r1
  rw [← eM] at r2
  have hz : ∀ k : Fin (w + 1), 0 < (k : ℕ) →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hr0 : ∀ j, blk (projOp m L jtSeries) s s (w + 1) 0 j -
      blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 j = 0 := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simpa [Matrix.sub_apply] using hD00
    · have := hz j (by omega)
      simpa [Matrix.sub_apply] using this
  have hlow := SkewRestorationClock.Cell.first_head_lower_of_zero_row (K := LambdaField)
    (blk (projOp m L jtSeries) s s (w + 1)) (blk (projOp m (antiT L) jtSeries) s s (w + 1)) Y hY0 hr0
    hpolar
  refine ⟨incl_of_lower he hweak hL h0 hwm hws c0 cH0z cH1 cH2 Y hp
    (fun x y h => hlow x y h), ?_⟩
  exact incl_of_lower he' hw' hL' h0' hwm hws c0' cK0z cK1 cK2 (-Y)
    (by rw [hm]; simp) (fun x y h => by simp [hlow x y h])

/-- **The inclusions at every internal window when neither source read has a positive signature and the
first-row difference `D_{00}` of the mate vanishes.** -/
theorem incl_all_of_noPosSig {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hD00 : ∀ t', 1 ≤ t' → t' < span χ.D →
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t' * p) (t' * p)
          (χ.ω.width + 1) -
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t' * p)
          (t' * p) (χ.ω.width + 1)) 0 0 = 0) :
    ∀ t', 1 ≤ t' → t' < span χ.D → ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
      Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
        Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  classical
  intro t' ht1' ht' hws
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F0 hlF0
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  -- the first rows of the source heads vanish above `0` at every internal head
  have hrowS : ∀ t'', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t'' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      0 < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t'' t'' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t'' t'' (χ.ω.width + 1) 0 y = 0 := by
    rintro t'' ⟨j, hj1, hjM, rfl⟩ y hy
    obtain ⟨q1, q2⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hj1 hjM
    have r1 := row0_vanish_of_noPosSig heF hwF hF (cutsF _ (hjp t ht.le)).1
      (cutsF _ (hjp t ht.le)).2 hno.1 y hy
    have r2 := row0_vanish_of_noPosSig heT hwT hF2 (cutsG _ (hjp t ht.le)).1
      (cutsG _ (hjp t ht.le)).2 hno.2 y hy
    refine ⟨?_, ?_⟩
    · have := congrFun (congrFun q1 0) y
      rw [this]; exact r1
    · have := congrFun (congrFun q2 0) y
      rw [this]; exact r2
  have hj : ∃ j', j' ≤ span χ.D ∧ t' * p = j' * p := ⟨t', ht'.le, rfl⟩
  have hpos : 1 ≤ t' * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := hincl (t' * p) ⟨t', ht1', ht', rfl⟩ hws
  have hH0' := hz _ cutsH
  have mr := mate_row0_vanish (d := 0) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
    (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
    (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2)
  exact incl_of_zero_row_window heH hwH hH h0H0 hlH0 hF h0F0 hlF0 hχc hws
    (cutsF _ hj).1 (cutsF _ hj).2 (hz _ cutsF) (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsG)
    (cutsH _ hj).1 (cutsH _ hj).2 (hz _ cutsH) (cutsK _ hj).1 (cutsK _ hj).2 (hz _ cutsK)
    a1 a2 a3 a4 hpos hvar mr.1 mr.2 (hD00 t' ht1' ht')

/-- **The nonspanning branch with no positive signature, in the form of `RibbonSelIncl`**, conditional on
`D_{00} = 0` at every internal head. -/
theorem ribbonSelIncl_noPosSig_branch {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hD00 : ∀ t', 1 ≤ t' → t' < span χ.D →
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t' * p) (t' * p)
          (χ.ω.width + 1) -
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t' * p)
          (t' * p) (χ.ω.width + 1)) 0 0 = 0) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 →
        ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  have hall := incl_all_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH
    hwH ht1 ht hno hD00
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws hc' hi'
      (hall j hj1 (by omega) (by omega)).1
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws
      (natSet_map_rev_congr hm.symm _ _ hi') (natSet_map_rev_congr hm.symm _ _ hc')
      (hall (M' + 1 - j) (by omega) (by omega) (by omega)).2

end SkewRestorationClock.Operators
