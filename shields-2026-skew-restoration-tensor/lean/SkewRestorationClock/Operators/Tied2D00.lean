/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2D00.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndUnitHint
import SkewRestorationClock.Operators.Tied2UnitEnd
import SkewRestorationClock.Operators.Tied2ZeroRow
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# `D_{00}` of the mate and the unit counts

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`).

* `start_sum_eq_unit`: at the head `i` the unit starts of the two readings of the mate at the local position
  `0` sum to those of the two source readings (the paired first rows are common to mate and source).
* `D00_zero_iff`: `D_{00} = 0` (the `(0, 0)` entry of the difference `B^+ - B^-` of the principal blocks of the
  mate) exactly when the source pair does not have exactly one unit at the local position `0`.
* `incl_all_of_noPosSig_even`: `incl_all_of_noPosSig` with the hypothesis `D_{00} = 0` replaced by: the source
  pair does not have exactly one unit at the local position `0` of the internal head `t`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Matrix

/-- **The unit starts of the mate at the local position `0` of the head `i` sum to those of the source.** -/
theorem start_sum_eq_unit {m w p i : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : i * p + (w + 1) ≤ m + 1) (hi1 : 1 ≤ i * p)
    (ca : IsCut L (i * p)) (caw : IsCut L (i * p + (w + 1)))
    (ka : IsCut (antiT L) (i * p)) (kaw : IsCut (antiT L) (i * p + (w + 1)))
    (fa : IsCut LF (i * p)) (faw : IsCut LF (i * p + (w + 1)))
    (ga : IsCut (antiT LF) (i * p)) (gaw : IsCut (antiT LF) (i * p + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0)
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    :
    startInd (startsColor e 1) p i 0 + startInd (startsColor (turnPair e) 1) p i 0 =
      startInd (startsColor eF 1) p i 0 + startInd (startsColor (turnPair eF) 1) p i 0 := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hsum := dDiag_sum_of_first (a := i * p) (b := 0) (Nat.zero_le w) hf
  have d00 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField), dDiag A 0 0 = A 0 0 := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
  rw [d00, d00, d00, d00] at hsum
  rw [blk_diag00_unit he hweak hL h0 hws ca caw hrP,
    blk_diag00_unit (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw hrM,
    blk_diag00_unit heF hwF hF h0F hws fa faw hrS,
    blk_diag00_unit (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hws ga gaw hrT] at hsum
  have h2 : (((startInd (startsColor e 1) p i 0 + startInd (startsColor (turnPair e) 1) p i 0 : ℤ)) :
      LambdaField) = (((startInd (startsColor eF 1) p i 0 + startInd (startsColor (turnPair eF) 1) p i 0 : ℤ)) :
      LambdaField) := by
    push_cast at hsum ⊢; exact hsum
  exact Int.cast_injective h2


/-- **`D_{00} = 0` exactly when the source pair does not have exactly one unit at the local position `0`.** -/
theorem D00_zero_iff {m w p i : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : i * p + (w + 1) ≤ m + 1) (hi1 : 1 ≤ i * p)
    (ca : IsCut L (i * p)) (caw : IsCut L (i * p + (w + 1)))
    (ka : IsCut (antiT L) (i * p)) (kaw : IsCut (antiT L) (i * p + (w + 1)))
    (fa : IsCut LF (i * p)) (faw : IsCut LF (i * p + (w + 1)))
    (ga : IsCut (antiT LF) (i * p)) (gaw : IsCut (antiT LF) (i * p + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0)
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    :
    (blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) -
      blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) 0 0 = 0 ↔
      ¬ (startInd (startsColor eF 1) p i 0 + startInd (startsColor (turnPair eF) 1) p i 0 = 1) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have hP := blk_diag00_unit he hweak hL h0 hws ca caw hrP
  have hM := blk_diag00_unit (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw hrM
  have hs := start_sum_eq_unit he hweak hL h0 hlast heF hwF hF h0F hlastF hχ hws hi1 ca caw ka kaw fa faw
    ga gaw cH0 cK0 cF0 cG0 hvar hrP hrM hrS hrT
  rw [Matrix.sub_apply, hP, hM, ← Int.cast_sub, Int.cast_eq_zero, ← hs]
  have h1 := startInd_zero_or_one (startsColor e 1) p i 0
  have h2 := startInd_zero_or_one (startsColor (turnPair e) 1) p i 0
  omega

/-- **The inclusions at every internal window when neither source read has a positive signature and the
first-row difference `D_{00}` of the mate vanishes.** -/
theorem incl_all_of_noPosSig_even {F : Diagram} {χ : Chart} {p : ℕ}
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
    (heven : ¬ (startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)) :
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
  refine incl_of_zero_row_window heH hwH hH h0H0 hlH0 hF h0F0 hlF0 hχc hws
    (cutsF _ hj).1 (cutsF _ hj).2 (hz _ cutsF) (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsG)
    (cutsH _ hj).1 (cutsH _ hj).2 (hz _ cutsH) (cutsK _ hj).1 (cutsK _ hj).2 (hz _ cutsK)
    a1 a2 a3 a4 hpos hvar mr.1 mr.2 ?_
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := hws
  have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hmM (by omega) ht1' ht' ht1 ht hneutral hwj hwt
  have hplain : t' * p + 0 ∈ startsColor eF 1 ↔ t * p + 0 ∈ startsColor eF 1 :=
    startsColor_shift_y heF hwF hF hwj hwt (cutsF _ hj).1 (cutsF _ hj).2
      (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1)
      (by rw [c2]; exact s2) 1 (Nat.zero_le _)
  have hturn : t' * p + 0 ∈ startsColor (turnPair eF) 1 ↔ t * p + 0 ∈ startsColor (turnPair eF) 1 :=
    startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ hj).1 (cutsG _ hj).2
      (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4)
      (by rw [c1]; exact s3) 1 (Nat.zero_le _)
  have hne : ¬ (startInd (startsColor eF 1) p t' 0 + startInd (startsColor (turnPair eF) 1) p t' 0 = 1) := by
    intro hsum
    apply heven
    have eP : startInd (startsColor eF 1) p t' 0 = startInd (startsColor eF 1) p t 0 := by
      simp only [startInd, add_zero]; exact if_congr hplain rfl rfl
    have eT : startInd (startsColor (turnPair eF) 1) p t' 0 =
        startInd (startsColor (turnPair eF) 1) p t 0 := by
      simp only [startInd, add_zero]; exact if_congr hturn rfl rfl
    rw [← eP, ← eT]; exact hsum
  exact (D00_zero_iff heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
    (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
    (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar mr.1 mr.2
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2)).mpr hne



end SkewRestorationClock.Operators
