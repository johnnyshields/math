/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2UniqueBranch
import SkewRestorationClock.Operators.UniqueEndEnergy
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.HeadsCuts

/-!
# Diagonal vanishing for a unique largest signature

For `lem:unique-end` in «The end inclusions for ribbon outers», the largest positive
signature occurring once gives vanishing on the designated diagonal.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

set_option maxHeartbeats 2000000 in
theorem unique_end_diag_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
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
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    ∃ d : ℕ, 0 < d ∧ d ≤ χ.ω.width ∧
      (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∨
        ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d) ∧
      ∀ X : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField,
        (∀ c, X 0 c = 0) →
        (∀ a c, a ≠ 0 →
          X a c = (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p)
              (t * p) (χ.ω.width + 1) -
            blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0
              (χ.ω.width + 1)) a c) →
        ∀ l, dDiag X d l = 0 := by
  classical
  have hLO0 := hLO
  obtain ⟨d, hd0, hdw, hcar, -, -⟩ := hLO0
  refine ⟨d, hd0, hdw, hcar, ?_⟩
  intro X hX0 hXa l
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have htp : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  have hws : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    rw [hm]; omega
  have hbr := (ribbonSelIncl_unique_end_branch hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH
    eF eH heF hwF heH hwH ht1 ht hLO).1 t ht1 (by omega) hws
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  have hwz' : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by rw [← hm]; exact hwz
  have hws' : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by rw [← hm]; exact hws
  have hIncl : Incl χ.ω.width (t * p) hwz' hws' CH IH :=
    incl_of_natSet_eq hwz hws hwz' hws' hc'.symm hi'.symm hbr
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hcut := cutsH (t * p) ⟨t, ht.le, rfl⟩
  have hc0 := (cutsH (0 * p) ⟨0, Nat.zero_le _, rfl⟩).2
  rw [zero_mul, zero_add] at hc0
  have h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH := by
    intro h
    have h1 : ((0 : Fin (Prof.span PF + 1)) : ℕ) ∈ natSet CH := (mem_natSet_iff CH 0).mpr h
    rw [hc', mem_natSet] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    have hx1 : x = 0 := Fin.ext (by simpa using hx0)
    exact Prof.properPadded_zero_notMem PH (hx1 ▸ hx)
  have hwt := hws'
  have hagree := unitU_blk_agree (H := jtSeries) (hm ▸ Prof.properPaddedInverse PH)
    (w := χ.ω.width) (by omega) hc0
  have hI1 : (Finset.univ.filter fun j => winEmb 0 χ.ω.width (by omega) j ∈ IH) ⊆
      Finset.univ.filter fun j => winEmb (t * p) χ.ω.width hwt j ∈ IH := hIncl.1
  have hC1 : (Finset.univ.filter fun j => winEmb (t * p) χ.ω.width hwt j ∈ CH) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 χ.ω.width (by omega) j ∈ CH) := hIncl.2
  have hinc := lem_include_blocks (H := jtSeries) (L := hm ▸ Prof.properPaddedInverse PH) hH h0H hwt
    hcut.1 hcut.2 hc0 (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) hagree
    hI1 hC1
  have hX : ∀ a c : Fin (χ.ω.width + 1), X a c = 0 := by
    intro a c
    by_cases ha : a = 0
    · subst ha; exact hX0 c
    · rw [hXa a c ha]
      have := congrFun (congrFun hinc a) c
      rw [Matrix.sub_apply] at this
      rw [Matrix.sub_apply]
      have hv : (Matrix.vecMulVec (coeffVec χ.ω.width (1 : LambdaField⟦X⟧))
          (blk (projOpOf (hm ▸ Prof.properPaddedInverse PH) jtSeries
            (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)) (t * p) (t * p)
            (χ.ω.width + 1) 0)) a c = 0 := by
        simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, ha]
      rw [sub_eq_zero]
      have h2 := this
      rw [hv] at h2
      exact sub_eq_zero.mp h2
  unfold dDiag
  split_ifs
  · exact hX _ _
  · rfl

end SkewRestorationClock.Operators
