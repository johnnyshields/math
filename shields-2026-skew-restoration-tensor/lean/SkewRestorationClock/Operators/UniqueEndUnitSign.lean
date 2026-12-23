/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUnitSign.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndSign
import SkewRestorationClock.Operators.UniqueEndZero
import SkewRestorationClock.Operators.UniqueEndUnitStart
import SkewRestorationClock.Operators.UniqueEndUnit

/-!
# `eq:sign-path` at span zero on the actual mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`): "for `d = 0` the unit argument suffices".

`hfirst_unit_of_mate`: `hfirst` and `hz0` of `unique_end_loss_starts_unit` on the actual mate.  The
change of the principal block from the initial one is lower triangular (`upper_zero_above` at `d = 0`
and the first-row cutoff), its diagonal is the change of the unit indicators (`unit_diff_eq_diag`:
identical strict upper triangles), and `eq:polar` at `u = x = 1` is the top square at displacement
zero (`top_square_zero`) with the right side `D(0,0) ∑ z_l`, `D(0,0) = 2 n_1(0) - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem startInd_cast_unit {m w a i p x : ℕ} (hx : x ≤ w) {C I : Finset (Fin (m + 1))}
    {e : C ≃ I} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hai : a = i * p) :
    (if x ∈ startsColor (HeadBoard.ofWindow he hweak hL hw hc1 hc2).e 1 then (1 : LambdaField)
      else 0) = ((startInd (startsColor e 1) p i x : ℤ) : LambdaField) := by
  classical
  subst hai
  unfold startInd
  by_cases h : x ∈ startsColor (HeadBoard.ofWindow he hweak hL hw hc1 hc2).e 1
  · have := (ofWindow_startUnit he hweak hL hw hc1 hc2 x).mp h
    rw [if_pos h, if_pos this.1]; simp
  · have : ¬ (i * p + x ∈ startsColor e 1) := fun h' =>
      h ((ofWindow_startUnit he hweak hL hw hc1 hc2 x).mpr ⟨h', by omega⟩)
    rw [if_neg h, if_neg this]; simp

/-- **`hfirst` and `hz0` of the loss path at span zero on the actual mate** (the first edge `0 → 1`,
the color `1`). -/
theorem hfirst_unit_of_mate {m w p : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : p + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF p) (cF2 : IsCut LF (p + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) p) (cG2 : IsCut (antiT LF) (p + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L p) (cH2 : IsCut L (p + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) p) (cK2 : IsCut (antiT L) (p + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb p w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb p w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb p w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ p)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0)
    (hcomp : startInd (startsColor (turnPair e) 1) p 1 0 =
      1 - startInd (startsColor e 1) p 1 0) :
    SignPath (range (w + 1))
      (fun l => startInd (startsColor e 1) p 1 l - startInd (startsColor e 1) p 0 l)
      (2 * startInd (startsColor e 1) p 1 0 - 1) ∧
    (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0) ^ 2 =
      (2 * startInd (startsColor e 1) p 1 0 - 1) *
        (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  obtain ⟨Y, hY0, hp, hm, -, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2 cF0
    cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  set H0P := HeadBoard.ofWindow he hweak hL hwm c0 cH0z with hH0P
  set H1P := HeadBoard.ofWindow he hweak hL hws cH1 cH2 with hH1P
  set H1M := HeadBoard.ofWindow he' hw' hL' hws cK1 cK2 with hH1M
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1P.L - H0P.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) := by
    rw [projOp_head he hweak hL h0 hws cH1 cH2, projOp_head he hweak hL h0 hwm c0 cH0z]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) H1P.L 0 hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    H1M.L 0 hrM
  rw [← projOp_head he hweak hL h0 hws cH1 cH2] at r1
  rw [← projOp_head he' hw' hL' h0' hws cK1 cK2] at r2
  have hz : ∀ k : Fin (w + 1), 0 < (k : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hz1 := proj_blk_first_row_zero (w := w) hL h0 hwm cH0
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) p p (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup := upper_zero_above (blk (projOp m L jtSeries) p p (w + 1) -
    blk (projOp m (antiT L) jtSeries) p p (w + 1)) Y (Nat.zero_le w) hz hY0 hpolar
  have hlow : ∀ a c : Fin (w + 1), a < c → Y a c = 0 := fun a c h => hup a c (by simpa using h)
  have hvan : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0 := by
    intro x y h
    by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, r1 y (by omega), hz1 y]; simp
    · rw [← hY x y hx]; exact hlow x y (by simpa using h)
  have peel := gauge_peel (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
    (valueV_const hL h0) 0 (H1P.L - H0P.L) _ gP.symm hvan
  have hupL : ∀ x y : Fin (w + 1), x < y → H1P.L x y = H0P.L x y := by
    intro x y h
    have := peel.1 x y (by simpa using h)
    rw [Matrix.sub_apply] at this
    exact sub_eq_zero.mp this
  -- the unit indicators
  have d00 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      dDiag A 0 0 = A 0 0 := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
  have ind1 := fun (x : ℕ) (hx : x ≤ w) => startInd_cast_unit (i := 1) (p := p) hx he hweak hL hws cH1
    cH2 (by ring)
  have ind0 := fun (x : ℕ) (hx : x ≤ w) => startInd_cast_unit (i := 0) (p := p) hx he hweak hL hwm c0
    cH0z (by ring)
  have indM := fun (x : ℕ) (hx : x ≤ w) => startInd_cast_unit (e := turnPair e) (i := 1) (p := p) hx
    he' hw' hL' hws cK1 cK2 (by ring)
  have hdiff : ∀ x : ℕ, x ≤ w → x ≠ 0 →
      dDiag Y 0 x = (((startInd (startsColor e 1) p 1 x - startInd (startsColor e 1) p 0 x : ℤ)) :
        LambdaField) := by
    intro x hx hx0
    set xF : Fin (w + 1) := ⟨x, by omega⟩ with hxF
    have e1 : ∀ A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, dDiag A 0 x = A xF xF := by
      intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff, hxF]
    have hxF0 : xF ≠ 0 := fun h => hx0 (by simpa [hxF, Fin.ext_iff] using h)
    have s1 : dDiag Y 0 x = Y xF xF := e1 Y
    have s2 : Y xF xF = (blk (projOp m L jtSeries) p p (w + 1) -
        blk (projOp m L jtSeries) 0 0 (w + 1)) xF xF := hY xF xF hxF0
    have s3 : (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) xF xF
        = dDiag (blk (projOp m L jtSeries) p p (w + 1) -
          blk (projOp m L jtSeries) 0 0 (w + 1)) 0 x := (e1 _).symm
    have s4 := (peel.2 x).symm
    have s5 : dDiag (H1P.L - H0P.L) 0 x = H1P.L xF xF - H0P.L xF xF := by
      rw [e1, Matrix.sub_apply]
    have := unit_diff_eq_diag H1P H0P hupL xF
    have a1 := ind1 x hx
    have a0 := ind0 x hx
    have hxn : ((xF : Fin (w + 1)) : ℕ) = x := rfl
    rw [hxn] at this
    rw [s1, s2, s3, s4, s5, ← this]
    push_cast
    rw [← a1, ← a0]
  have hD : (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m (antiT L) jtSeries) p p (w + 1))
      0 0 = (((2 * startInd (startsColor e 1) p 1 0 - 1 : ℤ)) : LambdaField) := by
    have e1 : blk (projOp m L jtSeries) p p (w + 1) 0 0 = H1P.L 0 0 := by
      have h := gauge_row0 (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
        (valueV_const hL h0) 0 H1P.L hrP
      rw [d00, d00] at h
      rw [projOp_head he hweak hL h0 hws cH1 cH2]; exact h
    have e2 : blk (projOp m (antiT L) jtSeries) p p (w + 1) 0 0 = H1M.L 0 0 := by
      have h := gauge_row0 (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
        (gauge_inv_const hL' h0') (valueV_const hL' h0') 0 H1M.L hrM
      rw [d00, d00] at h
      rw [projOp_head he' hw' hL' h0' hws cK1 cK2]; exact h
    rw [Matrix.sub_apply, e1, e2, head_diag_unit H1P 0 (fun y hy => hrP y (by simpa using hy)),
      head_diag_unit H1M 0 (fun y hy => hrM y (by simpa using hy))]
    have a1 := ind1 ((0 : Fin (w + 1)) : ℕ) (by simp)
    have aM := indM ((0 : Fin (w + 1)) : ℕ) (by simp)
    have h0v : ((0 : Fin (w + 1)) : ℕ) = 0 := rfl
    rw [a1, aM]
    rw [h0v]
    have : startInd (startsColor (turnPair e) 1) p 1 0 = 1 - startInd (startsColor e 1) p 1 0 := hcomp
    rw [this]; push_cast; ring
  have hid := top_square_zero (blk (projOp m L jtSeries) p p (w + 1) -
    blk (projOp m (antiT L) jtSeries) p p (w + 1)) Y hz hY0 hlow hpolar
  set z' : ℕ → ℤ := fun x => if x = 0 then 0 else
    startInd (startsColor e 1) p 1 x - startInd (startsColor e 1) p 0 x with hz'
  have hdz : ∀ x ∈ range (w + 1), dDiag Y 0 x = ((z' x : ℤ) : LambdaField) := by
    intro x hx
    have hxw : x ≤ w := by simpa [Nat.lt_succ_iff] using hx
    by_cases hx0 : x = 0
    · subst hx0
      simp only [hz', if_true, Int.cast_zero]
      unfold dDiag; rw [dif_pos (by omega)]; simpa using hY0 _
    · simp only [hz', if_neg hx0]; exact hdiff x hxw hx0
  rw [Finset.sum_congr rfl (fun x hx => by rw [hdz x hx]),
    Finset.sum_congr rfl (fun x hx => hdz x hx)] at hid
  have hid' : (((∑ x ∈ range (w + 1), z' x ^ 2 : ℤ)) : LambdaField) =
      (((2 * startInd (startsColor e 1) p 1 0 - 1) * ∑ x ∈ range (w + 1), z' x : ℤ) : LambdaField) := by
    push_cast
    have := hid
    rw [hD] at this
    push_cast at this
    exact this
  have hpath : SignPath (range (w + 1)) z' (2 * startInd (startsColor e 1) p 1 0 - 1) :=
    Int.cast_injective hid'
  have hn0 : startInd (startsColor e 1) p 0 0 = 0 := by
    unfold startInd
    rw [if_neg (by simpa using zero_notMem_startsColor 1 h0)]
  have hz0 : (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0) ^ 2 =
      (2 * startInd (startsColor e 1) p 1 0 - 1) *
        (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0) := by
    rw [hn0]
    rcases startInd_zero_or_one (startsColor e 1) p 1 0 with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, hz0⟩
  exact signPath_fill_zero (z' := z') (range (w + 1)) (Finset.mem_range.mpr (Nat.succ_pos w))
    _ (fun x hx => by simp [hz', hx]) (by simp [hz']) hpath hz0

end SkewRestorationClock.Operators
