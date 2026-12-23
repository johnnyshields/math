/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UniqueInclSrc3.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueInclSrc2
import SkewRestorationClock.Operators.Tied2PoleHst3

/-!
# The inclusion at an internal head with the start condition in one reading per color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): `incl_of_unique_end_window_src_two` is `incl_of_unique_end_window_src'`
with the equal start indicators asked, for each color that starts at local `0` of a source read, in the
plus reading or in the turned reading of the mate (`unique_end_diag_zero_enter_two`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

/-- **The inclusion of both readings at an internal window from the unique-end chain**, with the start
condition at the colors starting at local `0` of the source. -/
theorem incl_of_unique_end_window_src_two {m w s d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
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
    (hd : 0 < d) (hdw : d ≤ w)
    (hrP : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0)
    {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws cF1 cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws cG1 cG2).L 0 y = 0)
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d →
      ((HeadBoard.ofWindow heF hwF hF hws cF1 cF2).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT hF h0F hlastF).1 hws cG1 cG2).start E.s 0 = 1) →
      ((∀ l, l ≠ 0 →
        (HeadBoard.ofWindow he hweak hL hws cH1 cH2).start E.s l =
          (HeadBoard.ofWindow he hweak hL (by omega : 0 + (w + 1) ≤ m + 1) (isCut_zero L)
            (by simpa using cH0)).start E.s l) ∨
      (∀ l, l ≠ 0 →
        (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
          (board_antiT hL h0 hlast).1 hws cK1 cK2).start E.s l =
          (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
            (board_antiT hL h0 hlast).1 (by omega : 0 + (w + 1) ≤ m + 1) (isCut_zero (antiT L))
            (by simpa using cK0)).start E.s l)))
    (hrd : (blk (projOp m L jtSeries) s s (w + 1) 0 -
      blk (projOp m (antiT L) jtSeries) s s (w + 1) 0) ⟨d, by omega⟩ ≠ 0)
    (hD0 : ∀ i : Fin (w + 1), (i : ℕ) < w - d →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1))
        i (Fin.last w) = 0)
    (hD1 : (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1))
      ⟨w - d, by omega⟩ (Fin.last w) ≠ 0) :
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
    (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L d hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L d hrM
  have eP := projOp_head he hweak hL h0 hws cH1 cH2
  have eP0 := projOp_head he hweak hL h0 hwm c0 cH0z
  have eM := projOp_head he' hw' hL' h0' hws cK1 cK2
  rw [← eP] at r1
  rw [← eM] at r2
  have hz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) s s (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup := upper_zero_above (blk (projOp m L jtSeries) s s (w + 1) -
    blk (projOp m (antiT L) jtSeries) s s (w + 1)) Y hdw hz hY0 hpolar
  -- the vanishing of the gauged change above the displacement
  have hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w (unitU m L jtSeries)⁻¹ *
        ((HeadBoard.ofWindow he hweak hL hws cH1 cH2).L -
          (HeadBoard.ofWindow he hweak hL hwm c0 cH0z).L) * mulMat w (valueV m L jtSeries)) a c
        = 0 := by
    intro a c hac
    have e1 : mulMat w (unitU m L jtSeries)⁻¹ *
        ((HeadBoard.ofWindow he hweak hL hws cH1 cH2).L -
          (HeadBoard.ofWindow he hweak hL hwm c0 cH0z).L) * mulMat w (valueV m L jtSeries) =
        blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) := by
      rw [eP, eP0, Matrix.mul_sub, Matrix.sub_mul]
    rw [e1]
    by_cases hx : a = 0
    · subst hx
      rw [Matrix.sub_apply, hz1 c]
      have := r1 c (by omega)
      rw [this]; simp
    · rw [← hY a c hx]; exact hup a c hac
  have eM0 := projOp_head he' hw' hL' h0' hwm c0' cK0z
  have hmY : ∀ x y : Fin (w + 1), x ≠ 0 →
      (blk (projOp m (antiT L) jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
        x y = -Y x y := by
    intro x y hx
    have := congrFun (congrFun hm x) y
    rw [Matrix.add_apply, Matrix.smul_apply] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m (antiT L) jtSeries) s s (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    simpa using this
  have e1M : mulMat w (unitU m (antiT L) jtSeries)⁻¹ *
      ((HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L -
        (HeadBoard.ofWindow he' hw' hL' hwm c0' cK0z).L) * mulMat w (valueV m (antiT L) jtSeries) =
      blk (projOp m (antiT L) jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) := by
    rw [eM, eM0, Matrix.mul_sub, Matrix.sub_mul]
  have hvanM : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w (unitU m (antiT L) jtSeries)⁻¹ *
        ((HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L -
          (HeadBoard.ofWindow he' hw' hL' hwm c0' cK0z).L) *
        mulMat w (valueV m (antiT L) jtSeries)) a c = 0 := by
    intro a c hac
    rw [e1M]
    by_cases hx : a = 0
    · subst hx
      rw [Matrix.sub_apply, hz1' c]
      have := r2 c (by omega)
      rw [this]; simp
    · rw [hmY a c hx, hup a c hac]; simp
  have hXaM : ∀ a c : Fin (w + 1), a ≠ 0 → Y a c = -(mulMat w (unitU m (antiT L) jtSeries)⁻¹ *
        ((HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L -
          (HeadBoard.ofWindow he' hw' hL' hwm c0' cK0z).L) *
        mulMat w (valueV m (antiT L) jtSeries)) a c := by
    intro a c ha
    rw [e1M, hmY a c ha]; simp
  have hpairS := fun (E : PoleExp) (hb : (E.b : ℕ) = d) =>
    mate_start_src_start he hweak hL h0 hlast heF hwF hF h0F hlastF hχ hws hs1 hd hdw cH1 cH2 cK1 cK2
      cF1 cF2 cG1 cG2 cH0 cK0 cF0 cG0 hvar hrS hrT hrP hrM E hb
  have hdiag := unique_end_diag_zero_enter_two (HeadBoard.ofWindow he hweak hL hws cH1 cH2)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2) (HeadBoard.ofWindow he hweak hL hwm c0 cH0z)
    (HeadBoard.ofWindow he' hw' hL' hwm c0' cK0z)
    (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (unitU m (antiT L) jtSeries)⁻¹
    (valueV m (antiT L) jtSeries) (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0') d hd (by omega) hrP hrM hvan hvanM Y hY0 hXaM
    (by rw [← eP, ← eP0]; exact hp)
    (by rw [← eP, ← eM]; exact hpolar)
    (fun E hb hcs => by
      have hsrc := hpairS E hb (by
        rcases hcs with h | h
        · exact Or.inl (by unfold HeadBoard.start; rw [if_pos h])
        · exact Or.inr (by unfold HeadBoard.start; rw [if_pos h]))
      rcases hst E hb hsrc with h | h
      · exact fun l hl => Or.inl (h l hl)
      · exact fun l hl => Or.inr (h l hl))
  have hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → Y i j = 0 := by
    intro i j h
    rcases Nat.lt_or_ge ((i : ℕ) + d) j with h' | h'
    · exact hup i j h'
    · have := hdiag i
      unfold dDiag at this
      rw [dif_pos (by have := j.2; omega)] at this
      have hj : (⟨i + d, by have := j.2; omega⟩ : Fin (w + 1)) = j := Fin.ext (by simp; omega)
      rw [hj] at this
      exact this
  have hlow := lem_lower_entry (K := LambdaField)
    (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1)) Y
    (blk (projOp m L jtSeries) s s (w + 1) 0 - blk (projOp m (antiT L) jtSeries) s s (w + 1) 0)
    d hd hdw (fun j => by simp [Matrix.sub_apply]) hrd
    (fun k hk => by have := hz k hk; simpa [Matrix.sub_apply] using this) hD0 hD1 hY0 hXup
    hcomm hpolar
  refine ⟨incl_of_lower he hweak hL h0 hwm hws c0 cH0z cH1 cH2 Y hp
    (fun x y h => hlow x y h), ?_⟩
  exact incl_of_lower he' hw' hL' h0' hwm hws c0' cK0z cK1 cK2 (-Y)
    (by rw [hm]; simp) (fun x y h => by simp [hlow x y h])

end SkewRestorationClock.Operators
