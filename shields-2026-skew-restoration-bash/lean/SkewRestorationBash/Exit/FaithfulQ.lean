/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FaithfulPsiCtx

/-!
# The proper determinant and the low coframe of the board `Q`

The board `Q` of the selected block has proper rows `ρ_u, …, ρ_{u+q-1}` followed by
`ρ_{u+q+1}, …, ρ_{top-1}`, and proper columns `γ_{u+2}, …, γ_top`, shifted by `γ_{u+1}`.  The rows
of the block lie below the columns of the suffix, so its proper determinant is the product `κ_Y κ_W`,
and the coefficients of its forward coframe through degree `d` are those of the block alone.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response

variable {u q wK : ℕ}

/-- **The proper determinant of `Q` is `κ_Y κ_W`.** -/
theorem kappaQ_eq (K : BetaDiagram (u + q + wK + 1 + 1))
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (PQ : Profile (q + wK)) (hxQ : PQ.xi = (qBoard K hrc).row) (hzQ : PQ.zeta = (qBoard K hrc).col) :
    (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det =
      DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q *
        DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK := by
  rw [← kappa_eq_profile (qBoard K hrc) PQ hxQ hzQ]
  have hr : (fun i : Fin (q + wK) => rowSeq (qBoard K hrc) i) =
      fun i : Fin (q + wK) => rowSeq K (selS u q i) - colSeq K (u + 1) := funext fun i =>
    qBoard_rowSeq K hrc i (by have := i.isLt; omega)
  have hc : (fun i : Fin (q + wK) => colSeq (qBoard K hrc) (i + 1)) =
      fun i : Fin (q + wK) => colSeq K (i + 1 + u + 1) - colSeq K (u + 1) := funext fun i =>
    qBoard_colSeq K hrc (i + 1) (by have := i.isLt; omega)
  rw [hr, hc]
  have hshift : rawMatrix hh (fun i : Fin (q + wK) => rowSeq K (selS u q i) - colSeq K (u + 1))
      (fun i : Fin (q + wK) => colSeq K (i + 1 + u + 1) - colSeq K (u + 1)) =
      rawMatrix hh (fun i : Fin (q + wK) => rowSeq K (selS u q i))
        (fun i : Fin (q + wK) => colSeq K (i + 1 + u + 1)) := by
    ext i j
    simp only [rawMatrix, Matrix.of_apply]
    congr 1
    ring
  rw [hshift]
  have hrows : (fun i : Fin (q + wK) => rowSeq K (selS u q i)) =
      Fin.append (fun i : Fin q => rowSeq K (i + u))
        (fun i : Fin wK => rowSeq K (i + (u + q + 1))) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left]
      simp only [Fin.val_castAdd, selS, if_pos a.isLt]
    · rw [Fin.append_right]
      simp only [Fin.val_natAdd, selS]
      rw [if_neg (by omega)]
      congr 1; omega
  have hcols : (fun i : Fin (q + wK) => colSeq K (i + 1 + u + 1)) =
      Fin.append (fun i : Fin q => colSeq K (i + (u + 2)))
        (fun i : Fin wK => colSeq K (i + (u + q + 2))) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left]
      simp only [Fin.val_castAdd]
      congr 1; omega
    · rw [Fin.append_right]
      simp only [Fin.val_natAdd]
      congr 1; omega
  rw [hrows, hcols, det_rawMatrix_append hh _ _ _ _ (fun i j => by
    refine hh_of_neg ?_
    have := hb2K (i + u) (j + (u + q + 2)) (by have := i.isLt; omega) (by omega)
      (by have := j.isLt; omega)
    omega)]
  rfl

/-- **The low coframe of `Q`.**  The coefficients of the forward coframe of `Q` through degree
`d = ρ_{u+q} - γ_{u+1}` are those of the block alone, so they involve only the raws below `d`. -/
theorem forward_coeff_Q_inVars (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (PQ : Profile (q + wK)) (hxQ : PQ.xi = (qBoard K hrc).row) (hzQ : PQ.zeta = (qBoard K hrc).col)
    (d : ℕ+) (hd : ((d : ℕ) : ℤ) = rowSeq K (u + q) - colSeq K (u + 1)) :
    ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k) := by
  intro k hk
  have hρlt : ∀ a b, a < b → b < u + q + wK + 2 → rowSeq K a < rowSeq K b :=
    fun a b hab hb => rowSeq_lt K hab hb
  have hIv : ∀ i : Fin (q + wK), wholeProperRowFlags PQ i =
      rowSeq K (selS u q (q + wK - (i.val + 1))) - colSeq K (u + 1) := by
    intro i
    change PQ.xi i.succ = _
    rw [hxQ, ← qBoard_rowSeq K hrc (q + wK - (i.val + 1)) (by have := i.isLt; omega),
      rowSeq_apply _ _ (by have := i.isLt; omega)]
    congr 1
    exact Fin.ext (by simp only [Fin.val_succ]; have := i.isLt; omega)
  have hCv : ∀ j : Fin (q + wK), wholeProperColFlags PQ j =
      colSeq K (q + wK - j.val + u + 1) - colSeq K (u + 1) := by
    intro j
    change PQ.zeta j.castSucc = _
    rw [hzQ, ← qBoard_colSeq K hrc (q + wK - j.val) (by have := j.isLt; omega),
      colSeq_apply _ _ (by have := j.isLt; omega)]
    congr 1
    exact Fin.ext (by simp only [Fin.val_castSucc]; have := j.isLt; omega)
  have hI : StrictAnti (wholeProperRowFlags PQ) := fun a b hab =>
    PQ.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hab)
  have hC : StrictAnti (wholeProperColFlags PQ) := fun a b hab =>
    PQ.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hle : ∀ i, wholeProperColFlags PQ i ≤ wholeProperRowFlags PQ i := fun i =>
    PQ.zeta_le_xi_succ i
  have hpos : ∀ j, 0 < wholeProperColFlags PQ j := fun j => by
    change 0 < PQ.zeta j.castSucc
    have h : PQ.zeta (Fin.last (q + wK)) < PQ.zeta j.castSucc :=
      PQ.zeta_strictAnti (Fin.castSucc_lt_last j)
    rwa [PQ.zeta_last] at h
  have hsep : SeparatedAt (wholeProperRowFlags PQ) (wholeProperColFlags PQ) wK := by
    intro i j hj hi
    rw [hIv, hCv]
    have h1 := hb2K (selS u q (q + wK - (i.val + 1))) (q + wK - j.val + u + 1)
      (by unfold selS; have := i.isLt; split_ifs <;> omega) (by omega) (by omega)
    omega
  have hcut : ∀ j : Fin (q + wK), wholeProperColFlags PQ j ≤ (d : ℤ) → wK ≤ (j : ℕ) := by
    intro j hj
    by_contra hjk
    rw [hCv] at hj
    have h1 := hb2K (u + q) (q + wK - j.val + u + 1) (by omega) (by omega) (by omega)
    omega
  have hcoeff := srcR_coeff_tail hI hC hle hpos (k := wK) (by omega) hsep (c := (d : ℤ)) hcut
    (t := k) (by exact_mod_cast hk)
  change InVars (rawsBelow d) ((srcR (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).coeff k)
  rw [hcoeff]
  refine Hprod.srcR_coeff_below _ _ (d : ℕ) ?_ ?_ ?_ k
  · exact jt_det_ne_zero (hI.comp_strictMono (tailIdx_strictMono _))
      (hC.comp_strictMono (tailIdx_strictMono _)) (fun i => hle _)
  · intro i
    change wholeProperRowFlags PQ (tailIdx (q + wK) wK (by omega) i) < ((d : ℕ) : ℤ)
    rw [hIv, hd]
    have ht : q + wK - ((tailIdx (q + wK) wK (by omega) i).val + 1) < q := by
      have := i.isLt
      simp only [tailIdx]
      omega
    have hs : selS u q (q + wK - ((tailIdx (q + wK) wK (by omega) i).val + 1)) =
        q + wK - ((tailIdx (q + wK) wK (by omega) i).val + 1) + u := by
      unfold selS; rw [if_pos ht]
    have h1 := hρlt (selS u q (q + wK - ((tailIdx (q + wK) wK (by omega) i).val + 1))) (u + q)
      (by rw [hs]; omega) (by omega)
    omega
  · intro j
    exact (hpos _).le

end Bridge

end SkewRestorationBash
