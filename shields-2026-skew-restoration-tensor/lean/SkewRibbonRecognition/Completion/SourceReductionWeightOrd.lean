-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightPivot
import SkewRibbonRecognition.Completion.SourceReductionPivotTri
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime

/-!
# The pivot coordinates at an ordinary finer

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): at an ordinary finer, the row probes in the pivot coordinates `z_k = h_{r k + v}`
of `pivIdx` satisfy `G_k = a_k z_k + 𝓡_k` with `𝓡_k` involving only the earlier pivots and of
weight at most `k` (`ord_remainder_vars`, `ord_remainder_wdeg`), the coefficient `a_k` involving no
pivot letter (`ord_coeff_noPivot`) and nonzero (`ord_coeff_ne_zero`).  Solving successively,
`pivot_coordinates` gives polynomials `z_k(f)` of weighted degree at most `k` (doubled weights
`2 k`, with `f_k` of weight `k`) with `G_k = A f_k` in the coordinates.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing Finsupp SkewRibbonRecognition.Comparison Finset

section ord

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem ord_bounds : 0 < μ.period ∧ 0 ≤ (μ.width : ℤ) ∧ (μ.width : ℤ) < μ.period := by
  have d := ordinaryNativeData hl hc hph hW
  have := d.hv; have := d.hv0
  omega

/-- The coefficient `a_k` involves no pivot letter. -/
theorem ord_coeff_noPivot (M k : ℕ) (j : Fin M) :
    ∀ d ∈ (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) k).support,
      d (pivIdx μ.period μ.width j) = 0 := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hc' := pivIdx_coe hr hv0 j
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  refine vars_of_dh_zero (pivIdx μ.period μ.width j) ?_
  exact dh_rowk_coeff_zero (ordinaryNativeData hl hc hph hW) h0s hsv' hsB h0t htv' htC k _
    (ordWidth hl hc hph hW) (by rw [hc']; nlinarith) (by rw [hc']; nlinarith) rfl

/-- The coefficient `a_k` is nonzero. -/
theorem ord_coeff_ne_zero (k : ℕ) :
    pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) k ≠ 0 := by
  have hB : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := by
    intro h
    apply eHB hl hc hph hW
    rw [jtDet_hΛ_eq, h, map_zero]
  have hC' : jtDet hh (cutBm μ) (cutCm μ) ≠ 0 := by
    intro h
    apply eHC hl hc hph hW
    rw [jtDet_hΛ_eq, h, map_zero]
  have hWr : jtDet hh (cutBp μ) (cutCp μ t) *
          dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) -
        jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) *
          dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t)) ≠ 0 := by
    intro h
    apply pivot_not_dvd_wronskian hl hc hph hW
    rw [h]; exact dvd_zero _
  unfold pivotCoeff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hB))
    (pow_ne_zero _ hC')) hWr

/-- The remainder `𝓡_{k+1} = G_{k+1} - a_{k+1} z_k` (the pivots indexed from zero). -/
noncomputable def ordRem (M k : ℕ) : Lambda :=
  insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (k + 1) -
    pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) (k + 1) *
      hh (pivIdx μ.period μ.width k : ℕ+)

/-- The remainder involves only the earlier pivots. -/
theorem ord_remainder_vars (M : ℕ) (k : Fin M) :
    VarsLt (k : ℕ) (coord (fun j : Fin M => pivIdx μ.period μ.width j) (ordRem hl hc hph hW M k)) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  refine coord_varsLt _ (pivIdx_injective hr hv0 M) fun d hd j hj => ?_
  have hn := pivIdx_coe hr hv0 k
  have hm := pivIdx_coe hr hv0 j
  refine vars_of_dh_zero (pivIdx μ.period μ.width j) ?_ d hd
  exact pivot_remainder_zero_ord hl hc hph hW (k + 1) (by omega) (pivIdx μ.period μ.width k)
    (by rw [hn]; push_cast; ring) (j + 1) (by omega) (pivIdx μ.period μ.width j)
    (by rw [hm]; push_cast; ring)

omit hl hc hph hW in
theorem zdeg_wdeg {σ : Type*} {w w' : σ → ℕ} (h : ∀ n, w n ≤ w' n) {k : ℕ}
    {p : MvPolynomial σ ℚ} (hp : ZDeg w' (k : ℤ) p) : WDeg w k p :=
  fun d hd => by
    have := hp d hd
    have := weight_mono h d
    omega

/-- The remainder has weight at most `2 (k+1)`. -/
theorem ord_remainder_wdeg (M : ℕ) (k : Fin M) :
    WDeg (wsig (fun j : Fin M => pivIdx μ.period μ.width j) wPiv) (2 * ((k : ℕ) + 1))
      (ordRem hl hc hph hW M k) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hle := fun n => wsig_le_pivW hr hv0 hv (M := M) n
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  have hG : WDeg (wsig (fun j : Fin M => pivIdx μ.period μ.width j) wPiv) (2 * ((k : ℕ) + 1))
      (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (k + 1)) :=
    zdeg_wdeg hle (by
      have := insG_zdeg (ordinaryNativeData hl hc hph hW) h0s hsv' h0t htv' hsB htC (k + 1)
      exact_mod_cast this)
  have hpi := pivIdx_injective hr hv0 M
  have ha : WDeg (wsig (fun j : Fin M => pivIdx μ.period μ.width j) wPiv) 0
      (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) (k + 1)) := by
    intro d hd
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Nat.le_zero.2 (Finset.sum_eq_zero fun n hn => ?_)
    rw [wsig_other _ hpi wPiv (fun j hj => ?_)]
    · simp
    · subst hj
      exact (Finsupp.mem_support_iff.1 hn) (ord_coeff_noPivot hl hc hph hW M (k + 1) j d hd)
  have hz : WDeg (wsig (fun j : Fin M => pivIdx μ.period μ.width j) wPiv) (2 * ((k : ℕ) + 1))
      (hh (pivIdx μ.period μ.width k : ℕ+) : Lambda) := by
    rw [hh_pnat]
    have := WDeg.var (w := wsig (fun j : Fin M => pivIdx μ.period μ.width j) wPiv)
      (K := ℚ) (pivIdx μ.period μ.width k)
    rwa [wsig_pi _ hpi wPiv k] at this
  have := hG.sub (by simpa using ha.mul hz)
  exact this

/-- **`deg_f z_k ≤ k`.**  In the pivot coordinates, the successive affine solves
`z_k = (A f_k - 𝓡_k)/a_k` have solutions `q k`, of weight at most `2 (k+1)` (doubled weights; `f_k`
has weight `2 (k+1)`), satisfying `G_{k+1} = A f_k` in the coordinates. -/
theorem pivot_coordinates (M : ℕ) :
    ∃ q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda),
      (∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k)) ∧
      ∀ k : Fin M, MvPolynomial.aeval q
          (coord (fun j : Fin M => pivIdx μ.period μ.width j)
            (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (k + 1))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hpi := pivIdx_injective hr hv0 M
  have hunit : ∀ k : Fin M, IsUnit (algebraMap Lambda (FractionRing Lambda)
      (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
        ((k : ℕ) + 1))) := fun k =>
    (isUnit_iff_ne_zero).2 fun h => ord_coeff_ne_zero hl hc hph hW (k + 1)
      ((IsFractionRing.injective Lambda (FractionRing Lambda)) (by rw [h, map_zero]))
  obtain ⟨q, hqw, hqe⟩ := exists_solve (wPiv (M := M))
    (fun k => algebraMap Lambda (FractionRing Lambda)
      (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
        ((k : ℕ) + 1)))
    hunit (algebraMap Lambda (FractionRing Lambda)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
    (fun k => coord (fun j : Fin M => pivIdx μ.period μ.width j) (ordRem hl hc hph hW M k))
    (fun k => ord_remainder_vars hl hc hph hW M k)
    (fun k => coord_wdeg _ hpi wPiv (ord_remainder_wdeg hl hc hph hW M k))
  refine ⟨q, hqw, fun k => ?_⟩
  rw [← hqe k]
  congr 1
  have hdec : insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1) =
      pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
        ((k : ℕ) + 1) * hh (pivIdx μ.period μ.width k : ℕ+) + ordRem hl hc hph hW M k := by
    unfold ordRem; ring
  rw [hdec, map_add, map_mul, hh_pnat, coord_eq_cst _ hpi (fun d hd j => ord_coeff_noPivot hl hc hph hW M _ j d hd),
    cst_apply]
  congr 2
  unfold coord
  rw [MvPolynomial.aeval_X]
  exact coordFun_pi _ hpi k

end ord

end SkewRibbonRecognition
