-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagInduct
import SkewRibbonRecognition.Completion.SourceReductionTagCoord
import SkewRibbonRecognition.Completion.SourceReductionTagProbe
import SkewRibbonRecognition.Completion.SourceReductionWeightOrd
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeffRow

/-!
# The second bound of `rt:principal-pivot-budget` at an ordinary finer

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`): for the tag letter `t_* = r L_0 + e`, `v < e < v + r`, which is not a
pivot and lies above every entry difference of the local blocks, the compensated derivative of
every pivot coordinate along `t_*` satisfies `deg_f ∂_{t_*} z_k ≤ k - L_0 - 1`
(`ord_tag_bound`, in doubled weights `wPiv k - 2 L_0 - 2`).  The local factors `A`, `a_k` are fixed
by `∂_{t_*}` (`dh_pivotCoeff_tag`); the direct term is `insG_dh_tag_zdeg`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison Finset

section tagOrd

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

/-- The coordinate map respects integer weight bounds. -/
theorem coord_zdeg {M : ℕ} (π : Fin M → ℕ+) (wf : Fin M → ℕ) {c : ℤ} {p : Lambda}
    (hp : ZDeg (wsig π wf) c p) : ZDeg wf c (coord π p) := by
  have hq : ∀ n, WDeg wf (wsig π wf n) (coordFun π n) := by
    intro n
    by_cases h : ∃ j, π j = n
    · have h1 : coordFun π n = MvPolynomial.X h.choose := by
        unfold coordFun; rw [dif_pos h]
      have h2 : wsig π wf n = wf h.choose := by
        unfold wsig; rw [dif_pos h]
      rw [h1, h2]
      exact WDeg.var _
    · have h1 : coordFun π n =
          MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
        unfold coordFun; rw [dif_neg h]
      have h2 : wsig π wf n = 0 := by
        unfold wsig; rw [dif_neg h]
      rw [h1, h2]
      exact WDeg.const _
  exact ZDeg.aeval_gen hp (coordFun π) hq

include hl hc hph hW in
/-- **The local factors are fixed by the tag.** -/
theorem dh_local_tag (n : ℕ+) (hnbig : (μ.period : ℤ) < n) :
    dh n (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) = 0 ∧
    dh n (jtDet hh (cutBp μ) (cutCp μ t)) = 0 ∧ dh n (jtDet hh (cutBm μ) (cutCm μ)) = 0 := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  refine ⟨dh_jtDet_zero n _ _ fun b hb c hc' => ?_, dh_jtDet_zero n _ _ fun b hb c hc' => ?_,
    dh_jtDet_zero n _ _ fun b hb c hc' => ?_⟩
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · rcases Finset.mem_insert.1 hc' with rfl | hc'
      · omega
      · have := (hdat.hp' c hc').1; omega
    · have := (hdat.hp b hb).2
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · omega
      · have := (hdat.hp' c hc').1; omega
  · have := (hdat.hp b hb).2; have := (hdat.hp' c hc').1; omega
  · have := (hdat.hm b hb).2; have := (hdat.hm' c hc').1; omega

include hl hc hph hW in
theorem dh_pivotCoeff_tag (n : ℕ+) (hnbig : (μ.period : ℤ) < n) (k : ℕ) :
    dh n (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) k) = 0 := by
  obtain ⟨hA, hB, hC⟩ := dh_local_tag hl hc hph hW n hnbig
  have hdA : dh n (dh (ordWidth hl hc hph hW)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) = 0 := by
    rw [dh_comm, hA, map_zero]
  have hdB : dh n (dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t))) = 0 := by
    rw [dh_comm, hB, map_zero]
  unfold pivotCoeff
  simp [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hC, hdA, hdB]

include hl hc hph hW in
/-- **The second bound of `rt:principal-pivot-budget`.**  For the tag letter
`n = r L_0 + e`, `0 < L_0`, `v < e < v + r`, every pivot coordinate `q k` (a solution of
`G_{k+1} = A f_k` of weight `deg_f z_k ≤ k + 1`) has compensated tag derivative of doubled weight at
most `wPiv k - 2 L_0 - 2`, i.e. `deg_f ∂_n z ≤ k - L_0` for the pivot of index `k + 1`. -/
theorem ord_tag_bound {M : ℕ} {L0 e : ℤ} (hL : 0 < L0) (he1 : (μ.width : ℤ) < e)
    (he2 : e < μ.width + μ.period) (n : ℕ+) (hn : (n : ℤ) = μ.period * L0 + e)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqe : ∀ k : Fin M, MvPolynomial.aeval q
      (coord (fun j : Fin M => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k) :
    ∀ k : Fin M, ZDeg (wPiv (M := M)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hpi := pivIdx_injective hr hv0 M
  have hnbig : (μ.period : ℤ) < n := by
    rw [hn]; nlinarith
  have hnpiv : ∀ j : Fin M, pivIdx μ.period μ.width j ≠ n := by
    intro j hj
    have h1 := pivIdx_coe hr hv0 j
    rw [hj] at h1
    have h2 : (μ.period : ℤ) * (((j : ℕ) : ℤ) + 1 - L0) = e - μ.width := by nlinarith
    by_cases hm : ((j : ℕ) : ℤ) + 1 - L0 ≤ 0
    · nlinarith
    · push Not at hm
      nlinarith
  obtain ⟨hA, hB, hC⟩ := dh_local_tag hl hc hph hW n hnbig
  set π : Fin M → ℕ+ := fun j => pivIdx μ.period μ.width j with hπ
  have hdec : ∀ k : Fin M, insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      ((k : ℕ) + 1) = pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
        (ordWidth hl hc hph hW) ((k : ℕ) + 1) * hh (pivIdx μ.period μ.width k : ℕ+) +
      ordRem hl hc hph hW M k := fun k => by unfold ordRem; ring
  refine dD_tag_bound n L0
    (fun k => coord π (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      ((k : ℕ) + 1)))
    (fun k => coord π (ordRem hl hc hph hW M k))
    (fun k => algebraMap Lambda (FractionRing Lambda)
      (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
        ((k : ℕ) + 1)))
    (fun k => ?_) (fun k => ?_) (fun k => ord_remainder_vars hl hc hph hW M k)
    (fun k => coord_wdeg π hpi wPiv (ord_remainder_wdeg hl hc hph hW M k))
    q hqw _ ?_ hqe (fun k => ?_)
  · exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2
      (ord_coeff_ne_zero hl hc hph hW ((k : ℕ) + 1))
  · show coord π _ = _
    rw [hdec k, map_add, map_mul, hh_pnat,
      coord_eq_cst π hpi (fun d hd j => ord_coeff_noPivot hl hc hph hW M ((k : ℕ) + 1) j d hd),
      cst_apply]
    congr 2
    unfold coord
    rw [MvPolynomial.aeval_X]
    exact coordFun_pi π hpi k
  · rw [dK_alg, hA, map_zero]
  · have h1 : dD n (coord π (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
        ((k : ℕ) + 1))) = coord π (dh n (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t)
          (cutCm μ) s t ((k : ℕ) + 1))) := dD_coord π n hnpiv _
    show ZDeg _ _ (MvPolynomial.aeval q (dD n (coord π _)))
    rw [h1]
    have h2 := insG_dh_tag_zdeg hdat h0s hsv' hsB h0t htv' htC ((k : ℕ) + 1) hL he1 n hn
    have h3 : ZDeg (wsig π wPiv) (2 * (((k : ℕ) + 1 : ℕ) : ℤ) - 2 * L0 - 2)
        (dh n (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
          ((k : ℕ) + 1))) := by
      intro d hd
      have := h2 d hd
      have hle := weight_mono (fun m => wsig_le_pivW hr hv0 hv (M := M) m) d
      have : (Finsupp.weight (wsig π wPiv) d : ℤ) ≤ Finsupp.weight (pivW μ.period μ.width) d := by
        exact_mod_cast hle
      omega
    have h4 := ZDeg.aeval_gen (coord_zdeg π wPiv h3) q hqw
    have e : (2 * (((k : ℕ) + 1 : ℕ) : ℤ) - 2 * L0 - 2) = (wPiv k : ℤ) - 2 * L0 - 2 := by
      unfold wPiv; push_cast; ring
    rw [e] at h4
    exact h4

end tagOrd

end SkewRibbonRecognition
