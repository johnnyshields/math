-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/CurrentDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/CurrentDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/CurrentDegree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Comparison.RowMark
import SkewRibbonRecognition.Endpoints.LambdaBridge
import SkewRibbonPeriod.Empty.KappaLead
import SkewCofactorIndependence.OrdinaryReadings
import SkewRibbonRecognition.Endpoints.AllJ

/-!
# From the global scalar to the raised current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:activation`, the degree argument converting the
`𝒢_Q` comparison into `ph:current` through `ph:jacobi-current`).

Two connected sources with the same whole function `e` and the same span `S` have the same row
count, the same corner `κ = ∂_{h_S} e` and the same third term of `ph:jacobi-current` (`∂_{h_w} e`
at `w > 0`, the unit-cofactor sum at `w = 0`).  Equal global scalars therefore give
`κ ΔT_Q = e ∂_{h_S} ΔT_Q`.  The connected polynomial `e` is prime and does not divide its proper
corner `κ`, so `e ∣ ΔT_Q`.  A raised current has ordinary degree at most the row count, which is
the ordinary degree of `e`, so the quotient is a constant; its weight is the surplus `Q > 0`, so
it is zero.

* `totalDegree_schur`: the ordinary degree of `e` is the row count.
* `totalDegree_raisedTrace_le`: the ordinary degree of `T_Q` is at most the row count.
* `isWeightedHomogeneous_raisedTrace`: `T_Q` has weight `|e| + Q`.
* `schur_not_dvd_kappa`: `e ∤ κ`.
* `raisedTrace_eq_of_globalScalar_eq`: `𝒢_Q(E) = 𝒢_Q(U) ⟹ T_Q(E) = T_Q(U)`.
* `currentEq_of_globalScalar_eq`: the same on a landing, giving `ph:current`.
* `currentEq_of_rowMarks`: `ph:activation` at a horizontal row upper, including the genuine empty
  upper: by `ph:rectangular-splice` each global scalar is the two-copy function, so the whole-parent
  equality of the two-copy diagrams gives `ph:current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing MvPolynomial Matrix

variable {n : ℕ}

/-! ### Ordinary degrees -/

theorem totalDegree_hh_le (j : ℤ) : (hh j).totalDegree ≤ 1 := by
  rw [← Endpoints.complete_eq_hh]
  exact SkewCofactorIndependence.complete_totalDegree_le_one j

/-- A determinant whose row `i` has entries of ordinary degree at most `d i` has degree at most
`∑ d`. -/
theorem totalDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι Lambda) (d : ι → ℕ) (h : ∀ i j, (B i j).totalDegree ≤ d i) :
    B.det.totalDegree ≤ ∑ i, d i := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (B (σ i) i).totalDegree ≤ ∑ i, d (σ i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ i, d i := Equiv.sum_comp σ d

/-- **The ordinary degree of `e` is the row count.** -/
theorem totalDegree_schur (P : Profile n) : P.schur.totalDegree = n + 1 := by
  have e : (betaDiagramOf P).schur = P.schur := by
    unfold SkewCofactorIndependence.BetaDiagram.schur Profile.schur
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp [SkewCofactorIndependence.BetaDiagram.matrix, betaDiagramOf, Endpoints.complete_eq_hh]
  rw [← e, SkewCofactorIndependence.BetaDiagram.schur_totalDegree]

/-- **The ordinary degree of a raised current is at most the row count.** -/
theorem totalDegree_raisedTrace_le (P : Profile n) (Q : ℤ) :
    (raisedTrace P Q).totalDegree ≤ n + 1 := by
  unfold raisedTrace
  rw [trace_adjugate_mul_eq_sum]
  refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (jtMatrix P Q i j).totalDegree ≤ 1 := totalDegree_hh_le _
  have h2 : (cof (jtMatrix P 0) i j).totalDegree ≤ n := by
    rw [cof_eq_adjugate, adjugate_apply]
    have := totalDegree_det_le (updateRow (jtMatrix P 0) i (Pi.single j 1))
      (fun k => if k = i then 0 else 1) fun k l => by
        by_cases hk : k = i
        · subst hk
          rw [updateRow_self, if_pos rfl]
          by_cases hl : l = j
          · subst hl; simp
          · simp [Pi.single_eq_of_ne hl]
        · rw [updateRow_ne hk, if_neg hk]; exact totalDegree_hh_le _
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    rfl
  omega

/-! ### Weights over the integers -/

/-- The integer weight `h_k ↦ k`. -/
def zWeight : ℕ+ → ℤ := fun k => ((k : ℕ) : ℤ)

theorem isWeightedHomogeneous_zWeight {p : Lambda} {m : ℕ}
    (h : IsWeightedHomogeneous degWeight p m) : IsWeightedHomogeneous zWeight p (m : ℤ) := by
  intro d hd
  have := h hd
  rw [← this]
  simp only [Finsupp.weight_apply, Finsupp.sum, zWeight, degWeight, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

theorem isWeightedHomogeneous_hh_z (j : ℤ) : IsWeightedHomogeneous zWeight (hh j) j := by
  by_cases hj : j < 0
  · rw [show hh j = 0 by simp [hh, hj]]; exact isWeightedHomogeneous_zero ℚ _ _
  · have := isWeightedHomogeneous_zWeight (isWeightedHomogeneous_hh (not_lt.mp hj))
    rwa [Int.toNat_of_nonneg (not_lt.mp hj)] at this

theorem isWeightedHomogeneous_jtMatrix (P : Profile n) (Q : ℤ) (i j : Fin (n + 1)) :
    IsWeightedHomogeneous zWeight (jtMatrix P Q i j) (Q + P.xi i + -P.zeta j) := by
  have := isWeightedHomogeneous_hh_z (Q + P.xi i - P.zeta j)
  simpa [jtMatrix, sub_eq_add_neg] using this

/-- The weight `|e| = ∑ ξ - ∑ ζ` of the whole function. -/
def schurWeight (P : Profile n) : ℤ := ∑ i, P.xi i + ∑ j, -P.zeta j

theorem isWeightedHomogeneous_schur_z (P : Profile n) :
    IsWeightedHomogeneous zWeight P.schur (schurWeight P) := by
  rw [← det_jtMatrix_zero]
  exact Endpoints.isWeightedHomogeneous_det zWeight _ P.xi (fun j => -P.zeta j) fun i j => by
    simpa using isWeightedHomogeneous_jtMatrix P 0 i j

/-- **A raised current has weight `|e| + Q`.** -/
theorem isWeightedHomogeneous_raisedTrace (P : Profile n) (Q : ℤ) :
    IsWeightedHomogeneous zWeight (raisedTrace P Q) (schurWeight P + Q) := by
  unfold raisedTrace
  rw [trace_adjugate_mul_eq_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have hA : ∀ k l, IsWeightedHomogeneous zWeight (jtMatrix P 0 k l) (P.xi k + -P.zeta l) :=
    fun k l => by simpa using isWeightedHomogeneous_jtMatrix P 0 k l
  have hc := Endpoints.isWeightedHomogeneous_adjugate zWeight (jtMatrix P 0) P.xi
    (fun l => -P.zeta l) hA j i (P.zeta j) (by ring)
  rw [← cof_eq_adjugate] at hc
  have e : schurWeight P + Q = (Q + P.xi i + -P.zeta j)
      + (∑ k, Function.update P.xi i (P.zeta j) k + ∑ l, -P.zeta l) := by
    unfold schurWeight
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ring
  rw [e]
  exact (isWeightedHomogeneous_jtMatrix P Q i j).mul hc

/-! ### The corner -/

/-- The corner `κ = ∂_{h_S} e` is `± det` of the complementary minor of the top entry. -/
theorem kappa_eq_minor (P : Profile n) :
    dh (cornerIdx P) P.schur = (-1 : Lambda) ^ n *
      betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) :=
  SkewRibbonPeriod.pderiv_schur_top P (cornerIdx P) (by rw [cornerIdx_coe, P.zeta_last]; ring)

theorem kappa_ne_zero (P : Profile n) : dh (cornerIdx P) P.schur ≠ 0 := by
  rw [kappa_eq_minor]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (P.minor_ne_zero)

/-- **The connected polynomial `e` does not divide its proper corner `κ`.** -/
theorem schur_not_dvd_kappa (P : Profile n) : ¬ P.schur ∣ dh (cornerIdx P) P.schur := by
  rintro ⟨q, hq⟩
  have hk := kappa_ne_zero P
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hk (by rw [hq])
  have he0 : P.schur ≠ 0 := (barekatIrreducibility n P).ne_zero
  have h1 := congrArg MvPolynomial.totalDegree hq
  rw [totalDegree_mul_of_isDomain he0 hq0, totalDegree_schur] at h1
  have h2 : (dh (cornerIdx P) P.schur).totalDegree ≤ n := by
    rw [kappa_eq_minor]
    refine (totalDegree_mul _ _).trans ?_
    have hc : ((-1 : Lambda) ^ n).totalDegree = 0 := by
      rw [show ((-1 : Lambda) ^ n) = C ((-1 : ℚ) ^ n) by simp, totalDegree_C]
    rw [hc, zero_add]
    have := totalDegree_det_le (Matrix.of fun i j : Fin n => hh (P.xi i.succ - P.zeta j.castSucc))
      (fun _ => 1) fun i j => totalDegree_hh_le _
    simpa [betaDet] using this
  omega

/-! ### The degree argument -/

/-- **`ph:current` from the `𝒢_Q` comparison**, abstractly: from `κ ΔT = e ∂ΔT`, with `e`
prime, `e ∤ κ`, `ΔT` of ordinary degree at most that of `e` and of weight `|e| + Q`, `Q ≠ 0`,
the difference `ΔT` vanishes. -/
theorem eq_zero_of_kappa_mul (e κ T : Lambda) (D : Derivation ℚ Lambda Lambda) (he : Prime e)
    (hκ : ¬ e ∣ κ) (hrel : κ * T = e * D T) (hdeg : T.totalDegree ≤ e.totalDegree) {W Q : ℤ}
    (heW : IsWeightedHomogeneous zWeight e W) (hTW : IsWeightedHomogeneous zWeight T (W + Q))
    (hQ : Q ≠ 0) : T = 0 := by
  have hdvd : e ∣ κ * T := ⟨D T, hrel⟩
  obtain ⟨q, rfl⟩ := (he.dvd_or_dvd hdvd).resolve_left hκ
  by_contra hT
  have hq0 : q ≠ 0 := by rintro rfl; exact hT (mul_zero e)
  have he0 : e ≠ 0 := he.ne_zero
  rw [totalDegree_mul_of_isDomain he0 hq0] at hdeg
  have hq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hW : IsWeightedHomogeneous zWeight (e * q) (W + 0) := by
    rw [hq]
    exact heW.mul (isWeightedHomogeneous_C zWeight _)
  exact hQ (by linarith [hW.inj_right hT hTW])

theorem cornerIdx_eq {n n' : ℕ} {P : Profile n} {P' : Profile n'} (h : P.xi 0 = P'.xi 0) :
    cornerIdx P = cornerIdx P' := by
  apply PNat.coe_injective
  have := cornerIdx_coe P
  have := cornerIdx_coe P'
  omega

/-- **`ph:current` from the `𝒢_Q` comparison.**  Two profiles with the same whole function and
the same span `S`, at `Q = S - w` with `0 ≤ w < S`: equal global scalars give equal raised
currents. -/
theorem raisedTrace_eq_of_globalScalar_eq {n n' : ℕ} (P : Profile n) (P' : Profile n')
    (hS : P.xi 0 = P'.xi 0) (he : P.schur = P'.schur) (w : ℕ) (hw : (w : ℤ) < P.xi 0)
    (hG : globalScalar P (P.xi 0 - w) = globalScalar P' (P.xi 0 - w)) :
    raisedTrace P (P.xi 0 - w) = raisedTrace P' (P.xi 0 - w) := by
  obtain rfl : n = n' := by
    have := congrArg MvPolynomial.totalDegree he
    rw [totalDegree_schur, totalDegree_schur] at this
    omega
  have hc := cornerIdx_eq hS
  set Q := P.xi 0 - w with hQ
  -- the third term of `ph:jacobi-current` is common
  have hthird : trace (adjugate (jtMatrix P 0) * (jtMatrix P Q).map (dh (cornerIdx P)))
      = trace (adjugate (jtMatrix P' 0) * (jtMatrix P' Q).map (dh (cornerIdx P'))) := by
    rcases Nat.eq_zero_or_pos w with rfl | hwp
    · have e1 : jtMatrix P Q = jtMatrix P (P.xi 0) := by rw [hQ]; simp
      have e2 : jtMatrix P' Q = jtMatrix P' (P'.xi 0) := by rw [hQ, hS]; simp
      rw [e1, e2, unit_cofactor_sum P, unit_cofactor_sum P', he, hc]
    · have e1 := jtMatrix_map_dh_raised P ⟨w, hwp⟩ Q hQ
      have e2 := jtMatrix_map_dh_raised P' ⟨w, hwp⟩ Q (by rw [hQ, hS]; rfl)
      rw [e1, e2, ← derivation_det_eq_trace, ← derivation_det_eq_trace, det_jtMatrix_zero,
        det_jtMatrix_zero, he]
  have j1 := jacobi_current_profile P Q
  have j2 := jacobi_current_profile P' Q
  rw [← hthird] at j2
  rw [← he, ← hc] at j2
  have hrel : dh (cornerIdx P) P.schur * (raisedTrace P Q - raisedTrace P' Q)
      = P.schur * dh (cornerIdx P) (raisedTrace P Q - raisedTrace P' Q) := by
    rw [map_sub]; linear_combination hG - j1 + j2
  have hirr : Irreducible P.schur := barekatIrreducibility n P
  have hW : schurWeight P = schurWeight P' := by
    have h1 := isWeightedHomogeneous_schur_z P
    have h2 := isWeightedHomogeneous_schur_z P'
    rw [← he] at h2
    exact h1.inj_right hirr.ne_zero h2
  have hT := (isWeightedHomogeneous_raisedTrace P Q).sub
    (hW ▸ isWeightedHomogeneous_raisedTrace P' Q)
  have h0 := eq_zero_of_kappa_mul P.schur _ _ (dh (cornerIdx P)) hirr.prime
    (schur_not_dvd_kappa P) hrel (by
      rw [totalDegree_schur]
      exact (totalDegree_sub _ _).trans (max_le (totalDegree_raisedTrace_le P Q)
        (totalDegree_raisedTrace_le P' Q)))
    (isWeightedHomogeneous_schur_z P) hT (by omega)
  exact sub_eq_zero.mp h0

/-- The global scalar `𝒢_Q` of a connected diagram. -/
noncomputable def diagramGlobalScalar (D : Diagram) (Q : ℤ) : Lambda :=
  globalScalar (cellProfile D).2 Q

/-- **`ph:current` on a landing, from the `𝒢_Q` comparison.**  The sources `E` and `U` of a
landing have the same whole function and span, so equal global scalars at `Q = S - w` give the
current equality. -/
theorem currentEq_of_globalScalar_eq (L : LandingData)
    (hG : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q) : CurrentEq L := by
  have hE : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hU : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hU] at hs
  have hspan : span L.E = span L.U := by
    unfold LandingData.E LandingData.U
    rw [← Nat.cast_inj (R := ℤ), MarkedInner.span_compose L.connV L.legal,
      MarkedInner.span_compose L.connV' L.legal, L.span_eq]
  have hxE := span_eq_xi_zero hE
  have hxU := span_eq_xi_zero hU
  have hS : (cellProfile L.E).2.xi 0 = (cellProfile L.U).2.xi 0 := by
    rw [← hxE, ← hxU, hspan]
  have hQ : L.Q = (cellProfile L.E).2.xi 0 - L.w := by
    unfold LandingData.Q LandingData.S; rw [hxE]
  have hw : (L.w : ℤ) < (cellProfile L.E).2.xi 0 := by
    have h1 := L.w_lt
    obtain ⟨hr, hsp⟩ := period_span L.legal
    have : (span L.μ.E : ℤ) ≤ span L.E := by
      unfold LandingData.E
      rw [MarkedInner.span_compose L.connV L.legal]
      have := L.span_ge
      nlinarith [L.legal.period_pos]
    omega
  unfold CurrentEq diagramRaisedTrace
  unfold diagramGlobalScalar at hG
  rw [hQ] at hG ⊢
  exact raisedTrace_eq_of_globalScalar_eq _ _ hS hs L.w hw hG

/-- **`ph:activation` at a horizontal row upper.**  Let `ω`, `ω'` be legal horizontal row marks of
case (a) and the original width `w` on the sources `E` and `U` of a landing (`w = 0` is the genuine
empty upper).  The whole-parent equality `s_{Row₂ ∘_ω E} = s_{Row₂ ∘_{ω'} U}` gives `ph:current`. -/
theorem currentEq_of_rowMarks (L : LandingData) {ω ω' : MarkedInner} (hrow : IsRowMark ω)
    (hrow' : IsRowMark ω') (hl : ω.IsLegal) (hl' : ω'.IsLegal) (hc : ω.case = .a)
    (hc' : ω'.case = .a) (hE : ω.E = L.E) (hU : ω'.E = L.U) (hw : ω.width = L.w)
    (hw' : ω'.width = L.w) (hparent : cellSchur (twoCopy ω) = cellSchur (twoCopy ω')) :
    CurrentEq L := by
  refine currentEq_of_globalScalar_eq L ?_
  have hEc : IsConnectedSkew ω.E := hl.1.1
  have hUc : IsConnectedSkew ω'.E := hl'.1.1
  have h1 := cellSchur_twoCopy_of_rowMark hrow hl hc hEc (P := (cellProfile ω.E).2) rfl
  have h2 := cellSchur_twoCopy_of_rowMark hrow' hl' hc' hUc (P := (cellProfile ω'.E).2) rfl
  have hspan : span L.E = span L.U := by
    unfold LandingData.E LandingData.U
    rw [← Nat.cast_inj (R := ℤ), MarkedInner.span_compose L.connV L.legal,
      MarkedInner.span_compose L.connV' L.legal, L.span_eq]
  rw [hparent, h2] at h1
  unfold diagramGlobalScalar LandingData.Q LandingData.S
  rw [hE, hw] at h1
  rw [hU, hw', ← hspan] at h1
  exact h1.symm

end SkewRibbonRecognition.Comparison
