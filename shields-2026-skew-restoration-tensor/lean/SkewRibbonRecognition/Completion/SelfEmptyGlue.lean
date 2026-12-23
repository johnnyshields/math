-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyGlue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyGlue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyGlue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyActive
import SkewRibbonRecognition.Completion.SelfEmptyEndpoint

/-!
# The empty-finer reader

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": at a
self-rotational empty finer, equal whole global contractions of `E = V ∘ J` and `U = V' ∘ J` give
the entire endpoint product `L_V R_V = L_{V'} R_{V'}` whenever one of the two readers exists
(`selfEmpty_core`).

The proof assembles the whole chain: the native chart of `J` (`diagram_chart`), the global scalar
in the chart alphabet (`scalar_phi_form`), independence of the chart coordinates over
`ℚ[φ]`, the extraction from independent coordinates (`selfEmpty_of_active`), injectivity of
`ψ : h_n ↦ φ_n` on the letters `h_1, …, h_M` (`psi_injOn`), and the endpoint product from its
coefficient sums (`endpointProductEq_of_sums`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

theorem chartRec_trunc {r L : ℕ} {C D : Finset ℕ} {h φ : ℕ → FractionRing Lambda}
    {g q : ℕ → ℕ → FractionRing Lambda} (hr : 0 < r)
    (hrec : ChartRecurrence r L C D h φ g q) :
    ChartRecurrence r L C D h (fun j => if j ≤ L then φ j else 0) g q := by
  intro n hn1 hn
  rw [hrec n hn1 hn]
  congr 1
  unfold chartQ
  have hdiv : n / r ≤ L := by
    have : n < r * (L + 1) := by omega
    have := (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact this)
    omega
  by_cases hd : r ∣ n
  · rw [if_pos hd, if_pos hd]; simp only [if_pos hdiv]
  · rw [if_neg hd, if_neg hd]

set_option maxHeartbeats 3200000 in
theorem selfEmpty_core {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hW : μ.W = ∅)
    {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hspan : span V = span V') {t : ℤ × ℤ} (ht : μ.E = translate t (rotate μ.E)) {w : ℕ}
    (hw0 : 0 < w) (hw : w < span μ.E)
    (hG : diagramGlobalScalar (μ.compose V) ((span V : ℤ) * μ.period - w) =
      diagramGlobalScalar (μ.compose V') ((span V : ℤ) * μ.period - w))
    (hreader : span μ.E - w ∈ chartD μ.E ∨
      ∃ d ∈ chartD μ.E, ∃ c ∈ chartC μ.E, span μ.E ∣ w + d + c) :
    EndpointProductEq V V' := by
  classical
  have hph : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hJ : IsConnectedSkew μ.E := hl.1.1
  set M := span V with hM
  set N := 2 * M with hN
  obtain ⟨g, φ0, q, hrec0, hind0⟩ := diagram_chart hJ N
  have hper : (μ.period : ℤ) = (span μ.E : ℤ) := empty_period_eq hW hl hc
  have hr : 0 < span μ.E := by have := (period_span hl).1; omega
  have hrec0' : ChartRecurrence (span μ.E) N (chartC μ.E) (chartD μ.E)
      (fun n => hΛ (n : ℤ)) φ0 g q := hrec0
  set φ : ℕ → FractionRing Lambda := fun j => if j ≤ N then φ0 j else 0 with hφ
  have hrec : ChartRecurrence (span μ.E) N (chartC μ.E) (chartD μ.E)
      (fun n => hΛ (n : ℤ)) φ g q := chartRec_trunc hr hrec0'
  have hind : AlgebraicIndependent ℚ (chartCoords N (chartC μ.E) (chartD μ.E) φ g q) := by
    have : chartCoords N (chartC μ.E) (chartD μ.E) φ g q =
        chartCoords N (chartC μ.E) (chartD μ.E) φ0 g q := by
      funext p
      rcases p with p | k
      · rfl
      · simp only [chartCoords, Sum.elim_inr, hφ]
        rw [if_pos (by have := k.2; omega)]
    rw [this]; exact hind0
  have hind2 := (AlgebraicIndependent.sumElim_iff).mp hind
  set Fsub : Subalgebra ℚ (FractionRing Lambda) :=
    Algebra.adjoin ℚ (Set.range fun k : Fin N => φ ((k : ℕ) + 1)) with hFsub
  have hmemφ : ∀ j, 1 ≤ j → j ≤ N → φ j ∈ Fsub := fun j h1 h2 =>
    Algebra.subset_adjoin ⟨⟨j - 1, by omega⟩, by simp only; congr 1; omega⟩
  let ΦF : ℕ → Fsub := fun j =>
    if h0 : j = 0 then 1 else if h : j ≤ N then ⟨φ j, hmemφ j (by omega) h⟩ else 0
  have hΦF : ∀ j, algebraMap Fsub (FractionRing Lambda) (ΦF j) = chartPhi φ j := by
    intro j
    by_cases h0 : j = 0
    · simp [ΦF, h0, chartPhi]
    · by_cases hj : j ≤ N
      · simp [ΦF, h0, hj, chartPhi]
      · have : φ j = 0 := by simp [hφ, hj]
        simp [ΦF, h0, hj, chartPhi, this]
  let ψF : Lambda →ₐ[ℚ] Fsub := MvPolynomial.aeval fun n : ℕ+ => ΦF n
  have hψ : ∀ p : Lambda, algebraMap Fsub (FractionRing Lambda) (ψF p) =
      psiOf (chartPhi φ) p := by
    intro p
    have : (Fsub.val : Fsub →ₐ[ℚ] FractionRing Lambda).comp ψF = psiOf (chartPhi φ) := by
      refine MvPolynomial.algHom_ext fun n => ?_
      simp only [AlgHom.comp_apply, ψF, psiOf, MvPolynomial.aeval_X]
      exact hΦF n
    exact congrFun (congrArg DFunLike.coe this) p
  have hscV := scalar_phi_form hl hc hph hW hV ht hw0 hw hrec (by omega)
  have hscV' := scalar_phi_form hl hc hph hW hV' ht hw0 hw hrec (by rw [← hspan]; omega)
  have hdN : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
        (eCM_cardH hl hc hph V)).det =
      (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V') rfl
        (eCM_cardH hl hc hph V')).det := by
    unfold natN
    rw [det_jtMat, det_jtMat]
    have hsp' : span V = span V' := hspan
    rw [hsp']
  have hdNne : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
        (eCM_cardH hl hc hph V)).det ≠ 0 :=
    nat_det_ne (ordinaryNativeDataH hl hc hph) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph)
  rw [← hdN] at hscV'
  rw [← hspan] at hscV'
  have hS : ∑ i ∈ range M, ∑ j ∈ range M,
        psiOf (chartPhi φ) (diagramAdj V ((M : ℤ) - i) 0) *
          kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (M - i) (M - j) *
          psiOf (chartPhi φ) (diagramAdj V M j) =
      ∑ i ∈ range M, ∑ j ∈ range M,
        psiOf (chartPhi φ) (diagramAdj V' ((M : ℤ) - i) 0) *
          kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (M - i) (M - j) *
          psiOf (chartPhi φ) (diagramAdj V' M j) := by
    have := congrArg (algebraMap Lambda (FractionRing Lambda)) hG
    rw [hscV, hscV'] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 hdNne) this
  -- the coefficient array
  let a : ℕ → ℕ → Lambda := fun i j =>
    diagramAdj V ((M : ℤ) - i) 0 * diagramAdj V M j -
      diagramAdj V' ((M : ℤ) - i) 0 * diagramAdj V' M j
  let c : ℕ → ℕ → Fsub := fun i j => ψF (a i j)
  let x : ActiveIdx (chartD μ.E) (chartC μ.E) N → FractionRing Lambda := fun p =>
    Sum.elim (fun u => g u.1 p.2) (fun u => q u.1 p.2) p.1
  have hx : AlgebraicIndependent Fsub x := hind2.2
  have hΦfun : (fun k => algebraMap Fsub (FractionRing Lambda) (ΦF k)) = chartPhi φ :=
    funext hΦF
  have hqx : ∀ d ∈ chartD μ.E, ∀ j ≤ N, qAct (chartD μ.E) (chartC μ.E) N x d j = q d j := by
    intro d hd j hj
    unfold qAct; rw [dif_pos ⟨hd, hj⟩]; rfl
  have hgx : ∀ c' ∈ chartC μ.E, ∀ j ≤ N, gAct (chartD μ.E) (chartC μ.E) N x c' j = g c' j := by
    intro c' hc' j hj
    unfold gAct; rw [dif_pos ⟨hc', hj⟩]; rfl
  have hid : ∑ i ∈ range M, ∑ j ∈ range M, algebraMap Fsub (FractionRing Lambda) (c i j) *
      kerC (span μ.E) w (chartD μ.E) (chartC μ.E)
        (fun k => algebraMap Fsub (FractionRing Lambda) (ΦF k))
        (qAct (chartD μ.E) (chartC μ.E) N x) (gAct (chartD μ.E) (chartC μ.E) N x)
        (M - i) (M - j) = 0 := by
    rw [hΦfun]
    have h1 : ∀ i j, kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ)
        (qAct (chartD μ.E) (chartC μ.E) N x) (gAct (chartD μ.E) (chartC μ.E) N x) (M - i) (M - j) =
        kerC (span μ.E) w (chartD μ.E) (chartC μ.E) (chartPhi φ) q g (M - i) (M - j) := by
      intro i j
      have hi : (M - i) + (M - j) ≤ N := by omega
      exact kerC_congr _ _ _ _ _ _ _ _ _ _ _ (fun d hd k hk => hqx d hd k (by omega))
        (fun c' hc' k hk => hgx c' hc' k (by omega)) hr
    simp only [h1]
    have h2 : ∀ i j, algebraMap Fsub (FractionRing Lambda) (c i j) =
        psiOf (chartPhi φ) (diagramAdj V ((M : ℤ) - i) 0) * psiOf (chartPhi φ) (diagramAdj V M j) -
        psiOf (chartPhi φ) (diagramAdj V' ((M : ℤ) - i) 0) *
          psiOf (chartPhi φ) (diagramAdj V' M j) := by
      intro i j
      simp only [c, a, hψ, map_sub, map_mul]
    have h3 := sub_eq_zero.mpr hS
    simp only [← Finset.sum_sub_distrib] at h3
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h2]; ring
  have hDb : ∀ d ∈ chartD μ.E, 0 < d ∧ d < span μ.E := fun d hd => by
    have := Finset.mem_Ioo.mp (Finset.mem_sdiff.mp hd).1; exact this
  have hext : ∀ K' : ℕ, K' + 2 ≤ 2 * M →
      ∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K' then
        algebraMap Fsub (FractionRing Lambda) (c i j) else 0) = 0 := fun K' hK =>
    selfEmpty_of_active (chartD μ.E) (chartC μ.E) N hr hw0 hw hDb (chartC_bounds hJ)
      (le_refl _) ΦF c x hx hid hreader hK
  have hΦ0 : chartPhi φ 0 = 1 := by simp [chartPhi]
  have hindM : AlgebraicIndependent ℚ (fun k : Fin M => chartPhi φ ((k : ℕ) + 1)) := by
    have h1 := hind2.1.comp (fun k : Fin M => (⟨k, by have := k.2; omega⟩ : Fin N))
      (fun a b hab => Fin.ext (by simpa using hab))
    convert h1 using 1
    funext k
    simp [chartPhi]
  have hmemV : ∀ i j, a i j ∈ lowLetters M := by
    intro i j
    have h1 := diagramAdj_mem hV ((M : ℤ) - i) 0
    have h2 := diagramAdj_mem hV (M : ℤ) j
    have h3 := diagramAdj_mem hV' ((M : ℤ) - i) 0
    have h4 := diagramAdj_mem hV' (M : ℤ) j
    rw [← hspan] at h3 h4
    exact (lowLetters M).sub_mem ((lowLetters M).mul_mem h1 h2) ((lowLetters M).mul_mem h3 h4)
  refine endpointProductEq_of_sums hV hV' hspan (fun K => ?_)
  by_cases hK : K + 2 ≤ 2 * M
  · have h5 := hext K hK
    have h6 : algebraMap Fsub (FractionRing Lambda) (∑ i ∈ range M, ∑ j ∈ range M,
        (if i + j = K then c i j else 0)) = 0 := by
      rw [map_sum]
      simpa [apply_ite (algebraMap Fsub (FractionRing Lambda))] using h5
    have h7 : (∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then c i j else 0)) = 0 :=
      Subtype.ext (by simpa using h6)
    have h8 : psiOf (chartPhi φ) (∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then a i j else 0))
        = 0 := by
      rw [← hψ]
      have h9 : ψF (∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then a i j else 0)) =
          ∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then c i j else 0) := by
        simp only [map_sum, apply_ite ψF, map_zero]
        rfl
      rw [h9, h7, map_zero]
    have hmemS : (∑ i ∈ range M, ∑ j ∈ range M, (if i + j = K then a i j else 0)) ∈
        lowLetters M :=
      (lowLetters M).sum_mem fun i _ => (lowLetters M).sum_mem fun j _ => by
        split_ifs
        · exact hmemV i j
        · exact Subalgebra.zero_mem _
    exact psi_injOn (chartPhi φ) hΦ0 hindM hmemS (Subalgebra.zero_mem _) (by rw [h8, map_zero])
  · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega

end SkewRibbonRecognition
