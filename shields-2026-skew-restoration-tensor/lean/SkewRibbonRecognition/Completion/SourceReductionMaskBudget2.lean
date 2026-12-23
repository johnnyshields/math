-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionKernelDiv
import SkewRibbonRecognition.Completion.SourceReductionGoodSubst
import SkewRibbonRecognition.Completion.SourceReductionTagTop
import SkewRibbonRecognition.Completion.SourceReductionBudgetLocal

/-!
# The normalized mask budget

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget", `rt:principal-mask-budget`): for the cleared restoration kernel `ℓ̃_x K_Q ũ_y` of the
native matrix `N`, the part of exact `f`-weight `q + d` of its compensated derivative along the tag
`t_* = r L₀ + 2v - w`, in the pivot coordinates, is `C^{2M}` times a polynomial `W` whose
coefficients satisfy `[f^ν] W ∈ A^{|ν|} C^{-(q+d)} 𝒪` (`mask_budget_cleared`).  Dividing by
`(det N)² = B^{2M+2} C^{2M}` and multiplying by the normalization `(BC)^q` gives
`[f^ν] Top ∂ 𝒫_{xy} ∈ A^{|ν|} C^{-d} 𝒪` for the `𝒪`-unit `B`.

The proof is the chain: the part of weight `q + d` of the compensated derivative is the evaluation
at the leading pivots of the part of weight `q + d` of the direct derivative (`ztop_dD_substΨ`);
that part is the sum over marked vertices of the leading form of a row, of `∂ K`, and of a column
(`ztop_dh_kernelNum`); each leading form of a row or a column is `C^M` times a polynomial of the
marked block (`ellNum_top_div`, `uNum_top_div`, from `ztop_adjugate_native_BC`); and a homogeneous
polynomial of the moments evaluated at good leading pivots is good (`good_aeval_qTop`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section maskbudget

/-- A factor of pivot weight zero passes through the leading form. -/
theorem ztop_mul_weightZero {σ K : Type*} [CommRing K] {w : σ → ℕ} (k : ℤ)
    {c : MvPolynomial σ K} (hc : ZDeg w 0 c) (p : MvPolynomial σ K) :
    ztop w k (c * p) = c * ztop w k p := by
  classical
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal d,
      c.coeff x.1 * (ztop w k p).coeff x.2 =
        if (Finsupp.weight w d : ℤ) = k then c.coeff x.1 * p.coeff x.2 else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop]
    by_cases hx1 : c.coeff x.1 = 0
    · simp [hx1]
    · have h1 := hc x.1 (MvPolynomial.mem_support_iff.2 hx1)
      have h0 : (Finsupp.weight w x.1 : ℤ) = 0 := by
        have : (0 : ℤ) ≤ Finsupp.weight w x.1 := by positivity
        omega
      have hw : (Finsupp.weight w x.2 : ℤ) = Finsupp.weight w d := by
        rw [← hx, map_add]; push_cast; omega
      rw [hw]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (M : ℕ)
  (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
  (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)

variable {xs ys : m → ℕ} (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v) (hw0 : 0 ≤ w)
  (hwv : w < v) (hxs : ∀ x, xs x ≤ M) (hys : ∀ y, ys y ≤ M) (n : ℕ+) (L0 : ℤ) (hL : 0 < L0)
  (hn : (n : ℤ) = r * L0 + 2 * v - w)

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **The normalized mask budget, cleared of denominators** (`rt:principal-mask-budget`). -/
theorem mask_budget_cleared [CharZero (FractionRing Lambda)] {O : Subring (FractionRing Lambda)}
    {A : FractionRing Lambda} (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (hCd : ZDeg (pivW r v) 0 (jtDet hh Bm Cm))
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (q j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD n (q j)))
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm))
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (q j))))
    (x y : m) (Kq : ℕ) (hKq : (Kq : ℤ) = M + xs x - ys y - L0) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin M => pivIdx r v j) q
            (kernelNum (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)
              (nativeQΛ r t (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI ys)
              (nativePΛ r s (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC xs)
              (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det
              (nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys) x y))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm ^ (2 * M))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm)) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  classical
  have hv0 := d.hv0
  have hv := d.hv
  have hpos := pot_orderEmb_eq d hr (2 * M + 1) hI hC
  have hIb := chain_labels_bounds_gen hv0 hv hr d.hp d.hm M
  have hCb := chain_labels_bounds_gen hv0 hv hr d.hp' d.hm' M
  have G := nativeGraded (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys hr hv0 hv hs0 hs ht0 ht hw0 hwv M
    hIb hCb hxs hys hpos n L0 hL hn
  have hsum : ∑ a, nGamma (v := v) M hC a = ∑ a, nRho (v := v) M hI a :=
    Finset.sum_congr rfl fun a _ => (nRho_eq_nGamma d hr M hI hC a).symm
  have hadj : ∀ c i : Fin k, ∃ E : Lambda,
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) % 2 = 0 →
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) % 2 = 0 →
      ztop (pivW r v)
        (pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) -
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i))
        ((Matrix.adjugate (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) c i) = jtDet hh Bm Cm ^ M * E := by
    intro c i
    by_cases hci : pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) % 2 = 0 ∧
        pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) % 2 = 0
    · refine ⟨(Matrix.adjugate (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
        (nTop (v := v) M hI hC))) ⟨c, hci.1⟩ ⟨i, hci.2⟩, fun _ _ => ?_⟩
      have := ztop_adjugate_native_BC d hr M hI hC hci.1 hci.2
      have e : ∑ a, nRho (v := v) M hI a - ∑ b, nGamma (v := v) M hC b - nRho (v := v) M hI i +
          nGamma (v := v) M hC c =
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) -
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) := by
        rw [hsum, ← nRho_eq_nGamma d hr M hI hC c]
        simp only [nRho, nRow]
        ring
      rw [e] at this
      exact this
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hci⟩
  have hdet : ∃ E : Lambda, ztop (pivW r v) 0
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det = jtDet hh Bm Cm ^ M * E := by
    refine ⟨jtDet hh Bp Cp ^ (M + 1), ?_⟩
    have h1 := ztop_det_native d hr M hI hC
    rw [hsum, sub_self] at h1
    rw [h1, det_nTop_marked d hr M hI hC, det_nTop_private d hr M hI hC]
    ring
  have hrow := fun a => ellNum_top_div G (jtDet hh Bm Cm) M hadj hdet x a
  have hcol := fun b => uNum_top_div G (jtDet hh Bm Cm) M hadj hdet y b
  have hbalI : ∑ i, pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) =
      ∑ j, pot r v ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j) :=
    Finset.sum_congr rfl fun a _ => hpos a
  have hp := native_kernelNum_zdeg (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys hr hv0 hv hs0 hs ht0 ht hw0 hwv.le M
    hIb hCb hxs hys hbalI x y
  have hdp := native_dh_kernelNum_zdeg (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys hr hv0 hv hs0 hs ht0 ht hw0 hwv M
    hIb hCb hxs hys hbalI n L0 hn x y
  have hc' : (2 * (M : ℤ) + 2 * (xs x : ℤ) - 2 * (ys y : ℤ) - 2 * L0) = ((2 * Kq : ℕ) : ℤ) := by
    push_cast; omega
  have hmain : jtDet hh Bm Cm ^ (2 * M) ∣ ztop (pivW r v) ((2 * Kq : ℕ) : ℤ)
      (dh n (kernelNum (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)
              (nativeQΛ r t (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI ys)
              (nativePΛ r s (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC xs)
              (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det
              (nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys) x y)) := by
    rw [← hc']
    rw [G.ztop_dh_kernelNum x y]
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    obtain ⟨E1, h1⟩ := hrow a
    obtain ⟨E2, h2⟩ := hcol b
    have := mul_dvd_mul (Dvd.intro _ h1.symm) (Dvd.intro _ h2.symm)
    rw [← pow_add, ← two_mul] at this
    rw [mul_right_comm]
    exact this.mul_right _
  obtain ⟨W0, hW0⟩ := hmain
  have hpow : ZDeg (pivW r v) 0 (jtDet hh Bm Cm ^ (2 * M)) := by
    simpa using hCd.pow_nat (2 * M)
  have hztop : ztop (pivW r v) ((2 * Kq : ℕ) : ℤ)
      (dh n (kernelNum (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)
              (nativeQΛ r t (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI ys)
              (nativePΛ r s (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC xs)
              (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det
              (nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
                (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys) x y)) =
      jtDet hh Bm Cm ^ (2 * M) * ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0 := by
    rw [← ztop_ztop, hW0]
    exact ztop_mul_weightZero _ hpow W0
  have hnbig : (r : ℤ) < n := by rw [hn]; nlinarith
  have hnpiv : ∀ j : Fin M, pivIdx r v j ≠ n := by
    intro j hj
    have h1 := pivIdx_coe hr hv0 j
    rw [hj] at h1
    have h2 : r * (((j : ℕ) : ℤ) + 1 - L0) = v - w := by nlinarith
    by_cases hm : ((j : ℕ) : ℤ) + 1 - L0 ≤ 0
    · nlinarith
    · push Not at hm
      nlinarith
  have step := ztop_dD_substΨ hr hv0 hv n hnpiv L0 q hqw hqt hp (2 * Kq) (by
    push_cast; omega) (by rw [← hc'] at *; exact hdp)
  refine ⟨MvPolynomial.aeval (qTop (r := r) (v := v) q) (ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0), ?_, ?_⟩
  · rw [step, hztop, map_mul, aeval_qTop_zero hr hv0 hv q hpow]
  · refine good_aeval_qTop hr hv0 hv hQ hsp q hZ Kq _ fun d hd => ?_
    have := (coeff_ztop (w := pivW r v) ((2 * Kq : ℕ) : ℤ) W0 d)
    rw [MvPolynomial.mem_support_iff] at hd
    rw [coeff_ztop] at hd
    by_contra hne
    apply hd
    rw [if_neg]
    intro h2
    apply hne
    exact_mod_cast h2

end maskbudget

end SkewRibbonRecognition
