-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainGood.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainGood.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainGood.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainTop
import SkewRibbonRecognition.Completion.SourceReductionGoodSubst

/-!
# Goodness of the leading form of the cleared main channel

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("The normalized mask
budget" and "All four channels and the tail observation"): the substituted sum over the coarse
port pairs of `e_main_top` is a polynomial in the letters `h_n` of pivot weight `2 K`, hence by
`good_aeval_qTop` it is good of budget `K` at the prime `A`: its coefficient at `f^ν` lies in
`A^{|ν|} C^{-K} 𝒪_A`.  For `K > 0` every monomial has `|ν| ≥ 1`, so the whole substituted sum lies
in `A 𝒪_A C^{-K}` coefficientwise.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section mainGood

/-- A sum of products of leading forms whose weights add up to `K0` is weighted homogeneous of
weight `K0`. -/
theorem isWH_sum_ztop_mul {σ ι : Type*} {w : σ → ℕ} (s : Finset ι) (a b : ι → MvPolynomial σ ℚ)
    (wa wb : ι → ℤ) (K0 : ℕ) (h : ∀ i ∈ s, wa i + wb i = (K0 : ℤ)) :
    MvPolynomial.IsWeightedHomogeneous w
      (∑ i ∈ s, ztop w (wa i) (a i) * ztop w (wb i) (b i)) K0 := by
  have hz : ∀ (k : ℤ) (p : MvPolynomial σ ℚ),
      MvPolynomial.IsWeightedHomogeneous w (ztop w k p) k.toNat := by
    intro k p
    unfold ztop
    split_ifs with hk
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have := h i hi
  by_cases h1 : 0 ≤ wa i
  · by_cases h2 : 0 ≤ wb i
    · have := (hz (wa i) (a i)).mul (hz (wb i) (b i))
      rwa [show (wa i).toNat + (wb i).toNat = K0 by omega] at this
    · have : ztop w (wb i) (b i) = 0 := by unfold ztop; rw [if_neg h2]
      rw [this, mul_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  · have : ztop w (wa i) (a i) = 0 := by unfold ztop; rw [if_neg h1]
    rw [this, zero_mul]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

set_option maxHeartbeats 1600000 in
include hl hc hph hW hV in
/-- **The leading form of the derivative of the cleared main channel is good.**  With the
pivot goodness input `hqe`, the substituted channel's leading form of weight `K0 = 2K` has
`[f^ν]`-coefficients in `A^{|ν|} C^{-K} 𝒪_A`. -/
theorem e_main_top_good [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqt : ∀ k : Fin (span V), ZDeg (wPiv (M := span V)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    (hqe : ∀ k : Fin (span V), MvPolynomial.aeval q
      (coord (fun j : Fin (span V) => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k)
    (hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V)
    (K0 K : ℕ) (hK0 : (K0 : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) -
      2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * L0) (hK : K0 = 2 * K) :
    GoodAt
      (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
        (pivot_A_prime hl hc hph hW))
      (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
      (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) K
      (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1)
        (ztop (wPiv (M := span V)) (K0 : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (eMainX hl hc hph hW V (μ.period * span V + μ.width - w) y0 x0))))) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  rw [e_main_top hl hc hph hW hV hw0 hwv hL n hn q hqw hqt hnpiv y0 x0 hy0 hx0 K0 hK0]
  have hsum : ∀ x y, eCoarseWeight V y0 x0 x y +
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0) = (K0 : ℤ) := by
    intro x y
    unfold eCoarseWeight
    rw [hK0, hy0, hx0]
    simp only [Nat.cast_zero]
    ring
  refine good_aeval_qTop hr hv0 hv (O := localAtPrime _ (pivot_A_prime hl hc hph hW)) ?_ ?_
    q (ord_pivot_top_good_local hl hc hph hW q hqw hqe) K _ ?_
  · intro x
    have : (x : FractionRing Lambda) =
        algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C x) := by
      rw [← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
      exact (eq_ratCast (algebraMap ℚ (FractionRing Lambda)) x).symm
    rw [this]
    exact alg_mem_localAtPrime _ _
  · intro n _
    exact alg_mem_localAtPrime _ _
  · intro d hd
    have hwh : MvPolynomial.IsWeightedHomogeneous (pivW μ.period μ.width)
        (∑ x, ∑ y, ztop (pivW μ.period μ.width) (eCoarseWeight V y0 x0 x y)
            (eCoarsePair μ s t V y0 x0 x y) *
          ztop (pivW μ.period μ.width)
            (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0)
            (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) K0 := by
      have := isWH_sum_ztop_mul (w := pivW μ.period μ.width) (Finset.univ : Finset
        (Fin (betaX V).card × Fin (betaX V).card))
        (fun p => eCoarsePair μ s t V y0 x0 p.1 p.2)
        (fun p => dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) p.1 p.2))
        (fun p => eCoarseWeight V y0 x0 p.1 p.2)
        (fun p => 2 * (span V : ℤ) + 2 * (portXs V p.1 : ℤ) - 2 * (portYs V p.2 : ℤ) - 2 * L0)
        K0 (fun p _ => hsum p.1 p.2)
      simpa only [Fintype.sum_prod_type] using this
    have hd' := MvPolynomial.mem_support_iff.1 hd
    have h2 : Finsupp.weight (pivW μ.period μ.width) d = K0 := hwh hd'
    omega

end mainGood

end SkewRibbonRecognition
