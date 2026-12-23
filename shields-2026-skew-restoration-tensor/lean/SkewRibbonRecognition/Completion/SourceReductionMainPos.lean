-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainPos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainGood

/-!
# The pairs of positive kernel weight, and the extreme pair

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the leading form of the cleared main channel splits as the sum over the
coarse pairs `(x, y)` whose restoration kernel has positive weight `2 (q + d)` (`q = x - y`,
`d = M - L₀`) and the sum over the pairs of kernel weight zero (the extreme `q = -d`); the pairs
of negative kernel weight contribute nothing.

* `mainPosSum`, `mainExtSum`: the two sums, as polynomials in the letters `h_n`;
* `main_top_split`: `e_main_top`'s left side is `aeval qTop (mainPosSum + mainExtSum)`;
* `isWH_mainPosSum`, `isWH_mainExtSum`: each is weighted homogeneous of weight `K0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section mainPos

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The weight of the restoration kernel of the pair `(x, y)` in `e_main_top`. -/
noncomputable def mainKernelWeight (V : Diagram) (L0 : ℤ) (x y : Fin (betaX V).card) : ℤ :=
  2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0

/-- The term of the pair `(x, y)` in `e_main_top`. -/
noncomputable def mainTerm (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) (V : Diagram) (w : ℤ) (L0 : ℤ) (n : ℕ+)
    (y0 x0 x y : Fin (betaX V).card) : Lambda :=
  ztop (pivW μ.period μ.width) (eCoarseWeight V y0 x0 x y) (eCoarsePair μ s t V y0 x0 x y) *
    ztop (pivW μ.period μ.width) (mainKernelWeight V L0 x y)
      (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))

open Classical in
/-- The sum over the pairs of positive kernel weight. -/
noncomputable def mainPosSum (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) (V : Diagram) (w : ℤ) (L0 : ℤ) (n : ℕ+)
    (y0 x0 : Fin (betaX V).card) : Lambda :=
  ∑ x, ∑ y, if 0 < mainKernelWeight V L0 x y then mainTerm hl hc hph hW V w L0 n y0 x0 x y else 0

open Classical in
/-- The sum over the pairs of kernel weight zero. -/
noncomputable def mainExtSum (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) (V : Diagram) (w : ℤ) (L0 : ℤ) (n : ℕ+)
    (y0 x0 : Fin (betaX V).card) : Lambda :=
  ∑ x, ∑ y, if mainKernelWeight V L0 x y = 0 then mainTerm hl hc hph hW V w L0 n y0 x0 x y else 0

include hl hc hph hW in
/-- Terms of negative kernel weight vanish. -/
theorem mainTerm_neg (V : Diagram) (w L0 : ℤ) (n : ℕ+) (y0 x0 x y : Fin (betaX V).card)
    (h : mainKernelWeight V L0 x y < 0) : mainTerm hl hc hph hW V w L0 n y0 x0 x y = 0 := by
  have : ztop (pivW μ.period μ.width) (mainKernelWeight V L0 x y)
      (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y)) = 0 := by
    unfold ztop; rw [if_neg (by omega)]
  unfold mainTerm; rw [this, mul_zero]

include hl hc hph hW in
/-- The total of `e_main_top` is the sum of the positive and the extreme parts. -/
theorem main_sum_split (V : Diagram) (w L0 : ℤ) (n : ℕ+) (y0 x0 : Fin (betaX V).card) :
    (∑ x, ∑ y, mainTerm hl hc hph hW V w L0 n y0 x0 x y) =
      mainPosSum hl hc hph hW V w L0 n y0 x0 + mainExtSum hl hc hph hW V w L0 n y0 x0 := by
  classical
  unfold mainPosSum mainExtSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy (mainKernelWeight V L0 x y) 0 with h | h | h
  · rw [mainTerm_neg hl hc hph hW V w L0 n y0 x0 x y h, if_neg (by omega), if_neg (by omega)]
    simp
  · rw [if_neg (by omega), if_pos h]; simp
  · rw [if_pos h, if_neg (by omega)]; simp


include hl hc hph hW in
/-- Each term is weighted homogeneous of the total weight, when the weights add up. -/
theorem mainTerm_isWH (V : Diagram) (w L0 : ℤ) (n : ℕ+) (y0 x0 x y : Fin (betaX V).card)
    (K0 : ℕ) (h : eCoarseWeight V y0 x0 x y + mainKernelWeight V L0 x y = (K0 : ℤ)) :
    MvPolynomial.IsWeightedHomogeneous (pivW μ.period μ.width)
      (mainTerm hl hc hph hW V w L0 n y0 x0 x y) K0 := by
  have := isWH_sum_ztop_mul (w := pivW μ.period μ.width)
    ({0} : Finset Unit) (fun _ => eCoarsePair μ s t V y0 x0 x y)
    (fun _ => dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))
    (fun _ => eCoarseWeight V y0 x0 x y) (fun _ => mainKernelWeight V L0 x y) K0
    (fun _ _ => h)
  simpa [mainTerm] using this

include hl hc hph hW in
/-- Both parts are weighted homogeneous of weight `K0`. -/
theorem mainSums_isWH (V : Diagram) (w L0 : ℤ) (n : ℕ+) (y0 x0 : Fin (betaX V).card)
    (K0 : ℕ) (h : ∀ x y, eCoarseWeight V y0 x0 x y + mainKernelWeight V L0 x y = (K0 : ℤ)) :
    MvPolynomial.IsWeightedHomogeneous (pivW μ.period μ.width)
      (mainPosSum hl hc hph hW V w L0 n y0 x0) K0 ∧
    MvPolynomial.IsWeightedHomogeneous (pivW μ.period μ.width)
      (mainExtSum hl hc hph hW V w L0 n y0 x0) K0 := by
  classical
  have hz := MvPolynomial.isWeightedHomogeneous_zero ℚ (pivW μ.period μ.width) K0
  have ht := fun x y => mainTerm_isWH hl hc hph hW V w L0 n y0 x0 x y K0 (h x y)
  constructor
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x _ =>
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun y _ => ?_
    split_ifs
    · exact ht x y
    · exact hz
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x _ =>
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun y _ => ?_
    split_ifs
    · exact ht x y
    · exact hz

set_option maxHeartbeats 1600000 in
include hl hc hph hW in
/-- **The positive-kernel-weight pairs of the cleared main channel are good.**  Under the
hypotheses of `e_main_top_good`, the part of the leading form coming from the pairs `(x, y)` with
`q > -d` (positive kernel weight) is good of budget `K` at `A`; the same holds for the extreme
pairs.  The total is the sum of the two (`main_sum_split`). -/
theorem e_main_top_good_pos [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqe : ∀ k : Fin (span V), MvPolynomial.aeval q
      (coord (fun j : Fin (span V) => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V)
    (K0 K : ℕ) (hK0 : (K0 : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) -
      2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * L0) (hK : K0 = 2 * K) :
    (∀ P : Lambda, (∀ d ∈ P.support, Finsupp.weight (pivW μ.period μ.width) d = 2 * K) →
      GoodAt
        (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) K
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1)
          (MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) q) P))) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  intro P hP
  refine good_aeval_qTop hr hv0 hv (O := localAtPrime _ (pivot_A_prime hl hc hph hW)) ?_ ?_
    q (ord_pivot_top_good_local hl hc hph hW q hqw hqe) K P hP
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

include hl hc hph hW hV in
/-- **`e_main_top` split.**  The leading form of the derivative of the cleared main channel is
the substitution of the positive-weight part plus the extreme part. -/
theorem e_main_top_split [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqt : ∀ k : Fin (span V), ZDeg (wPiv (M := span V)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    (hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V)
    (K0 : ℕ) (hK0 : (K0 : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) -
      2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * L0) :
    ztop (wPiv (M := span V)) (K0 : ℤ)
        (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
          (eMainX hl hc hph hW V (μ.period * span V + μ.width - w) y0 x0))) =
      MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) q)
          (mainPosSum hl hc hph hW V w L0 n y0 x0) +
        MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) q)
          (mainExtSum hl hc hph hW V w L0 n y0 x0) := by
  rw [e_main_top hl hc hph hW hV hw0 hwv hL n hn q hqw hqt hnpiv y0 x0 hy0 hx0 K0 hK0,
    ← map_add, ← main_sum_split hl hc hph hW]
  rfl

include hl hc hph hW hV in
/-- **The positive and the extreme parts of the cleared main channel are each good.** -/
theorem e_main_pos_ext_good [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqe : ∀ k : Fin (span V), MvPolynomial.aeval q
      (coord (fun j : Fin (span V) => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V)
    (K0 K : ℕ) (hK0 : (K0 : ℤ) = 2 * (∑ a, 2 * (portXs V a : ℤ)) -
      2 * (∑ b, 2 * (portYs V b : ℤ)) - 2 * L0) (hK : K0 = 2 * K) :
    let G := fun P : Lambda => GoodAt
        (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) K
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1)
          (MvPolynomial.aeval (qTop (r := μ.period) (v := μ.width) q) P))
    G (mainPosSum hl hc hph hW V w L0 n y0 x0) ∧ G (mainExtSum hl hc hph hW V w L0 n y0 x0) := by
  have hsum : ∀ x y, eCoarseWeight V y0 x0 x y + mainKernelWeight V L0 x y = (K0 : ℤ) := by
    intro x y
    unfold eCoarseWeight mainKernelWeight
    rw [hK0, hy0, hx0]
    simp only [Nat.cast_zero]
    ring
  obtain ⟨h1, h2⟩ := mainSums_isWH hl hc hph hW V w L0 n y0 x0 K0 hsum
  have hg := e_main_top_good_pos hl hc hph hW hw0 hwv hL n q hqw hqe y0 x0 hy0 hx0 K0 K hK0 hK
  refine ⟨hg _ fun d hd => ?_, hg _ fun d hd => ?_⟩
  · have := h1 (MvPolynomial.mem_support_iff.1 hd); omega
  · have := h2 (MvPolynomial.mem_support_iff.1 hd); omega

end mainPos

end SkewRibbonRecognition
