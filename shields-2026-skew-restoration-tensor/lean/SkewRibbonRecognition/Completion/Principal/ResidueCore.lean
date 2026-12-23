-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/ResidueCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/ResidueCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/ResidueCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Completion.LineDeckNegC
import SkewRibbonRecognition.Completion.SourceReductionMaskBudgetE
import SkewRibbonRecognition.Completion.SourceReductionExtremeUnit
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelsE
import SkewRibbonRecognition.Completion.SourceReductionGoodSupport
import SkewRibbonRecognition.Completion.SourceReductionTotalClear

/-!
# Residue Core

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
Local coefficient bounds and the reduction from a paired residue to a tail-product identity.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison LineTail MvPolynomial Matrix

section Residues

variable {F : Type*} [Field F] {O : Subring F} {A C : F}
  {K : ℕ} {p : MvPolynomial ℕ F}

/-- Clearing the free kernel weight leaves one factor of the prime at every
positive kernel weight.  The length of the *coarse* monomial is immaterial. -/
theorem principal_positive_residue (hp : GoodAt O A C K p) (hK : 0 < K)
    (hA : A ∈ O) (hC : C ≠ 0) (ν : ℕ →₀ ℕ) {b : F} (hb : b ∈ O) :
    ∃ z ∈ O, b * C ^ K * p.coeff ν = A * z := by
  obtain ⟨y, hy, h⟩ := hp.coeff_mem hK hA ν
  refine ⟨b * y, O.mul_mem hb hy, ?_⟩
  rw [h]; field_simp

/-- The full coarse coefficient is an antidiagonal sum of products.  Multiplication
by a coarse polynomial with regular coefficients preserves the prime factor. -/
theorem principal_residue_mul {g k : MvPolynomial ℕ F} {b : F}
    (hg : ∀ ν, g.coeff ν ∈ O) (hk : ∀ ν, ∃ z ∈ O, b * k.coeff ν = A * z)
    (ν : ℕ →₀ ℕ) : ∃ z ∈ O, b * (g * k).coeff ν = A * z := by
  classical
  choose z hz he using hk
  let support : Finset ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) := Finset.HasAntidiagonal.antidiagonal ν
  refine ⟨∑ t ∈ support, g.coeff t.1 * z t.2,
    O.sum_mem (fun t _ => O.mul_mem (hg t.1) (hz t.2)), ?_⟩
  rw [MvPolynomial.coeff_mul, Finset.mul_sum, Finset.mul_sum]
  change (∑ t ∈ support, b * (g.coeff t.1 * k.coeff t.2)) = _
  refine Finset.sum_congr rfl fun t _ => ?_
  calc b * (g.coeff t.1 * k.coeff t.2) = g.coeff t.1 * (b * k.coeff t.2) := by ring
       _ = A * (g.coeff t.1 * z t.2) := by rw [he]; ring

end Residues

/-- The degree-zero rational constants survive reduction at the prime defining the
local ring.  In particular, no residue-field embedding has to be postulated. -/
theorem principal_rational_residue_zero {P : Lambda} (hP : Prime P) {c : ℚ}
    {z : FractionRing Lambda} (hz : z ∈ localAtPrime P hP)
    (he : algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C c) =
      algebraMap Lambda (FractionRing Lambda) P * z) : c = 0 := by
  obtain ⟨a, s, hs, rfl⟩ := hz
  by_contra hc
  let f := algebraMap Lambda (FractionRing Lambda)
  have hsn : s ≠ 0 := fun h => hs (h ▸ dvd_zero P)
  have hsf : f s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hsn
  change f (MvPolynomial.C c) = f P * (f a / f s) at he
  rw [← mul_div_assoc, eq_div_iff hsf, ← map_mul, ← map_mul] at he
  have hcs := IsFractionRing.injective Lambda (FractionRing Lambda) he
  have hd : P ∣ MvPolynomial.C c * s := ⟨a, hcs⟩
  rcases hP.dvd_or_dvd hd with hd' | hd'
  · exact hP.not_isUnit (isUnit_of_dvd_unit hd' ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C))
  · exact hs hd'

/-- An extreme coefficient multiplied by its actual local unit cannot cancel a
cleared native coefficient unless the rational coarse coefficient was zero. -/
theorem principal_extreme_against_native {P : Lambda} (hP : Prime P)
    {u z : FractionRing Lambda} (hu : u ≠ 0) (hui : u⁻¹ ∈ localAtPrime P hP)
    (hz : z ∈ localAtPrime P hP) {c : ℚ}
    (he : u * algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C c) =
      algebraMap Lambda (FractionRing Lambda) P * z) : c = 0 := by
  apply principal_rational_residue_zero hP ((localAtPrime P hP).mul_mem hui hz)
  calc _ = u⁻¹ * (u * algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C c)) := by
             rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
       _ = _ := by rw [he]; ring

section SourceBudget

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- A coarse Jacobi--Trudi matrix in independent returned letters. -/
noncomputable def principalFreeJT (V : Diagram) :
    Matrix (Fin (betaX V).card) (Fin (betaX V).card) (MvPolynomial ℕ (FractionRing Lambda)) :=
  Matrix.of fun x y =>
    if portYs V y < portXs V x then MvPolynomial.X (portXs V x - portYs V y)
    else if portYs V y = portXs V x then 1 else 0

include hV in
/-- The restored kernel of an actual source at a nonextreme port, with its native determinant
factor extracted.  In the returned alphabet every coefficient times `C^K` belongs to `A O_A`. -/
theorem principal_port_positive [CharZero (FractionRing Lambda)] {w L0 : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    (x y : Fin (betaX V).card) {K : ℕ} (hK : 0 < K)
    (he : (K : ℤ) = span V + portXs V x - portYs V y - L0) :
    let f := algebraMap Lambda (FractionRing Lambda)
    let A := jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
    let C := jtDet hh (cutBm μ) (cutCm μ)
    ∃ W : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * K : ℕ) : ℤ)
          (dD n (substΨ (fun i : Fin (span V) => pivIdx μ.period μ.width i) q
            (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) =
        MvPolynomial.C (f (C ^ (2 * span V))) * W ∧
      ∀ ν : ℕ →₀ ℕ, ∃ z ∈ localAtPrime A (pivot_A_prime hl hc hph hW),
        f C ^ K * (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1) W).coeff ν =
          f A * z := by
  dsimp only
  obtain ⟨W, hW1, hW2⟩ := e_mask_budget_cleared hl hc hph hW hV hw0 hwv hL n hn q hqw hqe x y K he
  refine ⟨W, hW1, fun ν => ?_⟩
  have hCn : algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ)) ≠ 0 := by
    rw [← jtDet_hΛ_eq]; exact eHC hl hc hph hW
  simpa only [one_mul] using principal_positive_residue hW2 hK
    (alg_mem_localAtPrime (pivot_A_prime hl hc hph hW) _) hCn ν (b := 1) (Subring.one_mem _)

include hl hc hph hW hV in
/-- The surviving *returned* coefficient, with both local selectors fixed once
for the common mark.  No witness for a unit is chosen separately on the two sources. -/
theorem principal_port_extreme [CharZero (FractionRing Lambda)] {w L0 : ℤ}
    (hw0 : 0 ≤ w) (hwv : w < μ.width) (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    (x y : Fin (betaX V).card) (hxy : (portXs V x : ℤ) - portYs V y = L0 - span V)
    (p b : Fin (cutBp μ).card ⊕ Unit) (hp : markRowLab (Bp := cutBp μ) s p = μ.width)
    (hb : markColLab (ordinaryNativeData hl hc hph hW).hcp t b = 0) :
    let f := algebraMap Lambda (FractionRing Lambda)
    let B := jtDet hh (cutBp μ) (cutCp μ t)
    let C := jtDet hh (cutBm μ) (cutCm μ)
    ztop (wPiv (M := span V)) 0
      (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
        (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) =
      MvPolynomial.C (f (C ^ span V * B ^ (span V + 1)) ^ 2 *
        markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
        markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) b) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * (μ.width : ℤ) - w) (by omega) (by omega)
    n (by rw [hn]; ring) q hqw hqe
  have hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n := by
    intro j h
    have hpiv := pivIdx_coe hr hv0 j
    rw [h] at hpiv
    have hmul : μ.period * (((j : ℕ) : ℤ) + 1 - L0) = μ.width - w := by nlinarith
    by_cases hj : ((j : ℕ) : ℤ) + 1 - L0 ≤ 0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hj]
    · have hj' : 1 ≤ ((j : ℕ) : ℤ) + 1 - L0 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hj' hr.le]
  have hz := e_dh_kernelNum_zdeg hl hc hph hW hV hw0 hwv n L0 hn x y
  have e : 2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0 = 0 := by omega
  rw [e] at hz
  have ht := ztop_dD_substΨ hr hv0 hv n hnpiv L0 q hqw hqt
    (e_kernelNum_zdeg hl hc hph hW hV hw0 hwv.le x y) 0 (by omega) hz
  have hraw := e_extreme_top hl hc hph hW hV hw0 hwv hL n hn x y hxy p b hp hb
  rw [ztop_zero_self hz, e_det_top hl hc hph hW (V := V)] at hraw
  simpa only [Nat.cast_zero, ztop_zero_self hz, aeval_qTop_zero hr hv0 hv q hz, hraw] using ht

include hl hc hph hW in
/-- The unsigned extreme multiplier really is nonzero, in addition to having
regular numerator and inverse.  Membership of `u` and `u⁻¹` alone would allow `u = 0`. -/
theorem principal_wronskian_unit (d : ℕ) :
    let A := jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
    let B := jtDet hh (cutBp μ) (cutCp μ t)
    let W := B * dh (ordWidth hl hc hph hW) A - A * dh (ordWidth hl hc hph hW) B
    let f := algebraMap Lambda (FractionRing Lambda)
    let u := f W / f (B ^ (d + 2))
    u ≠ 0 ∧ u ∈ localAtPrime A (pivot_A_prime hl hc hph hW) ∧
      u⁻¹ ∈ localAtPrime A (pivot_A_prime hl hc hph hW) := by
  dsimp only
  have hWr := pivot_not_dvd_wronskian hl hc hph hW
  have hB := pivot_not_dvd_B hl hc hph hW
  have hB0 : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := fun e => hB (e ▸ dvd_zero _)
  have hW0 : jtDet hh (cutBp μ) (cutCp μ t) * dh (ordWidth hl hc hph hW)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) -
      jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) * dh (ordWidth hl hc hph hW)
        (jtDet hh (cutBp μ) (cutCp μ t)) ≠ 0 := fun e => hWr (e ▸ dvd_zero _)
  have f := IsFractionRing.injective Lambda (FractionRing Lambda)
  refine ⟨div_ne_zero ((map_ne_zero_iff _ f).2 hW0) ((map_ne_zero_iff _ f).2 (pow_ne_zero _ hB0)), ?_⟩
  simpa only [one_mul] using extreme_coeff_unit (pivot_A_prime hl hc hph hW) hWr hB
    (isUnit_one : IsUnit (1 : Lambda)) d

end SourceBudget

/-- The tail observed at a depth chosen for a pair.  A shallower member has no
port at this label and contributes zero, not the product at its own depth. -/
noncomputable def principalTailAt {k : ℕ} (P : Profile (k + 1)) (q : ℤ) : Lambda :=
  if leastLabel P = q then tailSchur P * tailSchur P.rotate else 0

/-- For two nonnegative minima the entire negative deck is empty.  Otherwise
only the single extremal observation at the minimum of the two labels is used. -/
theorem principal_tails_of_observation {k : ℕ} {P P' : Profile (k + 1)}
    (hs : P.schur = P'.schur) (hM : P.xi 0 = P'.xi 0)
    (hobs : ∀ q : ℤ, q = min (leastLabel P) (leastLabel P') → q < 0 →
      principalTailAt P q = principalTailAt P' q) :
    tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate := by
  by_cases hq : min (leastLabel P) (leastLabel P') < 0
  · have h := hobs _ rfl hq
    rcases le_total (leastLabel P) (leastLabel P') with hle | hle
    · rw [min_eq_left hle] at h
      by_cases he : leastLabel P' = leastLabel P
      · simpa [principalTailAt, he] using h
      · simp only [principalTailAt, ite_eq_right he] at h
        exact False.elim ((mul_ne_zero (irreducible_tailSchur P).ne_zero
          (irreducible_tailSchur P.rotate).ne_zero) h)
    · rw [min_eq_right hle] at h
      by_cases he : leastLabel P = leastLabel P'
      · simpa [principalTailAt, he] using h
      · simp only [principalTailAt, ite_eq_right he] at h
        exact False.elim ((mul_ne_zero (irreducible_tailSchur P').ne_zero
          (irreducible_tailSchur P'.rotate).ne_zero) h.symm)
  · apply tail_product_eq_of_negative hs hM
    intro q hneg
    have hm := le_of_not_gt hq
    rw [deckC_lt P (lt_of_lt_of_le (lt_of_lt_of_le hneg hm) (min_le_left _ _)),
      deckC_lt P' (lt_of_lt_of_le (lt_of_lt_of_le hneg hm) (min_le_right _ _))]

/-- After the common scalar comparison, a single cleared error for every coefficient
of the extreme difference suffices.  Nonnegative minima and unequal negative depths
need no independent row-intersection invariant. -/
theorem principal_tails_of_paired_residue {k : ℕ} {P P' : Profile (k + 1)}
    (hs : P.schur = P'.schur) (hM : P.xi 0 = P'.xi 0) {A : Lambda} (hA : Prime A)
    (hobs : ∀ q : ℤ, q = min (leastLabel P) (leastLabel P') → q < 0 →
      ∃ u : FractionRing Lambda, u ≠ 0 ∧ u⁻¹ ∈ localAtPrime A hA ∧
        ∀ ν : ℕ+ →₀ ℕ, ∃ z ∈ localAtPrime A hA,
          u * algebraMap Lambda (FractionRing Lambda)
            (MvPolynomial.C ((principalTailAt P q - principalTailAt P' q).coeff ν)) =
            algebraMap Lambda (FractionRing Lambda) A * z) :
    tailSchur P * tailSchur P.rotate = tailSchur P' * tailSchur P'.rotate := by
  apply principal_tails_of_observation hs hM
  intro q hq hneg
  obtain ⟨u, hu, hui, hcoeff⟩ := hobs q hq hneg
  ext ν
  obtain ⟨z, hz, he⟩ := hcoeff ν
  have h := principal_extreme_against_native hA hu hui hz he
  rwa [MvPolynomial.coeff_sub, sub_eq_zero] at h

end SkewRibbonRecognition
