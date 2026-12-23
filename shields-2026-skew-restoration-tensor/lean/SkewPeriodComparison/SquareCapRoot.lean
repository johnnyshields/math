-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SquareCapRoot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SquareCapRoot.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SquareCapRoot.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CornerData
import SkewCornerDescent.EmptyClosureComplement
import SkewCornerDescent.Matrix.OriginalIntrinsicOrder
import SkewCornerDescent.Matrix.OppositeEndpointProfiles
import SkewCornerDescent.Matrix.OriginalNormalOrders
import SkewCornerDescent.Matrix.OriginalWindowGeometricResidue
import SkewCornerDescent.Matrix.OriginalTransfer
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The square-cap determinant reduction

The source row power yields congruence at the candidate corner multiplicity. The
shared-core overlap identity is used only to identify the constant coefficient of
the resulting rational function, not to bound the order of the defect.
-/

namespace SkewPeriodComparison.SquareCapRoot

open Finset MvPolynomial
open CornerGluing (Lambda)

/-- Square caps and the two corner powers give the exact corner of the row probe.
The computation takes place in the polynomial ring, without division by a cap. -/
theorem square_corner_value {R : Type*} [CommRing R] [IsDomain R]
    (Λ K B Θ Z : R) {b v m : ℕ} (hJ : v ≤ (b + 1) * m)
    (hB0 : B ≠ 0) (hK : K = Λ ^ b) (hB : B = Λ ^ v) (hΘ : Θ = B ^ 2)
    (hE : Θ * Z = K ^ m) : Θ * Z ^ (b + 1) * B ^ b = K ^ ((b + 1) * m - v) := by
  have hBK : B ^ b = K ^ v := by rw [hB, hK, ← pow_mul, ← pow_mul, Nat.mul_comm v b]
  have hΘ0 : Θ ≠ 0 := hΘ.symm ▸ pow_ne_zero _ hB0
  apply mul_right_cancel₀ (pow_ne_zero b hΘ0)
  calc
    _ = (Θ * Z) ^ (b + 1) * B ^ b := by rw [mul_pow, pow_succ Θ b]; ring
    _ = K ^ ((b + 1) * m) * B ^ b := by rw [hE, ← pow_mul, Nat.mul_comm m (b + 1)]
    _ = K ^ ((b + 1) * m - v) * Θ ^ b := by
      have he : K ^ ((b + 1) * m - v) * K ^ v = K ^ ((b + 1) * m) := by
        rw [← pow_add, Nat.sub_add_cancel hJ]
      rw [hΘ, ← pow_mul, show 2 * b = b + b by omega, pow_add, ← he, ← hBK]
      ring

/-- The common-core recurrence over a quotient gives the product of the normalized
edge factors. Each step adjoins an actual two-copy child before cancellation. -/
theorem chain_product_of_cross_identities {R : Type*} [CommRing R]
    (f : R) (hf : IsUnit f) (S e : ℕ → R) (n : ℕ)
    (h₀ : S 0 = f) (hstep : ∀ j < n, f * S (j + 1) = S j * (f ^ 2 * e j)) :
    S n = f ^ (n + 1) * ∏ j ∈ range n, e j := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have h := hstep n (Nat.lt_succ_self n)
    rw [ih (fun j hj => hstep j (hj.trans (Nat.lt_succ_self n)))] at h
    rw [prod_range_succ]
    apply hf.mul_left_cancel
    rw [h, pow_succ f (n + 1), pow_succ f n]
    ring

section Precision

variable {F : Type*} [Field F] [Algebra ℚ F]

local notation "Series" => PowerSeries F

/-- Series modulo the indicated normal-coordinate power. -/
noncomputable abbrev jet (n : ℕ) :=
  Ideal.Quotient.mkₐ ℚ (Ideal.span ({(PowerSeries.X : Series) ^ n} : Set Series))

private theorem jet_eq_iff_dvd (n : ℕ) (A B : Series) :
    jet n A = jet n B ↔ (PowerSeries.X : Series) ^ n ∣ A - B := by
  rw [jet, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    Ideal.mem_span_singleton]

private theorem eval_scaled_weight {S : Type*} [CommRing S] [Algebra ℚ S]
    {P : Lambda} {n : ℕ} (hP : P.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) n)
    (u : S) (y : ℕ+ → S) :
    MvPolynomial.aeval (fun j : ℕ+ => u ^ (j : ℕ) * y j) P =
      u ^ n * MvPolynomial.aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [show (∑ j ∈ d.support, (j : ℕ) * d j) = ∑ j ∈ d.support, d j * (j : ℕ) by
    exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _]
  ring

/-- The univariate numerator read from the homogeneous preimage of the entire probe. -/
noncomputable def probeSpecialization (Q : Lambda) : Polynomial ℚ :=
  MvPolynomial.aeval (fun j : ℕ+ => Polynomial.X ^ ((j : ℕ) - 1)) Q

private theorem aeval_map {S T : Type*} [CommRing S] [CommRing T]
    [Algebra ℚ S] [Algebra ℚ T] (φ : S →ₐ[ℚ] T) (y : ℕ+ → S) (P : Lambda) :
    φ (MvPolynomial.aeval y P) = MvPolynomial.aeval (φ ∘ y) P := by
  have h : φ.comp (MvPolynomial.aeval y) = MvPolynomial.aeval (φ ∘ y) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact DFunLike.congr_fun h P

/-- The row generators and the probe are compared at the same precision `N`.
No rational residue equality is used in deriving the high-order congruence. -/
theorem defect_dvd_of_weighted_probe (N J b v h z : ℕ) (f u e S : Series)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hu : PowerSeries.constantCoeff u ≠ 0)
    (hv : PowerSeries.constantCoeff (1 - u) ≠ 0)
    (β : ℕ+ → Series) (Q : Lambda)
    (hQ : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J)
    (hS : S = MvPolynomial.aeval β Q)
    (hβ : ∀ j, jet N (β j) = jet N (f ^ (j : ℕ) * u ^ ((j : ℕ) - 1)))
    (hChain : jet N S = jet N (f ^ (J + v) * (u ^ h * (1 - u) ^ z) * e ^ b)) :
    (PowerSeries.X : Series) ^ N ∣
      f ^ v * e ^ b - Polynomial.aeval u (probeSpecialization Q) *
        (Polynomial.aeval u (Polynomial.X ^ h * (1 - Polynomial.X) ^ z : Polynomial ℚ))⁻¹ := by
  let π := jet (F := F) N
  let D : Series := u ^ h * (1 - u) ^ z
  let T : Series := Polynomial.aeval u (probeSpecialization Q)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    dsimp only [D]
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero h hu) (pow_ne_zero z hv)
  have hJac : π S = π (f ^ J * T) := by
    rw [hS, aeval_map, map_mul, map_pow]
    have hEval : π ∘ β = fun j : ℕ+ => π f ^ (j : ℕ) * π u ^ ((j : ℕ) - 1) := by
      funext j
      simpa only [Function.comp_apply, map_mul, map_pow] using hβ j
    rw [hEval, eval_scaled_weight hQ]
    congr 1
    dsimp only [T, probeSpecialization]
    rw [aeval_map (Polynomial.aeval u), aeval_map]
    congr 1
    apply MvPolynomial.algHom_ext
    intro j
    simp [Function.comp_def]
  have hRaw : π (f ^ J * T) = π (f ^ (J + v) * D * e ^ b) := hJac.symm.trans hChain
  have hf_inv := PowerSeries.inv_mul_cancel f hf
  have hD_inv := PowerSeries.mul_inv_cancel D hD
  have hScale : π T = π (f ^ v * e ^ b * D) := by
    have hh := congrArg (fun x => (π (f⁻¹)) ^ J * x) hRaw
    simp only [map_mul, map_pow, pow_add] at hh
    have hInv : π (f⁻¹) ^ J * π f ^ J = 1 := by rw [← mul_pow, ← map_mul, hf_inv, map_one, one_pow]
    calc
      π T = (π (f⁻¹) ^ J * π f ^ J) * π T := by rw [hInv, one_mul]
      _ = π (f⁻¹) ^ J * (π f ^ J * π T) := by ac_rfl
      _ = π (f⁻¹) ^ J * ((π f ^ J * π f ^ v) * π D * π e ^ b) := hh
      _ = (π (f⁻¹) ^ J * π f ^ J) * (π f ^ v * π e ^ b * π D) := by ac_rfl
      _ = π (f ^ v * e ^ b * D) := by rw [hInv, one_mul]; simp only [map_mul, map_pow]
  have hDone : π (f ^ v * e ^ b) = π (T * D⁻¹) := by
    have hh := congrArg (fun x => x * π D⁻¹) hScale
    simp only [← map_mul] at hh
    simpa only [mul_assoc, hD_inv, mul_one] using hh.symm
  have hEvalD : Polynomial.aeval u (Polynomial.X ^ h * (1 - Polynomial.X) ^ z : Polynomial ℚ) = D := by
    simp [D]
  rw [hEvalD]
  exact (jet_eq_iff_dvd N _ _).mp hDone

private noncomputable def constantAlg : Series →ₐ[ℚ] F where
  toRingHom := PowerSeries.constantCoeff
  commutes' r := by simp [PowerSeries.algebraMap_apply]

private theorem constant_eval (u : Series) (P : Polynomial ℚ) :
    PowerSeries.constantCoeff (Polynomial.aeval u P) =
      Polynomial.aeval (PowerSeries.constantCoeff u) P :=
  (Polynomial.aeval_algHom_apply (constantAlg (F := F)) u P).symm

/-- Reduction of a rational presentation does not lose denominator regularity or
change the entire evaluated normal series. -/
theorem coprime_series_fraction (u : Series) (T D : Polynomial ℚ)
    (hD : PowerSeries.constantCoeff (Polynomial.aeval u D) ≠ 0) :
    ∃ p₀ p₁ : Polynomial ℚ, IsCoprime p₀ p₁ ∧
      PowerSeries.constantCoeff (Polynomial.aeval u p₁) ≠ 0 ∧
      Polynomial.aeval u T * (Polynomial.aeval u D)⁻¹ =
        Polynomial.aeval u p₀ * (Polynomial.aeval u p₁)⁻¹ := by
  classical
  let R := RatFunc.mk T D
  have hDz : D ≠ 0 := fun hz => hD (by simp [hz])
  have hdiv : R.denom ∣ D := by
    dsimp only [R]
    rw [RatFunc.mk_eq_div]
    exact RatFunc.denom_div_dvd T D
  have h₁ : PowerSeries.constantCoeff (Polynomial.aeval u R.denom) ≠ 0 := by
    obtain ⟨Q, hQ⟩ := hdiv
    intro hz
    apply hD
    rw [hQ, map_mul, map_mul, hz, zero_mul]
  refine ⟨R.num, R.denom, RatFunc.isCoprime_num_denom R, h₁, ?_⟩
  have hR : RatFunc.mk R.num R.denom = RatFunc.mk T D := by
    rw [RatFunc.mk_eq_div, RatFunc.num_div_denom]
  have hcross := (RatFunc.mk_eq_mk (RatFunc.denom_ne_zero R) hDz).mp hR
  have he := congrArg (fun A : Polynomial ℚ => Polynomial.aeval u A) hcross
  simp only [map_mul] at he
  let a := Polynomial.aeval u T
  let b := Polynomial.aeval u D
  let p := Polynomial.aeval u R.num
  let q := Polynomial.aeval u R.denom
  change p * b = a * q at he
  change a * b⁻¹ = p * q⁻¹
  have hb : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel b hD
  have hq : q * q⁻¹ = 1 := PowerSeries.mul_inv_cancel q h₁
  calc
    _ = (a * q) * (b⁻¹ * q⁻¹) := by
      rw [show (a * q) * (b⁻¹ * q⁻¹) = (a * b⁻¹) * (q * q⁻¹) by ac_rfl, hq, mul_one]
    _ = (p * b) * (b⁻¹ * q⁻¹) := by rw [he]
    _ = _ := by
      rw [show (p * b) * (b⁻¹ * q⁻¹) = (p * q⁻¹) * (b * b⁻¹) by ac_rfl, hb, mul_one]

omit [Algebra ℚ F] in
private theorem constant_eq_of_dvd {N : ℕ} (hN : 0 < N) {A B : Series}
    (h : (PowerSeries.X : Series) ^ N ∣ A - B) :
    PowerSeries.constantCoeff A = PowerSeries.constantCoeff B := by
  have h₀ := PowerSeries.X_pow_dvd_iff.mp h 0 hN
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, sub_eq_zero] at h₀

/-- The shared-core congruence fixes the residue of the defect. The two input
precisions need not agree: only positivity of the overlap precision is used. -/
theorem residue_match_of_defect_and_core {N M b v : ℕ} (hN : 0 < N) (hM : 0 < M)
    (f A O u : Series) (p₀ p₁ : Polynomial ℚ)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hA : PowerSeries.constantCoeff A ≠ 0)
    (hD : (PowerSeries.X : Series) ^ N ∣
      f ^ v * (O * f⁻¹ ^ 2) ^ b - Polynomial.aeval u p₀ * (Polynomial.aeval u p₁)⁻¹)
    (hCore : (PowerSeries.X : Series) ^ M ∣ A * O - f ^ 2) :
    PowerSeries.constantCoeff f ^ v / PowerSeries.constantCoeff A ^ b =
      Polynomial.aeval (PowerSeries.constantCoeff u) p₀ /
        Polynomial.aeval (PowerSeries.constantCoeff u) p₁ := by
  have hh := constant_eq_of_dvd hN hD
  have hc := constant_eq_of_dvd hM hCore
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_inv, constant_eval] at hh hc
  have he : PowerSeries.constantCoeff O * (PowerSeries.constantCoeff f)⁻¹ ^ 2 =
      (PowerSeries.constantCoeff A)⁻¹ := by
    apply mul_left_cancel₀ hA
    rw [← mul_assoc, hc, ← mul_pow, mul_inv_cancel₀ hf, one_pow, mul_inv_cancel₀ hA]
  rw [he, inv_pow] at hh
  simpa only [div_eq_mul_inv] using hh

omit [Algebra ℚ F] in
/-- The order supplied by the square-cap probe strictly exceeds the determinant
alternative's threshold. -/
theorem defect_order_exceeds {r b v : ℕ} (hr : 0 < r) (hv : 0 < v) (hb : v ≤ b)
    (Θ : Series) (hΘ : (PowerSeries.X : Series) ^ (r * b) ∣ Θ) :
    ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order Θ := by
  have hle : ((r * b : ℕ) : ℕ∞) ≤ PowerSeries.order Θ := by
    apply PowerSeries.le_order
    intro i hi
    exact PowerSeries.X_pow_dvd_iff.mp hΘ i (by exact_mod_cast hi)
  have hlt : r * (b - v) < r * b := Nat.mul_lt_mul_of_pos_left (by omega) hr
  exact (show ((r * (b - v) : ℕ) : ℕ∞) < ((r * b : ℕ) : ℕ∞) by exact_mod_cast hlt).trans_le hle

/-- Clearing the common-core recurrence requires no divisions. Its product
retains every actual horizontal, vertical, and overlap edge. -/
theorem chain_cleared_from_cross_identities {R : Type*} [CommRing R]
    (K f : R) (S e : ℕ → R) (n : ℕ) (h₀ : S 0 = f)
    (hstep : ∀ j < n, K ∣ f * S (j + 1) - S j * e j) :
    K ∣ S n * f ^ (2 * n) - f ^ (n + 1) * ∏ j ∈ range n, e j := by
  have h (m : ℕ) (hm : m ≤ n) : K ∣ S m * f ^ m - f * ∏ j ∈ range m, e j := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      have h₁ := dvd_mul_of_dvd_left (hstep m (by omega)) (f ^ m)
      have h₂ := dvd_mul_of_dvd_left (ih (by omega)) (e m)
      convert dvd_add h₁ h₂ using 1
      rw [pow_succ f m, prod_range_succ]
      ring
  have hh := dvd_mul_of_dvd_left (h n le_rfl) (f ^ n)
  convert hh using 1
  rw [show 2 * n = n + n by omega, pow_add, pow_succ f n]
  ring

end Precision

section SharedCoreFrames

open CornerGluing SkewCornerDescent.Matrix

/-- Full beta-list data for the three actual extensions of one central copy.
This retains both complete endpoint lists rather than assuming the determinant
congruence to be proved. -/
def OppositeFrame {nL nR nF : ℕ} {n : ℕ}
    (U : Profile (n + 1)) (L : Profile nL) (R : Profile nR) (F : Profile nF) : Prop :=
  ∃ a c : ℕ, ∃ hsizeL : nL + 1 = a + 1 + (n + 1 + 0),
    ∃ hsizeR : nR + 1 = 0 + 1 + (n + 1 + c),
    ∃ hsizeF : nF + 1 = a + 1 + (n + 1 + c),
    ∃ shiftL shiftR shiftF : ℤ,
    ∃ (upperRows : Fin a ⊕ Unit → ℤ) (upperCols : Fin a → ℤ)
      (lowerRows : Fin c → ℤ) (lowerCols : Unit ⊕ Fin c → ℤ),
      (∀ j, U.xi 0 ≤ upperCols j) ∧
      (∀ i, lowerRows i ≤ U.zeta (Fin.last (n + 1))) ∧
      endpointProfileMatches L a n 0 hsizeL shiftL upperRows
        (fun i => U.xi (commonCoreFinEquiv n i).succ) (fun i : Fin 0 => i.elim0)
        upperCols (fun j => U.zeta (commonCoreFinEquiv n j).castSucc)
        (fun (_ : Unit ⊕ Fin 0) => U.zeta (Fin.last (n + 1))) ∧
      endpointProfileMatches R 0 n c hsizeR shiftR (fun (_ : Fin 0 ⊕ Unit) => U.xi 0)
        (fun i => U.xi (commonCoreFinEquiv n i).succ) lowerRows (fun i : Fin 0 => i.elim0)
        (fun j => U.zeta (commonCoreFinEquiv n j).castSucc) lowerCols ∧
      endpointProfileMatches F a n c hsizeF shiftF upperRows
        (fun i => U.xi (commonCoreFinEquiv n i).succ) lowerRows upperCols
        (fun j => U.zeta (commonCoreFinEquiv n j).castSucc) lowerCols

private theorem oppositeFrame_dvd {n nL nR nF : ℕ}
    (U : Profile (n + 1)) (L : Profile nL) (R : Profile nR) (F : Profile nF)
    (h : OppositeFrame U L R F) :
    cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣ F.schur * U.schur - L.schur * R.schur := by
  obtain ⟨a, c, hL, hR, hF, sL, sR, sF, ur, uc, lr, lc, hu, hl, hhL, hhR, hhF⟩ := h
  exact oppositeEndpointProfiles_cross_difference_dvd U L R F hL hR hF sL sR sF ur uc lr lc
    hu hl hhL hhR hhF

/-- A chain of actual prefixes and two-copy edges acquires its full corner
congruence from opposite-end finite frames, not one-prime cancellation. -/
theorem actual_chain_cleared_of_frames {n : ℕ} (U : Profile (n + 1))
    (P V : ℕ → Σ k : ℕ, Profile k) (k : ℕ)
    (h₀ : (P 0).2.schur = U.schur)
    (hframe : ∀ j < k, OppositeFrame U (V j).2 (P j).2 (P (j + 1)).2) :
    cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
      (P k).2.schur * U.schur ^ (2 * k) -
        U.schur ^ (k + 1) * ∏ j ∈ range k, (V j).2.schur := by
  apply chain_cleared_from_cross_identities _ _ (fun j => (P j).2.schur) (fun j => (V j).2.schur) k h₀
  intro j hj
  rw [mul_comm U.schur, mul_comm (P j).2.schur (V j).2.schur]
  exact oppositeFrame_dvd U (V j).2 (P j).2 (P (j + 1)).2 (hframe j hj)

end SharedCoreFrames

section ActualCorners

open CornerGluing CornerGluing.MarkedInner

/-- With empty mark and empty outer interior the corner transport has no child or
cap factor; each actual copy contributes exactly one inner corner. -/
theorem empty_outer_corner {η : MarkedInner} (hη : η.IsLegal) (hη₀ : η.W = ∅)
    {V : Diagram} (hV : IsConnectedSkew V) (hc : 2 ≤ V.card)
    (hv : diagramInterior V = ∅) :
    cellSchur (diagramInterior (η.compose V)) (hη.connected_compose hV).1.interior =
      cellSchur (diagramInterior η.E) hη.1.1.1.interior ^ span V := by
  rw [SkewPeriodComparison.corner_transport hη hV hc]
  have hchild : η.childProduct hη V hV.1 = 1 := by
    unfold childProduct
    apply Finset.prod_eq_one
    intro C _
    obtain ⟨x, hx⟩ := (isConnectedSkew_component hV.1.interior C.property).2.1
    have he := component_subset C.property hx
    simp [hv] at he
  rw [hchild]
  simp [transportScalar, normalA, normalB, normalTheta, normalC, hη₀, hv, span, contents]

/-- The exact `lem:finite-caps` corner of the actual source row of size `b + 1`,
using the square identities in `prop:empty-parent-entry`. -/
theorem square_probe_corner {ω : MarkedInner} (hω : ω.IsLegal) (L K : Lambda)
    {b v m : ℕ} (hv : v ≤ (b + 1) * m)
    (hK : K = L ^ b) (hB : ω.normalB hω = L ^ v)
    (hΘ : ω.normalTheta hω = (ω.normalB hω) ^ 2)
    (hE : cellSchur (diagramInterior ω.E) hω.1.1.1.interior = K ^ m) :
    cellSchur (diagramInterior (ω.compose (horizontalRow (b + 1))))
        (hω.isConnectedSkew_compose_horizontalRow_all (by omega)).1.interior =
      K ^ ((b + 1) * m - v) := by
  rw [SkewPeriodComparison.finite_caps_row hω (by omega)]
  simp only [Nat.add_sub_cancel]
  exact square_corner_value L K (ω.normalB hω) (ω.normalTheta hω) (ω.normalC hω) hv
    hω.normal_factors_ne_zero.2.1 hK hB hΘ
    (hω.interiorSchur_single_normalization.symm.trans hE)

private def twoRowTest (k : ℕ) : Profile 1 where
  r i := if i = 0 then k + 2 else 2
  g _ := 1
  r_pos := by intro i; split_ifs <;> omega
  g_lt_castSucc := by intro i; split_ifs <;> omega
  g_lt_succ := by intro i; split_ifs <;> omega

private theorem twoRowTest_beta (k : ℕ) :
    (twoRowTest k).xi 0 = (k : ℤ) + 3 ∧ (twoRowTest k).xi 1 = 2 ∧
      (twoRowTest k).zeta 0 = 1 ∧ (twoRowTest k).zeta 1 = 0 := by
  have h₀ : (twoRowTest k).zeta 0 = 1 := by
    norm_num [Profile.zeta, twoRowTest, Fin.sum_univ_one]
  have h₁ : (twoRowTest k).zeta 1 = 0 := (twoRowTest k).zeta_last
  refine ⟨?_, ?_, h₀, h₁⟩
  · rw [Profile.xi, h₀]; simp [twoRowTest]; ring
  · rw [Profile.xi, h₁]; simp [twoRowTest]

private theorem twoRowTest_schur (k : ℕ) :
    (twoRowTest k).schur = X (⟨k + 2, by omega⟩ : ℕ+) * X (2 : ℕ+) -
      X (⟨k + 3, by omega⟩ : ℕ+) * X 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := twoRowTest_beta k
  rw [Profile.schur, Matrix.det_fin_two]
  simp only [Matrix.of_apply, h₀, h₁, h₂, h₃]
  rw [show (k : ℤ) + 3 - 1 = ((⟨k + 2, by omega⟩ : ℕ+) : ℤ) by push_cast; omega,
    show (k : ℤ) + 3 - 0 = ((⟨k + 3, by omega⟩ : ℕ+) : ℤ) by push_cast; omega]
  have e₁ := hh_pnat (1 : ℕ+)
  have e₂ := hh_pnat (2 : ℕ+)
  have e₃ := hh_pnat (⟨k + 2, by omega⟩ : ℕ+)
  have e₄ := hh_pnat (⟨k + 3, by omega⟩ : ℕ+)
  change hh 1 = X (1 : ℕ+) at e₁
  change hh 2 = X (2 : ℕ+) at e₂
  change hh ((k + 2 : ℕ) : ℤ) = X (⟨k + 2, by omega⟩ : ℕ+) at e₃
  change hh ((k + 3 : ℕ) : ℤ) = X (⟨k + 3, by omega⟩ : ℕ+) at e₄
  simp only [sub_zero, show (2 : ℤ) - 1 = 1 by decide, e₁, e₂, e₃, e₄]
  rfl

private theorem twoRowTest_hasInterior (k : ℕ) :
    (diagramInterior (twoRowTest k).cells).Nonempty := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := twoRowTest_beta k
  refine ⟨(0, 1), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Profile.mem_cells.mpr ⟨0, rfl, by simp [h₂], by simp [h₀]; omega⟩
  · change ((1 : ℤ), (2 : ℤ)) ∈ (twoRowTest k).cells
    exact Profile.mem_cells.mpr ⟨1, rfl, by simp [h₃], by simp [h₁]⟩

private theorem empty_row_generator_relation {η : MarkedInner}
    (hη : η.IsLegal) (hEmpty : η.W = ∅) (k : ℕ) :
    cellSchur (diagramInterior η.E) hη.1.1.1.interior ∣
      η.rowSchur hη ⟨k + 2, by omega⟩ * η.rowSchur hη 2 -
        η.rowSchur hη ⟨k + 3, by omega⟩ * η.rowSchur hη 1 := by
  let P := twoRowTest k
  let Φ : Lambda →ₐ[ℚ] Lambda := η.modifiedCompositionMap hη
  obtain ⟨s, hs⟩ := SkewPeriodComparison.modified_map hη P.isConnectedSkew_cells
  let a : ℕ+ := ⟨k + 2, by omega⟩
  let b : ℕ+ := ⟨k + 3, by omega⟩
  let X₀ : ℕ+ → Lambda := fun j => X j
  have hgen (j : ℕ+) : Φ (X₀ j) = η.rowSchur hη j := by
    change η.modifiedCompositionMap hη (X j) = _
    rw [SkewPeriodComparison.modified_map_generator]
    simp only [normalA, hEmpty, Finset.not_nonempty_empty, dite_false, one_pow, one_mul]
  have he : Φ (X₀ a * X₀ 2 - X₀ b * X₀ 1) =
      η.rowSchur hη a * η.rowSchur hη 2 - η.rowSchur hη b * η.rowSchur hη 1 := by
    simp only [map_sub, map_mul, hgen]
  rw [← he]
  have hP : P.schur = X₀ a * X₀ 2 - X₀ b * X₀ 1 := twoRowTest_schur k
  rw [← hP]
  change _ ∣ η.modifiedCompositionMap hη P.schur
  rw [cellSchur_cells] at hs
  rw [hs]
  simp only [normalA, normalB, normalC, hEmpty, Finset.not_nonempty_empty, dite_false,
    one_pow, one_mul]
  have hn : 0 < P.cells.card - span P.cells := by
    rw [card_eq_span_add_interior P.isSkew_cells, Nat.add_sub_cancel_left]
    exact card_pos.mpr (twoRowTest_hasInterior k)
  have hdiv : cellSchur (diagramInterior η.E) hη.1.1.1.interior ∣
      (cellSchur (diagramInterior η.E) hη.1.1.1.interior) ^ (P.cells.card - span P.cells) := by
    refine ⟨(cellSchur (diagramInterior η.E) hη.1.1.1.interior) ^
      (P.cells.card - span P.cells - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hn]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _

private noncomputable def rowAt {η : MarkedInner} (hη : η.IsLegal) (j : ℕ) : Lambda :=
  if hj : 0 < j then η.rowSchur hη ⟨j, hj⟩ else 1

private theorem rowAt_pos {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    rowAt hη j = η.rowSchur hη j := by
  obtain ⟨j, hj⟩ := j
  change (if h : 0 < j then η.rowSchur hη ⟨j, h⟩ else 1) = η.rowSchur hη ⟨j, hj⟩
  rw [dite_eq_left hj]

private theorem schur_congr_diagram {E U : Diagram} (hE : IsSkew E) (hU : IsSkew U)
    (he : E = U) : cellSchur E hE = cellSchur U hU := by
  subst U
  rfl

private theorem rowSchur_one {η : MarkedInner} (hη : η.IsLegal) :
    η.rowSchur hη 1 = cellSchur η.E hη.1.1.1 :=
  schur_congr_diagram _ _ ((η.compose_horizontalRow (by decide : 1 ≤ (1 : ℕ))).trans rowCopies_one)

private theorem row_powers_from_recurrence (K f H : Lambda) (β : ℕ → Lambda)
    (h₁ : β 1 = f) (h₂ : β 2 = H)
    (hrec : ∀ k, K ∣ β (k + 2) * H - β (k + 3) * f) :
    ∀ j : ℕ+, K ∣ β j * f ^ (2 * ((j : ℕ) - 1)) - f ^ (j : ℕ) * H ^ ((j : ℕ) - 1) := by
  have hpow (k : ℕ) : K ∣ β (k + 2) * f ^ k - H ^ (k + 1) := by
    induction k with
    | zero => simp [h₂]
    | succ k ih =>
      have h₃ : K ∣ β (k + 3) * f - β (k + 2) * H :=
        dvd_sub_comm.mp (hrec k)
      have h₄ := dvd_add (dvd_mul_of_dvd_left h₃ (f ^ k)) (dvd_mul_of_dvd_left ih H)
      convert h₄ using 1
      rw [show k.succ + 2 = k + 3 by omega, pow_succ f k, pow_succ H (k + 1)]
      ring
  rintro ⟨j, hj⟩
  change K ∣ β j * f ^ (2 * (j - 1)) - f ^ j * H ^ (j - 1)
  by_cases h : j = 1
  · subst j; simp [h₁]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have he := dvd_mul_of_dvd_left (hpow k) (f ^ (k + 2))
    convert he using 1
    rw [show k + 2 - 1 = k + 1 by omega,
      show 2 * (k + 1) = k + (k + 2) by omega, pow_add f k (k + 2)]
    ring

/-- Actual empty row generators satisfy the needed congruence modulo the full
inner corner. The two-row test is the connected diagram of row lengths `k+2, 2`
with one southeast interior cell. -/
theorem empty_row_generator_congruence {η : MarkedInner} (hη : η.IsLegalEmpty) (j : ℕ+) :
    let f := cellSchur η.E hη.1.1.1.1
    let H := η.rowSchur hη.1 2
    cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ∣
      η.rowSchur hη.1 j * f ^ (2 * ((j : ℕ) - 1)) - f ^ (j : ℕ) * H ^ ((j : ℕ) - 1) := by
  let f := cellSchur η.E hη.1.1.1.1
  let H := η.rowSchur hη.1 2
  have h₁ : rowAt hη.1 1 = f := by
    change rowAt hη.1 ((1 : ℕ+) : ℕ) = f
    rw [rowAt_pos, rowSchur_one]
  have h₂ : rowAt hη.1 2 = H := rowAt_pos hη.1 2
  have hr (k : ℕ) : cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ∣
      rowAt hη.1 (k + 2) * H - rowAt hη.1 (k + 3) * f := by
    have hh := empty_row_generator_relation hη.1 hη.2 k
    dsimp only [f, H]
    rw [← rowSchur_one hη.1]
    simpa only [rowAt, dite_eq_left (show 0 < k + 2 by omega),
      dite_eq_left (show 0 < k + 3 by omega)] using hh
  have h := row_powers_from_recurrence _ f H (rowAt hη.1) h₁ h₂ hr j
  rwa [rowAt_pos] at h

end ActualCorners

section NormalCoordinates

open CornerGluing CornerGluing.MarkedInner SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate

noncomputable local instance normalRatAlgebra (N : ℕ+) : Algebra ℚ (OtherField N) :=
  OreLocalization.instAlgebra

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

private theorem normal_power_dvd {f : Lambda} {k : ℕ}
    (h : (cellSchur D hD.1) ^ k ∣ f) :
    (PowerSeries.X : PowerSeries (OtherField c.top)) ^ k ∣ c.normalPolynomialSeries f :=
  PowerSeries.X_pow_dvd_iff.mpr ((c.normalPolynomialSeries_coeff_vanish_iff f k).mpr h)

private theorem selected_power_dvd {L : Lambda} (hL : L ≠ 0) {r : ℕ}
    (hr : primeOrder (cellSchur D hD.1) L = r) (k : ℕ) :
    (cellSchur D hD.1) ^ (r * k) ∣ L ^ k := by
  have hfin := FiniteMultiplicity.of_prime_left (irreducible_cellSchur hD).prime hL
  have he : emultiplicity (cellSchur D hD.1) L = (r : ℕ∞) := by
    change (emultiplicity (cellSchur D hD.1) L).toNat = r at hr
    rw [hfin.emultiplicity_eq_multiplicity, ENat.toNat_natCast] at hr
    rw [hfin.emultiplicity_eq_multiplicity, hr]
  apply pow_dvd_of_le_emultiplicity
  rw [emultiplicity_pow (irreducible_cellSchur hD).prime, he]
  push_cast
  rw [mul_comm]

private theorem jet_cancel_denominator {F : Type*} [Field F] [Algebra ℚ F]
    (N k : ℕ) (f S A : PowerSeries F) (hf : PowerSeries.constantCoeff f ≠ 0)
    (h : (PowerSeries.X : PowerSeries F) ^ N ∣ S * f ^ k - A) :
    jet N S = jet N (A * f⁻¹ ^ k) := by
  let π := jet (F := F) N
  have h₁ := (jet_eq_iff_dvd N _ _).mpr h
  have hh := congrArg (fun x => x * π f⁻¹ ^ k) h₁
  change π (S * f ^ k) * π f⁻¹ ^ k = π A * π f⁻¹ ^ k at hh
  simp only [map_mul, map_pow, mul_assoc] at hh
  have hInv : π f ^ k * π f⁻¹ ^ k = 1 := by
    rw [← mul_pow, ← map_mul, PowerSeries.mul_inv_cancel f hf, map_one, one_pow]
  rw [hInv, mul_one] at hh
  simpa only [map_mul, map_pow] using hh

private theorem normalized_complement {F : Type*} [Field F] (f H : PowerSeries F)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    1 - H * f⁻¹ ^ 2 = (f ^ 2 - H) * f⁻¹ ^ 2 := by
  rw [sub_mul, ← mul_pow, PowerSeries.mul_inv_cancel f hf, one_pow]

private theorem distribute_normal_power {R : Type*} [CommRing R]
    (P H V A g : R) (h z b : ℕ) :
    P * H ^ h * V ^ z * A ^ b * g ^ (2 * (h + z + b)) =
      P * ((H * g ^ 2) ^ h * (V * g ^ 2) ^ z) * (A * g ^ 2) ^ b := by
  rw [pow_mul g 2 (h + z + b), pow_add (g ^ 2) (h + z) b, pow_add (g ^ 2) h z,
    mul_pow H _ h, mul_pow V _ z, mul_pow A _ b]
  ring

set_option maxHeartbeats 1000000 in
/-- Assemble the precision and residue match in the sibling's actual normal
coordinate, using cleared polynomial congruences. The window and pivot are
literal profiles; no repetition or detector conclusion is an input. -/
theorem exact_defect_from_cleared_probe {n w m t : ℕ}
    (U : Profile n) (W : Profile w) (A : Profile m) (H : Profile t)
    (L : Lambda) (hL : L ≠ 0) {b v r J h z : ℕ}
    (hr : 0 < r) (hb : 0 < b)
    (hprime : primeOrder (cellSchur D hD.1) L = r)
    (hf : c.residueMap U.schur ≠ 0) (hW : c.residueMap W.schur ≠ 0)
    (hH : c.residueMap H.schur ≠ 0) (hV : c.residueMap (U.schur ^ 2 - H.schur) ≠ 0)
    (S Q : Lambda) (β : ℕ+ → Lambda)
    (hQ : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J)
    (hS : S = MvPolynomial.aeval β Q)
    (hRows : ∀ j : ℕ+,
      L ^ b ∣ β j * U.schur ^ (2 * ((j : ℕ) - 1)) - U.schur ^ (j : ℕ) * H.schur ^ ((j : ℕ) - 1))
    (hChain : L ^ b ∣ S * U.schur ^ (2 * (h + z + b)) -
      U.schur ^ (J + v) * H.schur ^ h * (U.schur ^ 2 - H.schur) ^ z * A.schur ^ b)
    (hCore : cellSchur D hD.1 ∣ W.schur * A.schur - U.schur ^ 2) :
    ∃ p₀ p₁ : Polynomial ℚ, IsCoprime p₀ p₁ ∧
      (PowerSeries.X : PowerSeries (OtherField c.top)) ^ (r * b) ∣
        c.originalDeterminantDefect U A H v b p₀ p₁ ∧
      c.residueMap U.schur ^ v / c.residueMap W.schur ^ b =
        Polynomial.aeval (c.residueMap H.schur / c.residueMap U.schur ^ 2) p₀ /
          Polynomial.aeval (c.residueMap H.schur / c.residueMap U.schur ^ 2) p₁ := by
  let φ := c.normalPolynomialSeries.toRatAlgHom
  let f := c.normalPolynomialSeries U.schur
  let H₀ := c.normalPolynomialSeries H.schur
  let A₀ := c.normalPolynomialSeries A.schur
  let W₀ := c.normalPolynomialSeries W.schur
  let u := H₀ * f⁻¹ ^ 2
  let e := A₀ * f⁻¹ ^ 2
  have hf₀ : PowerSeries.constantCoeff f ≠ 0 := by simpa only [f, c.normalPolynomialSeries_constant] using hf
  have hNR (k : ℕ) {P : Lambda} (hp : L ^ k ∣ P) :
      (PowerSeries.X : PowerSeries (OtherField c.top)) ^ (r * k) ∣ c.normalPolynomialSeries P :=
    normal_power_dvd c ((selected_power_dvd (hD := hD) hL hprime k).trans hp)
  have hu₀ : PowerSeries.constantCoeff u ≠ 0 := by
    simp only [u, map_mul, map_pow, PowerSeries.constantCoeff_inv, H₀,
      c.normalPolynomialSeries_constant]
    exact mul_ne_zero hH (pow_ne_zero _ (inv_ne_zero hf₀))
  have hV₀ : PowerSeries.constantCoeff (1 - u) ≠ 0 := by
    rw [show 1 - u = (f ^ 2 - H₀) * f⁻¹ ^ 2 from normalized_complement f H₀ hf₀,
      map_mul, map_pow, PowerSeries.constantCoeff_inv]
    apply mul_ne_zero _ (pow_ne_zero _ (inv_ne_zero hf₀))
    simpa only [f, H₀, map_sub, map_pow, c.normalPolynomialSeries_constant] using hV
  have hS₀ : c.normalPolynomialSeries S = MvPolynomial.aeval (φ ∘ β) Q := by
    change φ S = _
    rw [hS, aeval_map]
  have hRows₀ (j : ℕ+) :
      jet (r * b) ((φ ∘ β) j) = jet (r * b) (f ^ (j : ℕ) * u ^ ((j : ℕ) - 1)) := by
    have hh := hNR b (hRows j)
    simp only [map_sub, map_mul, map_pow] at hh
    have he := jet_cancel_denominator (r * b) (2 * ((j : ℕ) - 1)) f _ _ hf₀ hh
    simpa only [u, mul_pow, ← pow_mul, mul_assoc, φ, Function.comp_apply, RingHom.toRatAlgHom_apply] using he
  have hChain₀ :
      jet (r * b) (c.normalPolynomialSeries S) =
        jet (r * b) (f ^ (J + v) * (u ^ h * (1 - u) ^ z) * e ^ b) := by
    have hh := hNR b hChain
    simp only [map_sub, map_mul, map_pow] at hh
    have he := jet_cancel_denominator (r * b) (2 * (h + z + b)) f _ _ hf₀ hh
    have he' : (f ^ (J + v) * H₀ ^ h * (f ^ 2 - H₀) ^ z * A₀ ^ b) *
        f⁻¹ ^ (2 * (h + z + b)) = f ^ (J + v) * (u ^ h * (1 - u) ^ z) * e ^ b := by
      rw [show 1 - u = (f ^ 2 - H₀) * f⁻¹ ^ 2 from normalized_complement f H₀ hf₀]
      exact distribute_normal_power _ _ _ _ _ h z b
    exact he.trans (congrArg (jet (F := OtherField c.top) (r * b)) he')
  have hh := defect_dvd_of_weighted_probe (r * b) J b v h z f u e _ hf₀ hu₀ hV₀
    (φ ∘ β) Q hQ hS₀ hRows₀ hChain₀
  let B : Polynomial ℚ := Polynomial.X ^ h * (1 - Polynomial.X) ^ z
  have hB : PowerSeries.constantCoeff (Polynomial.aeval u B) ≠ 0 := by
    have hb' : Polynomial.aeval u B = u ^ h * (1 - u) ^ z := by simp [B]
    rw [hb', map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero h hu₀) (pow_ne_zero z hV₀)
  obtain ⟨p₀, p₁, hpq, -, he⟩ := coprime_series_fraction u (probeSpecialization Q) B hB
  change (PowerSeries.X : PowerSeries (OtherField c.top)) ^ (r * b) ∣
    f ^ v * e ^ b - Polynomial.aeval u (probeSpecialization Q) * (Polynomial.aeval u B)⁻¹ at hh
  rw [he] at hh
  refine ⟨p₀, p₁, hpq, hh, ?_⟩
  have hC := normal_power_dvd c (f := W.schur * A.schur - U.schur ^ 2)
    (k := 1) (by simpa only [pow_one] using hCore)
  have hm := residue_match_of_defect_and_core (Nat.mul_pos hr hb) (by decide : 0 < 1)
    f W₀ A₀ u p₀ p₁ hf₀ (by simpa only [W₀, c.normalPolynomialSeries_constant] using hW)
    hh (by simpa only [W₀, A₀, f, map_mul, map_sub, map_pow] using hC)
  simpa only [u, f, W₀, H₀, map_mul, map_pow, PowerSeries.constantCoeff_inv,
    c.normalPolynomialSeries_constant, div_eq_mul_inv, inv_pow] using hm

private theorem pivot_lt_profile_of_corner_dvd {n : ℕ} (P : Profile n)
    (hd : cellSchur D hD.1 ∣
      (jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).det) :
    c.top < P.topVar := by
  by_contra h
  have hle : P.topVar ≤ c.top := le_of_not_gt h
  apply c.not_dvd_lower P.minor_ne_zero _ hd
  rw [P.minorDet_eq_interiorSchur, ← map_integralCellSchur]
  apply mem_supported.mpr
  intro j hj
  exact ((mem_supported.mp P.integralInterior_mem_below) (vars_map _ _ hj)).trans_le hle

private theorem profile_residue_of_pivot_lt {n : ℕ} (P : Profile n) (h : c.top < P.topVar) :
    c.residueMap P.schur ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  rw [schur_eq_det_jtMatrix]
  apply not_dvd_profile_det (hD := hD)
  intro he
  exact (ne_of_lt h) (c.top_eq_profile P he)

private theorem horizontal_profile_span {n t : ℕ} (U : Profile n) (H : Profile t)
    (l : ℤ × ℤ) (hH : originalHorizontalClosure U = translate l H.cells) :
    (H.topVar : ℕ) = 2 * U.topVar.val := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hcomp := span_compose (isConnectedSkew_horizontalRow (by decide : 1 ≤ (2 : ℕ))) hη.1
  have he := congrArg span hH
  rw [span_translate] at he
  change span (η.compose (horizontalRow 2)) = span H.cells at he
  have hper : (span U.cells : ℤ) = η.period := hη.span_eq
  have hzero : (η.width : ℤ) = 0 := hη.width_zero
  rw [he, span_horizontalRow, ← hper, hzero, add_zero,
    H.span_cells_eq_topVar, U.span_cells_eq_topVar] at hcomp
  exact_mod_cast hcomp

private theorem horizontal_profile_schur {n t : ℕ} (U : Profile n) (H : Profile t)
    (l : ℤ × ℤ) (hH : originalHorizontalClosure U = translate l H.cells)
    (hη : (emptyMarkH U.cells).IsLegal) :
    (emptyMarkH U.cells).rowSchur hη 2 = H.schur := by
  change cellSchur (originalHorizontalClosure U) _ = H.schur
  exact cellSchur_eq_profile (originalHorizontalClosure_connected U) H l hH

/-- The profile of the two-cell column. -/
def twoCellColumn : Profile 1 where
  r _ := 1
  g _ := 0
  r_pos _ := by decide
  g_lt_castSucc _ := by decide
  g_lt_succ _ := by decide

private theorem twoCellColumn_beta :
    twoCellColumn.xi 0 = 2 ∧ twoCellColumn.xi 1 = 1 ∧
      twoCellColumn.zeta 0 = 1 ∧ twoCellColumn.zeta 1 = 0 := by
  have h₀ : twoCellColumn.zeta 0 = 1 := by
    norm_num [Profile.zeta, twoCellColumn, Fin.sum_univ_one]
  have h₁ : twoCellColumn.zeta 1 = 0 := twoCellColumn.zeta_last
  refine ⟨?_, ?_, h₀, h₁⟩
  · rw [Profile.xi, h₀]; norm_num [twoCellColumn]
  · rw [Profile.xi, h₁]; norm_num [twoCellColumn]

/-- The two-cell column has Schur polynomial \(h_1^2-h_2\). -/
theorem twoCellColumn_schur : twoCellColumn.schur = X 1 ^ 2 - X 2 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := twoCellColumn_beta
  rw [Profile.schur, Matrix.det_fin_two]
  simp only [Matrix.of_apply, h₀, h₁, h₂, h₃]
  have e₁ := hh_pnat (1 : ℕ+)
  have e₂ := hh_pnat (2 : ℕ+)
  change hh 1 = X (1 : ℕ+) at e₁
  change hh 2 = X (2 : ℕ+) at e₂
  simp only [sub_zero, sub_self, show (2 : ℤ) - 1 = 1 by decide, hh_zero, e₁, e₂, mul_one, pow_two]

private theorem twoCellColumn_span : span twoCellColumn.cells = 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [twoCellColumn.span_cells_eq_topVar, twoCellColumn.topVar_coe, twoCellColumn_beta.1]
  rfl

private theorem twoCellColumn_interior : diagramInterior twoCellColumn.cells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := interior_content_strict twoCellColumn.isConnectedSkew_cells hx
  have hspan := span_eq_of_isConnectedSkew twoCellColumn.isConnectedSkew_cells
  rw [twoCellColumn_span] at hspan
  omega

private theorem horizontal_complement_residue {n t : ℕ} (U : Profile n) (H : Profile t)
    (l : ℤ × ℤ) (hH : originalHorizontalClosure U = translate l H.cells)
    (ht : c.top < U.topVar) :
    c.residueMap (U.schur ^ 2 - H.schur) ≠ 0 := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  have h₁ : η.rowSchur hη 1 = U.schur := by
    rw [rowSchur_one]
    exact cellSchur_cells U
  have h₂ : η.rowSchur hη 2 = H.schur := horizontal_profile_schur U H l hH hη
  obtain ⟨s, hS⟩ := SkewPeriodComparison.modified_map hη twoCellColumn.isConnectedSkew_cells
  have hcs : twoCellColumn.cells.card - span twoCellColumn.cells = 0 := by
    rw [card_eq_span_add_interior twoCellColumn.isSkew_cells, twoCellColumn_interior,
      card_empty, add_zero, Nat.sub_self]
  rw [cellSchur_cells, twoCellColumn_schur, map_sub, map_pow,
    SkewPeriodComparison.modified_map_generator, SkewPeriodComparison.modified_map_generator] at hS
  simp only [MarkedInner.normalA, MarkedInner.normalB, hηE.2, Finset.not_nonempty_empty,
    dite_false, one_pow, one_mul, h₁, h₂, hcs, pow_zero] at hS
  rw [hS, map_mul, map_pow, map_neg, map_one]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  let V := η.compose twoCellColumn.cells
  have hV := hη.connected_compose twoCellColumn.isConnectedSkew_cells
  apply (c.residueMap_ne_zero_iff (cellSchur V hV.1)).mpr
  apply not_dvd_distinct_component hD hV
  intro he
  have htop := congrArg polynomialSpan he
  rw [polynomialSpan_cellSchur hD, polynomialSpan_cellSchur hV, ← c.span_eq] at htop
  have hs := span_compose twoCellColumn.isConnectedSkew_cells hη
  have hper : (span U.cells : ℤ) = η.period := hηE.span_eq
  have hzero : (η.width : ℤ) = 0 := hηE.width_zero
  rw [twoCellColumn_span, ← hper, hzero, add_zero, U.span_cells_eq_topVar, ← htop] at hs
  have hlt : (c.top : ℕ) < U.topVar.val := ht
  omega

/-- For an actual normalized overlap, the row generator congruence and the
shared-core residue are consequences, not extra assumptions about the defect. -/
theorem exact_defect_from_actual_windows {n w m t : ℕ}
    (U : Profile n) (W : Profile w) (A : Profile m) (H : Profile t)
    (s : ℤ) (step x y z' : ℤ × ℤ) (hs : 0 ≤ s) (hst : s < U.xi 0)
    (hstep : content step = s)
    (hwindow : U.cells.filter (fun y => s ≤ content y ∧ content y < U.xi 0) =
      translate step (U.cells.filter fun y => 0 ≤ content y ∧ content y < U.xi 0 - s))
    (hW : translate y W.cells = U.cells.filter (fun y => 0 ≤ content y ∧ content y < U.xi 0 - s))
    (hA : U.cells ∪ translate step U.cells = translate x A.cells)
    (hH : originalHorizontalClosure U = translate z' H.cells)
    (L : Lambda) (hL : L ≠ 0) {b v r J h z : ℕ}
    (hr : 0 < r) (hb : 0 < b) (hv : 0 < v)
    (hprime : primeOrder (cellSchur D hD.1) L = r)
    (hKU : (jtMatrix (fun j : Fin n => U.xi j.succ) (fun j => U.zeta j.castSucc)).det = L ^ b)
    (hKW : (jtMatrix (fun j : Fin w => W.xi j.succ) (fun j => W.zeta j.castSucc)).det = L ^ v)
    (S Q : Lambda)
    (hQ : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J)
    (hS : S = MvPolynomial.aeval ((emptyMarkH U.cells).rowSchur
      (emptyMarkH_isLegal U.isConnectedSkew_cells)) Q)
    (hChain : L ^ b ∣ S * U.schur ^ (2 * (h + z + b)) -
      U.schur ^ (J + v) * H.schur ^ h * (U.schur ^ 2 - H.schur) ^ z * A.schur ^ b) :
    ∃ p₀ p₁ : Polynomial ℚ, IsCoprime p₀ p₁ ∧
      (PowerSeries.X : PowerSeries (OtherField c.top)) ^ (r * b) ∣
        c.originalDeterminantDefect U A H v b p₀ p₁ ∧
      c.residueMap U.schur ^ v / c.residueMap W.schur ^ b =
        Polynomial.aeval (c.residueMap H.schur / c.residueMap U.schur ^ 2) p₀ /
          Polynomial.aeval (c.residueMap H.schur / c.residueMap U.schur ^ 2) p₁ := by
  have hp := (irreducible_cellSchur hD).prime
  have hUC : originalSelectedCount (hD := hD) U = b * r := by
    rw [originalSelectedCount_eq_primeOrder, hKU, primeOrder_pow hp, hprime]
  have hWC : originalSelectedCount (hD := hD) W = v * r := by
    rw [originalSelectedCount_eq_primeOrder, hKW, primeOrder_pow hp, hprime]
  have hUC' : 0 < originalSelectedCount (hD := hD) U := hUC.symm ▸ Nat.mul_pos hb hr
  have hWC' : 0 < originalSelectedCount (hD := hD) W := hWC.symm ▸ Nat.mul_pos hv hr
  have htU := pivot_lt_profile_of_corner_dvd c U (originalSelectedCorner_dvd_of_pos U hUC')
  have htW := pivot_lt_profile_of_corner_dvd c W (originalSelectedCorner_dvd_of_pos W hWC')
  have htH : c.top < H.topVar := by
    change (c.top : ℕ) < (H.topVar : ℕ)
    rw [horizontal_profile_span U H z' hH]
    exact (show (c.top : ℕ) < U.topVar.val from htU).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  have hCore : cellSchur D hD.1 ∣ W.schur * A.schur - U.schur ^ 2 := by
    rw [mul_comm W.schur]
    exact c.originalWindow_cross_difference_dvd U W A s step x y hs hst hstep hwindow hW hA hWC'
  let η := emptyMarkH U.cells
  let hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  have hRows (j : ℕ+) :
      L ^ b ∣ η.rowSchur hη j * U.schur ^ (2 * ((j : ℕ) - 1)) -
        U.schur ^ (j : ℕ) * H.schur ^ ((j : ℕ) - 1) := by
    have hh := empty_row_generator_congruence hηE j
    change cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
      η.rowSchur hη j * (cellSchur U.cells U.isSkew_cells) ^ (2 * ((j : ℕ) - 1)) -
        (cellSchur U.cells U.isSkew_cells) ^ (j : ℕ) * (η.rowSchur hη 2) ^ ((j : ℕ) - 1) at hh
    rw [← U.minorDet_eq_interiorSchur] at hh
    change (jtMatrix (fun j : Fin n => U.xi j.succ) (fun j => U.zeta j.castSucc)).det ∣ _ at hh
    rwa [hKU, cellSchur_cells, horizontal_profile_schur U H z' hH hη] at hh
  exact exact_defect_from_cleared_probe c U W A H L hL hr hb hprime
    (profile_residue_of_pivot_lt c U htU) (profile_residue_of_pivot_lt c W htW)
    (profile_residue_of_pivot_lt c H htH) (horizontal_complement_residue c U H z' hH htU)
    S Q (η.rowSchur hη) hQ hS hRows hChain hCore

end NormalCoordinates

section Polynomialization

private theorem eval_agrees_on_support {A : Type*} [CommRing A] [Algebra ℚ A]
    {φ ψ : Lambda →ₐ[ℚ] A} {T : Set ℕ+} (h : ∀ j ∈ T, φ (X j) = ψ (X j))
    {P : Lambda} (hP : P ∈ supported ℚ T) : φ P = ψ P := by
  have hle : supported ℚ T ≤ AlgHom.equalizer φ ψ := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact hle hP

/-- A triangular empty-generator presentation admits a rational polynomial
specialization fixing all images. Only the nonpivot generators are specialized to
constants: the pivot coordinates are solved in increasing order. -/
theorem triangular_specialization_with_seed (p : ℕ+ → ℕ+) (hp : Function.Injective p)
    (a d : ℕ+ → Lambda) (seed : ℕ+ → ℚ)
    (ha : ∀ j, a j ∈ supported ℚ ((Set.range p)ᶜ))
    (ha₀ : ∀ j, MvPolynomial.eval seed (a j) ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {i : ℕ+ | i < p j}) :
    ∃ ε : Lambda →ₐ[ℚ] Lambda,
      ε.comp (MvPolynomial.aeval fun j => a j * X (p j) + d j) = AlgHom.id ℚ Lambda ∧
        ∀ i ∉ Set.range p, ε (X i) = C (seed i) := by
  classical
  let lower (k : ℕ+) (x : ∀ i, i < k → Lambda) : ℕ+ → Lambda :=
    fun i => if hi : i < k then x i hi else 0
  let F (k : ℕ+) (x : ∀ i, i < k → Lambda) : Lambda :=
    if h : ∃ j, p j = k then
      C (MvPolynomial.eval seed (a h.choose))⁻¹ *
        (X h.choose - MvPolynomial.aeval (lower k x) (d h.choose))
    else C (seed k)
  let wf : WellFounded (α := ℕ+) (· < ·) := wellFounded_lt
  let x : ℕ+ → Lambda := wf.fix F
  let ε : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval x
  have hfix (k : ℕ+) : x k = F k (fun i _ => x i) := WellFounded.fix_eq _ _ _
  have hConst (P : Lambda) (hP : P ∈ supported ℚ ((Set.range p)ᶜ)) :
      ε P = C (MvPolynomial.eval seed P) := by
    let κ := (Algebra.ofId ℚ Lambda).comp (MvPolynomial.aeval seed)
    change ε P = κ P
    apply eval_agrees_on_support _ hP
    intro i hi
    have hno : ¬ ∃ j, p j = i := hi
    simp only [ε, κ, AlgHom.comp_apply, MvPolynomial.aeval_X, Algebra.ofId_apply]
    rw [hfix]
    dsimp only [F]
    rw [dite_eq_right hno]
    rfl
  have hsolve (j : ℕ+) :
      x (p j) = C (MvPolynomial.eval seed (a j))⁻¹ * (X j - ε (d j)) := by
    let hj : ∃ i, p i = p j := ⟨j, rfl⟩
    have hj' : hj.choose = j := hp hj.choose_spec
    have heval : MvPolynomial.aeval (lower (p j) fun i _ => x i) (d j) = ε (d j) := by
      apply eval_agrees_on_support _ (hd j)
      intro i hi
      change i < p j at hi
      simp only [MvPolynomial.aeval_X, lower, dite_eq_left hi, ε]
    have he := hfix (p j)
    simpa only [F, dite_eq_left hj, hj', heval] using he
  refine ⟨ε, ?_, ?_⟩
  swap
  · intro i hi
    change MvPolynomial.aeval x (X i) = C (seed i)
    rw [MvPolynomial.aeval_X, hfix]
    dsimp only [F]
    rw [dite_eq_right (show ¬ ∃ j, p j = i from hi)]
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, map_add, map_mul]
  rw [hConst _ (ha j), show ε (X (p j)) = x (p j) from MvPolynomial.aeval_X _ _, hsolve,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha₀ j), map_one, one_mul, sub_add_cancel]

/-- The triangular substitution has a polynomial left inverse. -/
theorem triangular_specialization (p : ℕ+ → ℕ+) (hp : Function.Injective p)
    (a d : ℕ+ → Lambda) (seed : ℕ+ → ℚ)
    (ha : ∀ j, a j ∈ supported ℚ ((Set.range p)ᶜ))
    (ha₀ : ∀ j, MvPolynomial.eval seed (a j) ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {i : ℕ+ | i < p j}) :
    ∃ ε : Lambda →ₐ[ℚ] Lambda,
      ε.comp (MvPolynomial.aeval fun j => a j * X (p j) + d j) = AlgHom.id ℚ Lambda := by
  obtain ⟨ε, hε, _⟩ := triangular_specialization_with_seed p hp a d seed ha ha₀ hd
  exact ⟨ε, hε⟩

/-- A denominator in the rational image can be removed after polynomial
specialization at a left inverse of the triangular substitution. -/
theorem polynomial_preimage_of_cleared_fraction (Φ ε : Lambda →ₐ[ℚ] Lambda)
    (hε : ε.comp Φ = AlgHom.id ℚ Lambda) (S A B : Lambda) (hB : B ≠ 0)
    (h : Φ B * S = Φ A) : Φ (ε S) = S := by
  have hε' (P : Lambda) : ε (Φ P) = P := DFunLike.congr_fun hε P
  have hB₀ : Φ B ≠ 0 := fun hz => hB (by rw [← hε' B, hz, map_zero])
  have he := congrArg (fun P : Lambda => ε P) h
  simp only [map_mul, hε'] at he
  apply mul_left_cancel₀ hB₀
  rw [← map_mul, he, h]

private abbrev generatorWeight (j : ℕ+) : ℕ := j

private theorem image_monomial_weight (β : ℕ+ → Lambda) (c : ℕ)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous generatorWeight (c * (j : ℕ)))
    (d : ℕ+ →₀ ℕ) (r : ℚ) :
    (MvPolynomial.aeval β (monomial d r)).IsWeightedHomogeneous generatorWeight
      (c * Finsupp.weight generatorWeight d) := by
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
  have he : (∑ j ∈ d.support, d j • (c * (j : ℕ))) =
      c * Finsupp.weight generatorWeight d := by
    simp only [Finsupp.weight_apply, Finsupp.sum, generatorWeight, nsmul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hn := (IsWeightedHomogeneous.prod d.support (fun j => (β j) ^ d j)
    (fun j => d j • (c * (j : ℕ))) (fun j _ => (hβ j).pow (d j))).C_mul r
  rw [he] at hn
  exact hn

/-- Taking the weight-`J` component of a polynomial preimage is valid because
the actual generator weights scale by the same positive factor. -/
theorem image_weight_projection (β : ℕ+ → Lambda) (c J : ℕ) (hc : 0 < c)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous generatorWeight (c * (j : ℕ))) (P : Lambda) :
    weightedHomogeneousComponent generatorWeight (c * J) (MvPolynomial.aeval β P) =
      MvPolynomial.aeval β (weightedHomogeneousComponent generatorWeight J P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, weightedHomogeneousComponent_apply, map_sum, sum_filter]
  apply sum_congr rfl
  intro d _
  have hm := image_monomial_weight β c hβ d (P.coeff d)
  by_cases hd : Finsupp.weight generatorWeight d = J
  · rw [ite_eq_left hd, ← hd, hm.weightedHomogeneousComponent_same]
  · rw [ite_eq_right hd]
    apply hm.weightedHomogeneousComponent_ne
    intro he
    exact hd ((mul_left_cancel₀ hc.ne' he).symm)

open CornerGluing CornerGluing.MarkedInner in
theorem actual_empty_row_affine {n : ℕ} (U : Profile n)
    (j : ℕ+) :
    let η := emptyMarkH U.cells
    let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    ∃ sign : ℕ, ∃ R ∈ supported ℚ {i : ℕ+ | i < U.topVar * j},
      η.rowSchur hη j = ((-1 : Lambda) ^ sign * K ^ (j : ℕ)) * X (U.topVar * j) + R := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let V := η.compose (horizontalRow (j : ℕ))
  have hV : IsConnectedSkew V := hη.isConnectedSkew_compose_horizontalRow_all j.pos
  have hspan : span V = (U.topVar * j : ℕ+) := by
    have hs := span_compose (isConnectedSkew_horizontalRow j.pos) hη
    have he : (span U.cells : ℤ) = η.period := hηE.span_eq
    have hz : (η.width : ℤ) = 0 := hηE.width_zero
    rw [span_horizontalRow, ← he, hz, add_zero, U.span_cells_eq_topVar] at hs
    rw [PNat.mul_coe, Nat.mul_comm]
    exact_mod_cast hs
  have hCorner : cellSchur (diagramInterior V) hV.1.interior = K ^ (j : ℕ) := by
    have hc := SkewPeriodComparison.finite_caps_row hη j.pos
    have hEE : η.E = U.cells := rfl
    simpa only [V, K, normalTheta, normalB, normalC, hηE.2, hEE, Finset.not_nonempty_empty,
      dite_false, one_pow, one_mul, mul_one] using hc
  obtain ⟨p, hps, -, R, hR, hS⟩ := SkewPeriodComparison.cofactor_expansion hV
  have hp : p = U.topVar * j := PNat.coe_injective (hps.trans hspan)
  subst p
  refine ⟨((V.image Prod.fst).card - 1), MvPolynomial.map (Int.castRingHom ℚ) R, ?_, ?_⟩
  · apply mem_supported.mpr
    intro i hi
    exact (mem_supported.mp hR) (vars_map _ _ hi)
  · change cellSchur V hV.1 = _
    rw [hS, hCorner]
    ring

open CornerGluing CornerGluing.MarkedInner in
/-- The actual horizontal empty row substitution admits a polynomial left
inverse over the original rational coefficients. -/
theorem actual_empty_row_specialization {n : ℕ} (U : Profile n) :
    ∃ ε : Lambda →ₐ[ℚ] Lambda,
      ε.comp (MvPolynomial.aeval ((emptyMarkH U.cells).rowSchur
        (emptyMarkH_isLegal U.isConnectedSkew_cells))) = AlgHom.id ℚ Lambda := by
  classical
  let η := emptyMarkH U.cells
  let hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let p : ℕ+ → ℕ+ := fun j => U.topVar * j
  have hp : Function.Injective p := by
    intro i j hij
    apply PNat.coe_injective
    have he := congrArg PNat.val hij
    simp only [p, PNat.mul_coe] at he
    exact (mul_right_injective₀ U.topVar.pos.ne') he
  have hK : K ∈ supported ℚ {i : ℕ+ | i < U.topVar} := by
    unfold K
    rw [← map_integralCellSchur]
    apply mem_supported.mpr
    intro i hi
    exact (mem_supported.mp U.integralInterior_mem_below) (vars_map _ _ hi)
  have hK' : K ∈ supported ℚ ((Set.range p)ᶜ) := by
    refine supported_mono ?_ hK
    intro i hi
    rintro ⟨j, rfl⟩
    have hi' : (p j : ℕ) < U.topVar.val := hi
    rw [show (p j : ℕ) = U.topVar.val * j.val from PNat.mul_coe _ _] at hi'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ j.pos)) hi'
  have he : ∃ seed : ℕ+ → ℚ, MvPolynomial.eval seed K ≠ 0 := by
    by_contra hn
    push Not at hn
    exact (cellSchur_ne_zero (diagramInterior U.cells) U.isSkew_cells.interior)
      (MvPolynomial.funext (fun x => by rw [hn x, map_zero]))
  obtain ⟨seed, hseed⟩ := he
  have haff (j : ℕ+) : ∃ s : ℕ, ∃ R ∈ supported ℚ {i : ℕ+ | i < p j},
      η.rowSchur hη j = ((-1 : Lambda) ^ s * K ^ (j : ℕ)) * X (p j) + R :=
    actual_empty_row_affine U j
  choose s d hd hΦ using haff
  let a : ℕ+ → Lambda := fun j => (-1) ^ s j * K ^ (j : ℕ)
  have ha (j : ℕ+) : a j ∈ supported ℚ ((Set.range p)ᶜ) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      (Subalgebra.pow_mem _ hK' _)
  have ha₀ (j : ℕ+) : MvPolynomial.eval seed (a j) ≠ 0 := by
    simp only [a, map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hseed)
  obtain ⟨ε, hε⟩ := triangular_specialization p hp a d seed ha ha₀ hd
  refine ⟨ε, ?_⟩
  change ε.comp (MvPolynomial.aeval (η.rowSchur hη)) = _
  rw [funext hΦ]
  exact hε
noncomputable local instance lambdaFractionAlgebra : Algebra ℚ (FractionRing Lambda) :=
  OreLocalization.instAlgebra

private noncomputable abbrev toLambdaFraction : Lambda →ₐ[ℚ] FractionRing Lambda :=
  (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom

/-- The normalized generator keeps its `K^j` denominator in the original
fraction field. -/
noncomputable def normalizedRowEval (β : ℕ+ → Lambda) (K : Lambda) :
    Lambda →ₐ[ℚ] FractionRing Lambda :=
  MvPolynomial.aeval fun j => toLambdaFraction (β j) / toLambdaFraction K ^ (j : ℕ)

noncomputable def clearedNumerator (β : ℕ+ → Lambda) (K P : Lambda) (M : ℕ) :
    Lambda :=
  ∑ d ∈ P.support, K ^ (M - Finsupp.weight generatorWeight d) *
    MvPolynomial.aeval β (monomial d (P.coeff d))

theorem clearedNumerator_map (β : ℕ+ → Lambda) (K P : Lambda) (hK : K ≠ 0)
    (M : ℕ) (hM : ∀ d ∈ P.support, Finsupp.weight generatorWeight d ≤ M) :
    toLambdaFraction (clearedNumerator β K P M) = toLambdaFraction K ^ M * normalizedRowEval β K P := by
  classical
  let a := toLambdaFraction K
  have ha : a ≠ 0 := by
    change (algebraMap Lambda (FractionRing Lambda)) K ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hK
  unfold clearedNumerator
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  let w := Finsupp.weight generatorWeight d
  have hw : w ≤ M := hM d hd
  have he : normalizedRowEval β K (monomial d (P.coeff d)) =
      a⁻¹ ^ w * toLambdaFraction (MvPolynomial.aeval β (monomial d (P.coeff d))) := by
    rw [normalizedRowEval, aeval_map]
    change (MvPolynomial.aeval (fun j => toLambdaFraction (β j) / a ^ (j : ℕ))) _ = _
    have hr (j : ℕ+) : toLambdaFraction (β j) / a ^ (j : ℕ) =
        a⁻¹ ^ (j : ℕ) * toLambdaFraction (β j) := by
      rw [div_eq_mul_inv, ← inv_pow, mul_comm]
    simp_rw [hr]
    exact eval_scaled_weight (isWeightedHomogeneous_monomial generatorWeight d (P.coeff d) rfl)
      a⁻¹ (fun j => toLambdaFraction (β j))
  have hp : a ^ M * a⁻¹ ^ w = a ^ (M - w) := by
    calc
      _ = (a ^ (M - w) * a ^ w) * a⁻¹ ^ w := by rw [← pow_add, Nat.sub_add_cancel hw]
      _ = a ^ (M - w) := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
  rw [map_mul, map_pow, he]
  change a ^ (M - w) * _ = a ^ M * (a⁻¹ ^ w * _)
  rw [← mul_assoc, hp]

theorem cleared_numerator_weight (β : ℕ+ → Lambda) {c e : ℕ} (hec : e < c)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous generatorWeight (c * (j : ℕ)))
    (K X₀ P : Lambda) (hK : K.IsWeightedHomogeneous generatorWeight e)
    {x M n : ℕ} (hX : X₀.IsWeightedHomogeneous generatorWeight x)
    (hM : ∀ d ∈ P.support, Finsupp.weight generatorWeight d ≤ M) :
    weightedHomogeneousComponent generatorWeight (e * M + (c - e) * n + x)
        (clearedNumerator β K P M * X₀) =
      K ^ (M - n) * MvPolynomial.aeval β (weightedHomogeneousComponent generatorWeight n P) * X₀ := by
  classical
  rw [clearedNumerator, sum_mul, map_sum, weightedHomogeneousComponent_apply, map_sum,
    mul_sum, sum_mul, sum_filter]
  apply sum_congr rfl
  intro d hd
  let w := Finsupp.weight generatorWeight d
  have he' : e + (c - e) = c := by omega
  have hdeg : (M - w) * e + c * w = e * M + (c - e) * w := by
    calc
      _ = (M - w) * e + (e + (c - e)) * w := by rw [he']
      _ = ((M - w) + w) * e + (c - e) * w := by ring
      _ = _ := by rw [Nat.sub_add_cancel (hM d hd), Nat.mul_comm M e]
  have hh := ((hK.pow (M - w)).mul (image_monomial_weight β c hβ d (P.coeff d))).mul hX
  have hh' : IsWeightedHomogeneous generatorWeight
      (K ^ (M - w) * MvPolynomial.aeval β (monomial d (P.coeff d)) * X₀)
      (e * M + (c - e) * w + x) := by
    rw [← hdeg]
    have he : (M - w) • e = (M - w) * e := nsmul_eq_mul _ _
    rw [he] at hh
    exact hh
  by_cases hw : w = n
  · rw [ite_eq_left hw, ← hw, hh'.weightedHomogeneousComponent_same]
  · rw [ite_eq_right hw]
    apply hh'.weightedHomogeneousComponent_ne
    intro he
    exact hw ((mul_left_cancel₀ (Nat.sub_pos_of_lt hec).ne'
      (Nat.add_left_cancel (Nat.add_right_cancel he))).symm)

/-- Project a normalized fraction identity at a nonzero denominator component
before cancelling the `K` powers. This gives a cleared fraction for the raw
empty row substitution, without a presumed homogeneous fraction representative. -/
theorem raw_fraction_of_normalized_cross (β : ℕ+ → Lambda) (K S A B : Lambda)
    {c e J : ℕ} (hec : e < c) (hK₀ : K ≠ 0) (hB : B ≠ 0)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous generatorWeight (c * (j : ℕ)))
    (hK : K.IsWeightedHomogeneous generatorWeight e)
    (hS : S.IsWeightedHomogeneous generatorWeight (c * J))
    (hCross : normalizedRowEval β K B * toLambdaFraction S =
      toLambdaFraction K ^ J * normalizedRowEval β K A) :
    ∃ A' B' : Lambda, B' ≠ 0 ∧ MvPolynomial.aeval β B' * S = MvPolynomial.aeval β A' := by
  classical
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hB
  let n := Finsupp.weight generatorWeight d
  let M := J + B.support.sup (Finsupp.weight generatorWeight) +
    A.support.sup (Finsupp.weight generatorWeight)
  have hM₁ (f : ℕ+ →₀ ℕ) (hf : f ∈ B.support) :
      Finsupp.weight generatorWeight f ≤ M := by
    exact (Finset.le_sup (f := Finsupp.weight generatorWeight) hf).trans (by dsimp [M]; omega)
  have hM₂ (f : ℕ+ →₀ ℕ) (hf : f ∈ A.support) :
      Finsupp.weight generatorWeight f ≤ M := by
    exact (Finset.le_sup (f := Finsupp.weight generatorWeight) hf).trans (by dsimp [M]; omega)
  have hnM : J + n ≤ M := by
    have hn : n ≤ B.support.sup (Finsupp.weight generatorWeight) :=
      Finset.le_sup (f := Finsupp.weight generatorWeight) (MvPolynomial.mem_support_iff.mpr hd)
    dsimp [M]
    omega
  have hClear : clearedNumerator β K B M * S = clearedNumerator β K A M * K ^ J := by
    apply IsFractionRing.injective Lambda (FractionRing Lambda)
    change toLambdaFraction _ = toLambdaFraction _
    rw [map_mul, map_mul, map_pow, clearedNumerator_map β K B hK₀ M hM₁,
      clearedNumerator_map β K A hK₀ M hM₂, mul_assoc, hCross]
    ac_rfl
  have hkJ : (K ^ J).IsWeightedHomogeneous generatorWeight (e * J) := by
    rw [Nat.mul_comm e J]
    exact hK.pow J
  have hL := cleared_numerator_weight β hec hβ K S B hK hS hM₁ (n := n)
  have hR := cleared_numerator_weight β hec hβ K (K ^ J) A hK hkJ hM₂ (n := J + n)
  have hw : e * M + (c - e) * n + c * J = e * M + (c - e) * (J + n) + e * J := by
    have he : c = (c - e) + e := (Nat.sub_add_cancel hec.le).symm
    conv_lhs => rhs; rw [he]
    ring
  have hh := congrArg (weightedHomogeneousComponent generatorWeight (e * M + (c - e) * n + c * J)) hClear
  rw [hL, hw, hR] at hh
  let A' := weightedHomogeneousComponent generatorWeight (J + n) A
  let B' := weightedHomogeneousComponent generatorWeight n B
  have hB' : B' ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Lambda => P.coeff d) hz
    change B'.coeff d = (0 : Lambda).coeff d at he
    have hzero : (0 : Lambda).coeff d = 0 := by rfl
    exact hd (by simpa only [B', coeff_weightedHomogeneousComponent, n, ite_true, hzero] using he)
  refine ⟨A', B', hB', ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (M - n) hK₀)
  change K ^ (M - n) * MvPolynomial.aeval β B' * S =
    K ^ (M - (J + n)) * MvPolynomial.aeval β A' * K ^ J at hh
  convert hh using 1
  · ring
  · have hs : M - (J + n) + J = M - n := by omega
    have he : K ^ (M - (J + n)) * K ^ J = K ^ (M - n) := by rw [← pow_add, hs]
    calc
      _ = (K ^ (M - (J + n)) * K ^ J) * MvPolynomial.aeval β A' := by rw [he]
      _ = _ := by ring


open CornerGluing CornerGluing.MarkedInner in
/-- The unit-multiplier case of `lem:polynomialization` for the actual empty
candidate row map, in a cleared form of membership in its normalized image field. -/
theorem actual_weighted_preimage_of_normalized_cross {n c e J : ℕ} (U : Profile n)
    (S A B : Lambda) (hec : e < c) (hB : B ≠ 0)
    (hβ : ∀ j, (((emptyMarkH U.cells).rowSchur
      (emptyMarkH_isLegal U.isConnectedSkew_cells)) j).IsWeightedHomogeneous
        generatorWeight (c * (j : ℕ)))
    (hK : IsWeightedHomogeneous generatorWeight
      (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) e)
    (hS : S.IsWeightedHomogeneous generatorWeight (c * J))
    (hCross : let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K B * toLambdaFraction S =
        toLambdaFraction K ^ J * normalizedRowEval β K A) :
    ∃ Q : Lambda, Q.IsWeightedHomogeneous generatorWeight J ∧
      MvPolynomial.aeval ((emptyMarkH U.cells).rowSchur
        (emptyMarkH_isLegal U.isConnectedSkew_cells)) Q = S := by
  let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let Φ : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval β
  have hK₀ : K ≠ 0 := cellSchur_ne_zero _ _
  obtain ⟨A', B', hB', h'⟩ := raw_fraction_of_normalized_cross β K S A B hec hK₀ hB hβ hK hS hCross
  obtain ⟨ε, hε⟩ := actual_empty_row_specialization U
  have hpre : Φ (ε S) = S := polynomial_preimage_of_cleared_fraction Φ ε hε S A' B' hB' h'
  refine ⟨weightedHomogeneousComponent generatorWeight J (ε S),
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  have h := image_weight_projection β c J (by omega) hβ (ε S)
  change weightedHomogeneousComponent generatorWeight (c * J) (Φ (ε S)) = _ at h
  rw [hpre, hS.weightedHomogeneousComponent_same] at h
  exact h.symm

end Polynomialization

section Intrinsic

open CornerGluing SkewCornerDescent SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate

noncomputable local instance intrinsicRatAlgebra (N : ℕ+) : Algebra ℚ (OtherField N) :=
  OreLocalization.instAlgebra

/-- The three literal ways adjacent copies meet in the source probe. -/
inductive EdgeKind
  | horizontal
  | vertical
  | overlap
  deriving DecidableEq

private theorem edge_product_partition {R : Type*} [CommMonoid R]
    (s : Finset ℕ) (k : ℕ → EdgeKind) (f : ℕ → R) (H V A : R)
    (hf : ∀ j ∈ s, f j = match k j with
      | .horizontal => H | .vertical => V | .overlap => A) :
    ∏ j ∈ s, f j = H ^ #(s.filter fun j => k j = .horizontal) *
      V ^ #(s.filter fun j => k j = .vertical) * A ^ #(s.filter fun j => k j = .overlap) := by
  have hg (j : ℕ) (hj : j ∈ s) :
      f j = (if k j = .horizontal then H else 1) *
        (if k j = .vertical then V else 1) * (if k j = .overlap then A else 1) := by
    rw [hf j hj]
    cases k j <;> simp
  rw [prod_congr rfl hg, prod_mul_distrib, prod_mul_distrib]
  simp only [prod_ite, prod_const, one_pow, mul_one]

/-- The Schur product for all actual edge profiles keeps one factor per
occurrence. Vertical edges use the genuine complementary closure, with the
sign fixed by its actual empty composition law. -/
theorem actual_edge_products {n a h₀ : ℕ} (U : Profile n) (A : Profile a) (H : Profile h₀)
    (step x y : ℤ × ℤ) (hA : U.cells ∪ translate step U.cells = translate x A.cells)
    (hH : originalHorizontalClosure U = translate y H.cells)
    (E : ℕ → Σ m : ℕ, Profile m) (k : ℕ → EdgeKind) (b h z : ℕ)
    (hmem : ∀ j < h + z + b, ∃ s : ℤ × ℤ,
      (match k j with
        | .horizontal => originalHorizontalClosure U
        | .vertical => originalVerticalClosure U
        | .overlap => U.cells ∪ translate step U.cells) = translate s (E j).2.cells)
    (hh : #((range (h + z + b)).filter fun j => k j = .horizontal) = h)
    (hz : #((range (h + z + b)).filter fun j => k j = .vertical) = z)
    (hb : #((range (h + z + b)).filter fun j => k j = .overlap) = b) :
    (∏ j ∈ range (h + z + b), (E j).2.schur) =
      H.schur ^ h * (U.schur ^ 2 - H.schur) ^ z * A.schur ^ b := by
  have hHs := cellSchur_eq_profile (originalHorizontalClosure_connected U) H y hH
  have hVs :
      cellSchur (originalVerticalClosure U) (originalVerticalClosure_connected U).1 =
        U.schur ^ 2 - H.schur := by
    have he := empty_closure_schur_complement U
    rw [hHs] at he
    linear_combination he
  have hAc : IsConnectedSkew (U.cells ∪ translate step U.cells) :=
    hA ▸ isConnectedSkew_translate x A.isConnectedSkew_cells
  have hAs := cellSchur_eq_profile hAc A x hA
  have hLabel (j : ℕ) (hj : j ∈ range (h + z + b)) :
      (E j).2.schur = match k j with
        | .horizontal => H.schur | .vertical => U.schur ^ 2 - H.schur | .overlap => A.schur := by
    obtain ⟨s, hs⟩ := hmem j (mem_range.mp hj)
    cases hk : k j with
    | horizontal =>
      rw [hk] at hs
      exact (cellSchur_eq_profile (originalHorizontalClosure_connected U) _ s hs).symm.trans hHs
    | vertical =>
      rw [hk] at hs
      exact (cellSchur_eq_profile (originalVerticalClosure_connected U) _ s hs).symm.trans hVs
    | overlap =>
      rw [hk] at hs
      exact (cellSchur_eq_profile hAc _ s hs).symm.trans hAs
  rw [edge_product_partition _ k _ _ _ _ hLabel, hh, hz, hb]

set_option maxHeartbeats 1000000 in
/-- Square-cap root reduction on the actual normalized windows and the actual
opposite-end frames of the source row probe. The homogeneous polynomial
preimage is a separate input. The exact residue, coprime rational representative,
and the strict lower bound on the unchanged defect are all derived. -/
theorem square_cap_root_of_frames_and_preimage
    {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {n w m t : ℕ} (U : Profile (n + 1)) (W : Profile w) (A : Profile m) (H : Profile t)
    (s δ : ℤ) (step x y z' : ℤ × ℤ)
    (hδ : 0 < δ) (hstep : content step = s)
    (hwindow : U.cells.filter (fun y => s ≤ content y ∧ content y < U.xi 0) =
      translate step (U.cells.filter fun y => 0 ≤ content y ∧ content y < U.xi 0 - s))
    (hW : translate y W.cells = U.cells.filter (fun y => 0 ≤ content y ∧ content y < U.xi 0 - s))
    (hA : U.cells ∪ translate step U.cells = translate x A.cells)
    (hH : originalHorizontalClosure U = translate z' H.cells)
    (hcutHi : diagLo U.cells s = diagHi U.cells s)
    (hcutLo : diagLo U.cells (U.xi 0 - s) = diagHi U.cells (U.xi 0 - s))
    (hprevHi : diagLo U.cells (s - 1) = diagHi U.cells (s - 1))
    (hprevLo : diagLo U.cells (U.xi 0 - s - 1) = diagHi U.cells (U.xi 0 - s - 1))
    (hmax : ∀ C ∈ edgeComponents (diagramInterior U.cells), span C ≤ (c.top : ℕ))
    (Λ : Lambda) {b v r J h z : ℕ}
    (hv : 0 < v) (hvb : v + 2 ≤ b) (hr : 0 < r) (hcop : b.Coprime v)
    (hprime : primeOrder (cellSchur D hD.1) Λ = r)
    (hKU : (jtMatrix (fun j : Fin (n + 1) => U.xi j.succ)
      (fun j => U.zeta j.castSucc)).det = Λ ^ b)
    (hKW : (jtMatrix (fun j : Fin w => W.xi j.succ) (fun j => W.zeta j.castSucc)).det = Λ ^ v)
    (hspan : U.xi 0 = (b : ℤ) * δ) (hsspan : s = ((b - v : ℕ) : ℤ) * δ)
    (lo prevlo hi prevhi : ℤ × ℤ)
    (hlo : lo ∈ U.cells) (hprevlo : prevlo ∈ U.cells)
    (hhi : hi ∈ U.cells) (hprevhi : prevhi ∈ U.cells)
    (hclo : content lo = U.xi 0 - s) (hcprevlo : content prevlo = U.xi 0 - s - 1)
    (hchi : content hi = s) (hcprevhi : content prevhi = s - 1)
    (hdir : lo.2 = prevlo.2 ↔ hi.2 = prevhi.2)
    {ω : MarkedInner} (hω : ω.IsLegal)
    {c₀ e₀ : ℕ} (hGrade : e₀ < c₀) (F G : Lambda) (hG : G ≠ 0)
    (hβ : ∀ j, (((emptyMarkH U.cells).rowSchur
      (emptyMarkH_isLegal U.isConnectedSkew_cells)) j).IsWeightedHomogeneous
        generatorWeight (c₀ * (j : ℕ)))
    (hK : IsWeightedHomogeneous generatorWeight
      (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) e₀)
    (hS : (ω.rowSchur hω ⟨b + 1, by omega⟩).IsWeightedHomogeneous generatorWeight (c₀ * J))
    (hCross : let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * toLambdaFraction (ω.rowSchur hω ⟨b + 1, by omega⟩) =
        toLambdaFraction K ^ J * normalizedRowEval β K F)
    (P E : ℕ → Σ k : ℕ, Profile k)
    (hStart : (P 0).2.schur = U.schur)
    (hTerminal : ∃ a, ω.compose (horizontalRow (b + 1)) =
      translate a (P (h + z + b)).2.cells)
    (hLength : J + v = h + z + b + 1)
    (hFrames : ∀ j < h + z + b, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2)
    (edge : ℕ → EdgeKind)
    (hEdgeCells : ∀ j < h + z + b, ∃ u : ℤ × ℤ,
      (match edge j with
        | .horizontal => originalHorizontalClosure U
        | .vertical => originalVerticalClosure U
        | .overlap => U.cells ∪ translate step U.cells) = translate u (E j).2.cells)
    (hhCount : #((range (h + z + b)).filter fun j => edge j = .horizontal) = h)
    (hzCount : #((range (h + z + b)).filter fun j => edge j = .vertical) = z)
    (hbCount : #((range (h + z + b)).filter fun j => edge j = .overlap) = b) :
    ∃ T : Diagram, IsConnectedSkew T ∧ span T = δ.toNat ∧
      (emptyMarkH T).IsLegal ∧ 2 ≤ T.card ∧
      (∃ x ∈ T, ∃ y ∈ T, x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      2 ≤ (horizontalRow b).card ∧ 2 ≤ (verticalColumn b).card ∧
      (U.cells = (emptyMarkH T).compose (horizontalRow b) ∨
        U.cells = (emptyMarkH T).compose (verticalColumn b)) := by
  have hb : 0 < b := by omega
  have hΛ : Λ ≠ 0 := by
    intro hz
    rw [hz, zero_pow hb.ne'] at hKU
    exact U.minor_ne_zero hKU
  have hs : 0 ≤ s := by rw [hsspan]; positivity
  have hst : s < U.xi 0 := by
    rw [hsspan, hspan]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show b - v < b by omega)) hδ
  let S := ω.rowSchur hω ⟨b + 1, by omega⟩
  obtain ⟨Q, hQ, hImage⟩ :=
    actual_weighted_preimage_of_normalized_cross U S F G hGrade hG hβ hK hS hCross
  have hEdges := actual_edge_products U A H step x z' hA hH E edge b h z
    hEdgeCells hhCount hzCount hbCount
  obtain ⟨a, ha⟩ := hTerminal
  have hSchur : S = (P (h + z + b)).2.schur :=
    cellSchur_eq_profile (hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_le_succ (Nat.zero_le b))) _ a ha
  have hChain :
      Λ ^ b ∣ S * U.schur ^ (2 * (h + z + b)) -
        U.schur ^ (J + v) * H.schur ^ h * (U.schur ^ 2 - H.schur) ^ z * A.schur ^ b := by
    have hh := actual_chain_cleared_of_frames U P E (h + z + b) hStart hFrames
    rw [← U.minorDet_eq_interiorSchur] at hh
    change (jtMatrix (fun j : Fin (n + 1) => U.xi j.succ)
      (fun j => U.zeta j.castSucc)).det ∣ _ at hh
    rw [hKU, ← hSchur, hEdges, ← hLength] at hh
    convert hh using 1; ring
  obtain ⟨p₀, p₁, hpq, hPrecision, hResidue⟩ :=
    exact_defect_from_actual_windows c U W A H s step x y z' hs hst hstep
      hwindow hW hA hH Λ hΛ hr hb hv hprime hKU hKW S Q hQ hImage.symm hChain
  have hex := defect_order_exceeds hr hv (show v ≤ b by omega) _ hPrecision
  rcases c.originalIntrinsic_order_or_literal_root U W A H s step x y z' hs hstep
    hwindow hW hA hH hcutHi hcutLo hprevHi hprevLo hmax Λ b v r hv hvb hr hcop hprime
    hKU hKW δ hspan hsspan p₀ p₁ hpq hResidue lo prevlo hi prevhi
    hlo hprevlo hhi hprevhi hclo hcprevlo hchi hcprevhi hdir with hsmall | hroot
  · exact (not_le_of_gt hex hsmall).elim
  · exact hroot

end Intrinsic

section LiteralBands

open CornerGluing CornerGluing.MarkedInner

/-- An actual copy in an empty composition with distinct outer contents occupies
its entire content band and no other copy meets that band. -/
theorem literal_empty_copy_window {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : V.Nonempty) (hinj : (V : Set (ℤ × ℤ)).InjOn content) {d : ℤ × ℤ} (hd : d ∈ V) :
    let η := emptyMarkH U.cells
    let base := content d * U.xi 0
    (η.compose V).filter (fun z => base ≤ content z ∧ content z < base + U.xi 0) =
      translate (η.origin V d) U.cells := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hp : η.period = U.xi 0 := by
    have he := hη.span_eq
    change (span U.cells : ℤ) = η.period at he
    rw [U.span_cells_eq_topVar, U.topVar_coe] at he
    exact he.symm
  have hpos : 0 < U.xi 0 := hp ▸ hη.period_pos
  have hcont (d' : ℤ × ℤ) :
      content (η.origin V d') = content d' * U.xi 0 := by
    rw [η.content_origin, hp]
  have hcopy (d' z : ℤ × ℤ) (hz : z ∈ translate (η.origin V d') U.cells) :
      content d' * U.xi 0 ≤ content z ∧ content z < content d' * U.xi 0 + U.xi 0 := by
    have hh := U.content_bounds_cells (mem_translate.mp hz)
    rw [MarkedInner.content_sub, hcont] at hh
    omega
  ext z
  rw [mem_filter, MarkedInner.compose_of_ordinary hV (by simp [emptyMarkH, AttachCase.IsMixed])]
  constructor
  · rintro ⟨⟨d', hd', hz⟩, hlo, hhi⟩
    have hb := hcopy d' z hz
    have he : content d' = content d := by
      rcases lt_trichotomy (content d') (content d) with h | h | h
      · have hm := mul_le_mul_of_nonneg_right (show content d' + 1 ≤ content d by omega) hpos.le
        rw [add_mul, one_mul] at hm
        omega
      · exact h
      · have hm := mul_le_mul_of_nonneg_right (show content d + 1 ≤ content d' by omega) hpos.le
        rw [add_mul, one_mul] at hm
        omega
    exact hinj hd' hd he ▸ hz
  · intro hz
    exact ⟨⟨d, hd, hz⟩, hcopy d z hz⟩

/-- Restricting any complete subband inside a particular copy commutes with the
literal translation of that copy. -/
theorem literal_empty_copy_subband {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : V.Nonempty) (hinj : (V : Set (ℤ × ℤ)).InjOn content) {d : ℤ × ℤ} (hd : d ∈ V)
    (l r : ℤ) (hl : 0 ≤ l) (hr : r ≤ U.xi 0) :
    let η := emptyMarkH U.cells
    let base := content d * U.xi 0
    (η.compose V).filter (fun z => base + l ≤ content z ∧ content z < base + r) =
      translate (η.origin V d) (U.cells.filter fun z => l ≤ content z ∧ content z < r) := by
  let η := emptyMarkH U.cells
  let base := content d * U.xi 0
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hp : η.period = U.xi 0 := by
    have he := hη.span_eq
    change (span U.cells : ℤ) = η.period at he
    rw [U.span_cells_eq_topVar, U.topVar_coe] at he
    exact he.symm
  have hbase : content (η.origin V d) = base := by rw [η.content_origin, hp]
  have hr' : r ≤ U.xi 0 := hr
  let B := (η.compose V).filter (fun z => base ≤ content z ∧ content z < base + U.xi 0)
  have hB : B = translate (η.origin V d) U.cells := literal_empty_copy_window U hV hinj hd
  have hf : (η.compose V).filter (fun z => base + l ≤ content z ∧ content z < base + r) =
      B.filter (fun z => base + l ≤ content z ∧ content z < base + r) := by
    ext z
    simp only [B, mem_filter]
    exact ⟨fun ⟨hz, hlo, hhi⟩ => ⟨⟨hz, by omega, by omega⟩, hlo, hhi⟩, fun h => ⟨h.1.1, h.2⟩⟩
  change (η.compose V).filter (fun z => base + l ≤ content z ∧ content z < base + r) = _
  rw [hf, hB]
  ext z
  change (z ∈ (translate (η.origin V d) U.cells).filter
      (fun z => base + l ≤ content z ∧ content z < base + r)) ↔
      z ∈ translate (η.origin V d) (U.cells.filter
        (fun z => l ≤ content z ∧ content z < r))
  rw [mem_filter, mem_translate, mem_translate, mem_filter, MarkedInner.content_sub, hbase]
  exact and_congr_right (fun _ => by omega)

/-- Transport the complete equal-width end bands of an actually nested source
inner to the literal overlap of its candidate inner. The overlap displacement
is the source shift minus the displacement between the two outer copies. -/
theorem literal_cap_transfer {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : V.Nonempty) (hinj : (V : Set (ℤ × ℤ)).InjOn content)
    {lo hi : ℤ × ℤ} (hlo : lo ∈ V) (hhi : hi ∈ V) (w : ℤ)
    (hw : w ≤ U.xi 0) (move : ℤ × ℤ)
    (hm : content move = content hi * U.xi 0 + (U.xi 0 - w) - content lo * U.xi 0)
    (hEq : ((emptyMarkH U.cells).compose V).filter
        (fun z => content hi * U.xi 0 + (U.xi 0 - w) ≤ content z ∧
          content z < content hi * U.xi 0 + U.xi 0) =
      translate move (((emptyMarkH U.cells).compose V).filter
        (fun z => content lo * U.xi 0 + 0 ≤ content z ∧ content z < content lo * U.xi 0 + w))) :
    ∃ step : ℤ × ℤ, content step = U.xi 0 - w ∧
      U.cells.filter (fun z => U.xi 0 - w ≤ content z ∧ content z < U.xi 0) =
        translate step (U.cells.filter fun z => 0 ≤ content z ∧ content z < w) := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hp : η.period = U.xi 0 := by
    have he := hη.span_eq
    change (span U.cells : ℤ) = η.period at he
    rw [U.span_cells_eq_topVar, U.topVar_coe] at he
    exact he.symm
  have he := hEq
  rw [literal_empty_copy_subband U hV hinj hhi (U.xi 0 - w) (U.xi 0) (sub_nonneg.mpr hw) le_rfl,
    literal_empty_copy_subband U hV hinj hlo 0 w le_rfl hw] at he
  let a := η.origin V hi
  let b := η.origin V lo
  refine ⟨-a + (move + b), ?_, ?_⟩
  · have ha : content a = content hi * U.xi 0 := by rw [η.content_origin, hp]
    have hb : content b = content lo * U.xi 0 := by rw [η.content_origin, hp]
    rw [content_add, content_add, show content (-a) = -content a by simp [content]; ring,
      ha, hb, hm]
    ring
  · have hh := congrArg (CornerGluing.translate (-a)) he
    simpa only [a, b, η, translate_translate, neg_add_cancel, translate_zero] using hh

/-- Actual intervals of the source row of translates are forced by the
ordinary displacement. No overlap is inferred merely from a function equality. -/
theorem source_row_content_interval {ω : MarkedInner} (hω : ω.IsLegal) {k : ℕ} (hk : 1 ≤ k) :
    (span (ω.compose (horizontalRow k)) : ℤ) = (k : ℤ) * ω.period + ω.width := by
  rw [span_compose (isConnectedSkew_horizontalRow hk) hω, span_horizontalRow]

/-- A singleton cut diagonal is unchanged, up to row translation, when read
inside an empty copy band and then in the full source inner. -/
theorem literal_empty_copy_singleton_cut {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : V.Nonempty) (hinj : (V : Set (ℤ × ℤ)).InjOn content) {d : ℤ × ℤ} (hd : d ∈ V)
    (i : ℤ) (hi₀ : 0 ≤ i) (hi : i < U.xi 0)
    (hSingle : diagLo ((emptyMarkH U.cells).compose V) (content d * U.xi 0 + i) =
      diagHi ((emptyMarkH U.cells).compose V) (content d * U.xi 0 + i)) :
    diagLo U.cells i = diagHi U.cells i := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hp : η.period = U.xi 0 := by
    have he := hη.span_eq
    change (span U.cells : ℤ) = η.period at he
    rw [U.span_cells_eq_topVar, U.topVar_coe] at he
    exact he.symm
  have hiU : i ∈ contents U.cells := by
    apply (isConnectedSkew_iff_diagonal.mp U.isConnectedSkew_cells).mem_contents_iff.mpr
    rw [U.minContent_cells, U.maxContent_cells]
    exact ⟨hi₀, by omega⟩
  let lo := (diagLo U.cells i, diagLo U.cells i + i)
  let hi' := (diagHi U.cells i, diagHi U.cells i + i)
  let a := η.origin V d
  have hlo : lo ∈ U.cells := diagLo_mem hiU
  have hhi : hi' ∈ U.cells := diagHi_mem hiU
  have hac : content a = content d * U.xi 0 := by rw [η.content_origin, hp]
  have hcopy := literal_empty_copy_window U hV hinj hd
  have hmem (z : ℤ × ℤ) (hz : z ∈ U.cells) :
      a + z ∈ η.compose V := by
    have h := mem_translate.mpr (show a + z - a ∈ U.cells by simpa only [add_sub_cancel_left] using hz)
    rw [← hcopy] at h
    exact (mem_filter.mp h).1
  have hclo : content (a + lo) = content d * U.xi 0 + i := by
    rw [content_add, hac, content_mk_add]
  have hchi : content (a + hi') = content d * U.xi 0 + i := by
    rw [content_add, hac, content_mk_add]
  have he := SkewCornerDescent.Matrix.private_diagonal_cells_eq hSingle (hmem lo hlo)
    (hmem hi' hhi) hclo hchi
  have hj := congrArg Prod.fst he
  change a.1 + diagLo U.cells i = a.1 + diagHi U.cells i at hj
  omega

end LiteralBands

section ChainCells

open CornerGluing CornerGluing.MarkedInner

/-- The row probe is literally the nested array of translated inner copies. -/
theorem source_nested_row_cells {n : ℕ} (U : Profile n) {ω : MarkedInner} {V : Diagram}
    (hV : V.Nonempty) (t : ℤ × ℤ)
    (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    {r : ℕ} (hr : 1 ≤ r) :
    ω.compose (horizontalRow r) = (range r).biUnion fun j =>
      V.biUnion fun d => translate ((j : ℤ) • ω.v + t + (emptyMarkH U.cells).origin V d) U.cells := by
  ext x
  rw [ω.compose_horizontalRow hr]
  simp only [rowCopies, mem_biUnion, mem_range]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [hE, mem_translate, mem_translate,
    MarkedInner.compose_of_ordinary hV (by simp [emptyMarkH, AttachCase.IsMixed])]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [mem_translate, mem_translate]
  change x - (j : ℤ) • ω.v - t - (emptyMarkH U.cells).origin V d ∈ U.cells ↔ _
  rw [sub_sub, sub_sub, ← add_assoc]

/-- A literal translate commutes with selecting a content interval when its
two ends are shifted by the same content displacement. -/
private theorem filter_translate_band (D : Diagram) (v : ℤ × ℤ) (l r : ℤ) :
    (translate v D).filter (fun x => l + content v ≤ content x ∧ content x < r + content v) =
      translate v (D.filter fun x => l ≤ content x ∧ content x < r) := by
  ext x
  rw [mem_filter, mem_translate, mem_translate, mem_filter, MarkedInner.content_sub]
  exact and_congr_right (fun _ => by omega)

/-- Two cuts at opposite content ends leave the entire central copy, even if
their intervals share cells on both sides of the central seam. -/
theorem intersected_chain_bands {D : Diagram} (l l' r r' : ℤ)
    (hl : l ≤ l') (hr : r ≤ r') :
    D.filter (fun x => l ≤ content x ∧ content x < r) ∩
      D.filter (fun x => l' ≤ content x ∧ content x < r') =
      D.filter (fun x => l' ≤ content x ∧ content x < r) := by
  ext x
  simp only [mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2.2.1, h.1.2.2⟩,
    fun h => ⟨⟨h.1, hl.trans h.2.1, h.2.2⟩, ⟨h.1, h.2.1, h.2.2.trans_le hr⟩⟩⟩

open SkewCornerDescent.Matrix.SelectedCoordinate in
private theorem upper_end_translation_content {n m : ℕ} (P : Profile n) (Q : Profile m)
    (l : ℤ) (v : ℤ × ℤ) (hl : 0 ≤ l) (ht : l < P.xi 0)
    (h : Q.cells = translate v (P.cells.filter fun x => l ≤ content x ∧ content x < P.xi 0)) :
    content v = -l := by
  let B := P.cells.filter fun x => l ≤ content x ∧ content x < P.xi 0
  have hm : l ∈ contents P.cells := by
    apply (isConnectedSkew_iff_diagonal.mp P.isConnectedSkew_cells).mem_contents_iff.mpr
    rw [P.minContent_cells, P.maxContent_cells]
    exact ⟨hl, by omega⟩
  have hlmem : l ∈ contents B := by
    obtain ⟨p, hp⟩ := mem_contents_iff.mp hm
    have hcell : (p, p + l) ∈ B :=
      mem_filter.mpr ⟨hp, by rw [content_mk_add]; exact ⟨le_rfl, ht⟩⟩
    exact mem_contents_iff.mpr ⟨p, hcell⟩
  have hb : minContent B = l := by
    apply minContent_eq_of hlmem
    intro k hk
    obtain ⟨p, hp⟩ := mem_contents_iff.mp hk
    simpa only [content_mk_add] using (mem_filter.mp hp).2.1
  have hB : B.Nonempty := by
    obtain ⟨p, hp⟩ := mem_contents_iff.mp hlmem
    exact ⟨_, hp⟩
  have he := congrArg minContent h
  change minContent Q.cells = minContent (translate v B) at he
  rw [Q.minContent_cells, minContent_translate hB, hb] at he
  omega

private theorem profile_translation_row_zero {n : ℕ} (U : Profile n) (t : ℤ × ℤ)
    (h : translate t U.cells = U.cells) : t.1 = 0 := by
  have hm := U.row_left_mem_cells 0
  let x : ℤ × ℤ := (0, U.zeta 0)
  have hx : x ∈ U.cells := by
    simpa only [x, Fin.val_zero, Nat.cast_zero, add_zero] using hm
  have ha : x + t ∈ U.cells := h ▸ mem_translate.mpr
    (show x + t - t ∈ U.cells by simpa only [add_sub_cancel_right] using hx)
  have hb : x - t ∈ U.cells := mem_translate.mp (h.symm ▸ hx)
  obtain ⟨i, hi, _⟩ := Profile.mem_cells.mp ha
  obtain ⟨j, hj, _⟩ := Profile.mem_cells.mp hb
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℤ) := by positivity
  change (i.val : ℤ) = (x + t).1 at hi
  change (j.val : ℤ) = (x - t).1 at hj
  simp only [x, Prod.fst_add, Prod.fst_sub, zero_add, zero_sub] at hi hj
  omega

open SkewCornerDescent.Matrix.SelectedCoordinate in
/-- Row offsets in four actual truncated profiles add exactly across the
central band. This produces the finite size equality needed by
`OppositeFrame`, rather than imposing it as an extra alignment hypothesis. -/
theorem opposite_bands_row_alignment {n nL nR nF : ℕ}
    (U : Profile n) (L : Profile nL) (R : Profile nR) (F : Profile nF)
    (q : ℤ) (xL xR yL yR : ℤ × ℤ) (hq : 0 ≤ q) (hql : q < L.xi 0) (hLf : L.xi 0 ≤ F.xi 0)
    (hUspan : U.xi 0 = L.xi 0 - q)
    (hFL : L.cells = translate xL (F.cells.filter fun x => 0 ≤ content x ∧ content x < L.xi 0))
    (hFR : R.cells = translate xR (F.cells.filter fun x => q ≤ content x ∧ content x < F.xi 0))
    (hUL : U.cells = translate yL (L.cells.filter fun x => q ≤ content x ∧ content x < L.xi 0))
    (hUR : U.cells = translate yR (R.cells.filter fun x => 0 ≤ content x ∧ content x < U.xi 0)) :
    n ≤ nL ∧ n ≤ nR ∧ nF = nR + nL - n := by
  have hqF := hql.trans_le hLf
  have hL₀ : 0 < L.xi 0 := hq.trans_lt hql
  have hU₀ : 0 < U.xi 0 := by rw [hUspan]; omega
  have hXL := originalLiteralWindow_lower_shift F L (L.xi 0) xL hL₀ hFL
  have hXR := upper_end_translation_content F R q xR hq hqF hFR
  obtain ⟨_, hrXL⟩ := originalLiteralWindow_lower_row_offset F L (L.xi 0) xL hL₀ hFL
  obtain ⟨_, hrXR⟩ := originalLiteralWindow_upper_row_offset F R q xR hqF hFR
  obtain ⟨hnL, hrYL⟩ := originalLiteralWindow_upper_row_offset L U q yL hql hUL
  obtain ⟨hnR, hrYR⟩ := originalLiteralWindow_lower_row_offset R U (U.xi 0) yR hU₀ hUR
  let B := F.cells.filter fun x => q ≤ content x ∧ content x < L.xi 0
  have h₁ : U.cells = translate (yL + xL) B := by
    rw [hUL, hFL]
    have hf := filter_translate_band
      (F.cells.filter fun x => 0 ≤ content x ∧ content x < L.xi 0) xL q (L.xi 0)
    simp only [hXL, add_zero] at hf
    rw [hf, translate_translate]
    congr 1
    ext p
    simp only [B, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hq.trans h.2.1, h.2.2⟩, h.2⟩⟩
  have h₂ : U.cells = translate (yR + xR) B := by
    rw [hUR, hFR]
    have hf := filter_translate_band
      (F.cells.filter fun x => q ≤ content x ∧ content x < F.xi 0) xR q (L.xi 0)
    rw [show q + content xR = 0 by omega, show L.xi 0 + content xR = U.xi 0 by omega] at hf
    rw [hf, translate_translate]
    congr 1
    ext p
    simp only [B, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.trans_le hLf⟩, h.2⟩⟩
  let t := (yL + xL) - (yR + xR)
  have hfix : translate t U.cells = U.cells := by
    calc
      _ = translate t (translate (yR + xR) B) := congrArg (CornerGluing.translate t) h₂
      _ = translate (yL + xL) B := by rw [CornerGluing.translate_translate, show t + _ = _ from sub_add_cancel _ _]
      _ = _ := h₁.symm
  have ht := profile_translation_row_zero U t hfix
  dsimp only [t, Prod.fst_sub, Prod.fst_add] at ht
  exact ⟨hnL, hnR, by omega⟩

open SkewCornerDescent.Matrix.SelectedCoordinate in
private theorem lower_window_span {n m : ℕ} (P : Profile n) (Q : Profile m)
    (r : ℤ) (v : ℤ × ℤ) (hr : 0 < r) (hpr : r ≤ P.xi 0)
    (h : Q.cells = translate v (P.cells.filter fun x => 0 ≤ content x ∧ content x < r)) :
    Q.xi 0 = r := by
  let B := P.cells.filter fun x => 0 ≤ content x ∧ content x < r
  have hsh := originalLiteralWindow_lower_shift P Q r v hr h
  have hm : r - 1 ∈ contents P.cells := by
    apply (isConnectedSkew_iff_diagonal.mp P.isConnectedSkew_cells).mem_contents_iff.mpr
    rw [P.minContent_cells, P.maxContent_cells]
    omega
  have htop : r - 1 ∈ contents B := by
    obtain ⟨p, hp⟩ := mem_contents_iff.mp hm
    refine mem_contents_iff.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩⟩
    rw [content_mk_add]
    omega
  have hB : B.Nonempty := by
    obtain ⟨p, hp⟩ := mem_contents_iff.mp htop
    exact ⟨_, hp⟩
  have hmax : maxContent B = r - 1 := by
    apply maxContent_eq_of htop
    intro k hk
    obtain ⟨p, hp⟩ := mem_contents_iff.mp hk
    have he := (mem_filter.mp hp).2.2
    rw [content_mk_add] at he
    omega
  have he := congrArg maxContent h
  change maxContent Q.cells = maxContent (translate v B) at he
  rw [Q.maxContent_cells, maxContent_translate hB, hmax, hsh] at he
  omega

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate in
private theorem matching_of_nat_beta_lists {n a b c : ℕ} (P : Profile n)
    (hs : n + 1 = a + 1 + (b + 1 + c)) (q : ℤ)
    (ur : Fin a ⊕ Unit → ℤ) (uc : Fin a → ℤ)
    (ξ ζ : Unit ⊕ Fin b → ℤ) (lr : Fin c → ℤ) (lc : Unit ⊕ Fin c → ℤ)
    (hξl : ∀ i : Fin a, q + P.xi ⟨i.val, by omega⟩ = ur (.inl i))
    (hξt : q + P.xi ⟨a, by omega⟩ = ur (.inr ()))
    (hξc : ∀ i : Unit ⊕ Fin b, q + P.xi ⟨a + 1 + (commonCoreFinEquiv b i).val, by
      have := (commonCoreFinEquiv b i).isLt; omega⟩ = ξ i)
    (hξr : ∀ i : Fin c, q + P.xi ⟨a + 1 + (b + 1) + i.val, by omega⟩ = lr i)
    (hζl : ∀ i : Fin a, q + P.zeta ⟨i.val, by omega⟩ = uc i)
    (hζc : ∀ i : Unit ⊕ Fin b, q + P.zeta ⟨a + (commonCoreFinEquiv b i).val, by
      have := (commonCoreFinEquiv b i).isLt; omega⟩ = ζ i)
    (hζr : ∀ i : Unit ⊕ Fin c, q + P.zeta ⟨a + (b + 1) + (commonCoreFinEquiv c i).val, by
      have := (commonCoreFinEquiv c i).isLt; omega⟩ = lc i) :
    endpointProfileMatches P a b c hs q ur ξ lr uc ζ lc := by
  constructor
  · have hh (i : _) (j : Fin (n + 1)) (hj : (commonCoreFiniteRows a b c i).val = j.val) :
        ((commonCoreFiniteRows a b c).trans (finCongr hs.symm)) i = j := Fin.ext hj
    rintro ((i | u) | (i | i))
    · rw [hh _ ⟨i.val, by omega⟩ (commonCoreFiniteRows_left a b c i), add_comm]
      exact hξl i
    · cases u
      rw [hh _ ⟨a, by omega⟩ (commonCoreFiniteRows_top a b c), add_comm]
      exact hξt
    · rw [hh _ ⟨a + 1 + (commonCoreFinEquiv b i).val, by
        have := (commonCoreFinEquiv b i).isLt; omega⟩ (commonCoreFiniteRows_core a b c i), add_comm]
      exact hξc i
    · rw [hh _ ⟨a + 1 + (b + 1) + i.val, by omega⟩ (by
        simpa only [add_assoc] using commonCoreFiniteRows_right a b c i), add_comm]
      exact hξr i
  · intro j
    obtain ⟨j, rfl⟩ := (commonCoreColumnEquiv (Fin a) (Fin b) (Fin c)).surjective j
    have hh (i : _) (l : Fin (n + 1)) (hi : (commonCoreFiniteCols a b c
        (commonCoreColumnEquiv (Fin a) (Fin b) (Fin c) i)).val = l.val) :
        ((commonCoreFiniteCols a b c).trans (finCongr hs.symm))
          (commonCoreColumnEquiv (Fin a) (Fin b) (Fin c) i) = l := Fin.ext hi
    rcases j with i | (i | i)
    · rw [hh _ ⟨i.val, by omega⟩ (commonCoreFiniteCols_left a b c i), add_comm]
      simpa only [endpointBorderCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using hζl i
    · rw [hh _ ⟨a + (commonCoreFinEquiv b i).val, by
        have := (commonCoreFinEquiv b i).isLt; omega⟩ (commonCoreFiniteCols_core a b c i), add_comm]
      simpa only [endpointBorderCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        Sum.elim_inl] using hζc i
    · rw [hh _ ⟨a + (b + 1) + (commonCoreFinEquiv c i).val, by
        have := (commonCoreFinEquiv c i).isLt; omega⟩ (commonCoreFiniteCols_border a b c i), add_comm]
      simpa only [endpointBorderCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using hζr i

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate in
set_option maxHeartbeats 1000000 in
/-- Three actual content bands of one connected board produce the whole
opposite-end beta frame of the central band (including both clipped endpoints). -/
theorem opposite_frame_of_literal_bands {n nL nR nF : ℕ}
    (U : Profile (n + 1)) (L : Profile nL) (R : Profile nR) (F : Profile nF)
    (q : ℤ) (xL xR yL yR : ℤ × ℤ)
    (hq : 0 ≤ q) (hql : q < L.xi 0) (hLf : L.xi 0 ≤ F.xi 0)
    (hUspan : U.xi 0 = L.xi 0 - q)
    (hFL : L.cells = translate xL (F.cells.filter fun x => 0 ≤ content x ∧ content x < L.xi 0))
    (hFR : R.cells = translate xR (F.cells.filter fun x => q ≤ content x ∧ content x < F.xi 0))
    (hUL : U.cells = translate yL (L.cells.filter fun x => q ≤ content x ∧ content x < L.xi 0))
    (hUR : U.cells = translate yR (R.cells.filter fun x => 0 ≤ content x ∧ content x < U.xi 0)) :
    OppositeFrame U R L F := by
  obtain ⟨hnL, hnR, hNF⟩ := opposite_bands_row_alignment U L R F q xL xR yL yR
    hq hql hLf hUspan hFL hFR hUL hUR
  let a := nL - (n + 1)
  let c := nR - (n + 1)
  have hNL : nL = a + (n + 1) := by dsimp [a]; omega
  have hNR : nR = (n + 1) + c := by dsimp [c]; omega
  have hNF' : nF = a + (n + 1) + c := by omega
  have hqF := hql.trans_le hLf
  have hio : 0 < L.xi 0 := hq.trans_lt hql
  have hu : 0 < U.xi 0 := by omega
  have hQR : content xR = -q := upper_end_translation_content F R q xR hq hqF hFR
  have hQU : content yL = -q := upper_end_translation_content L U q yL hq hql hUL
  obtain ⟨_, hFlξ⟩ := originalLiteralWindow_lower_xi F L (L.xi 0) xL hio hFL
  obtain ⟨_, hFlζ⟩ := originalLiteralWindow_lower_zeta F L (L.xi 0) xL hio hFL
  obtain ⟨_, hFr⟩ := originalLiteralWindow_upper_endpoints F R q xR hqF hFR
  obtain ⟨_, hUl⟩ := originalLiteralWindow_upper_endpoints L U q yL hql hUL
  obtain ⟨_, hUlζ⟩ := originalLiteralWindow_upper_core_zeta L U q yL hql hUL
  obtain ⟨_, hUrξ⟩ := originalLiteralWindow_lower_core_xi R U (U.xi 0) yR hu hUR
  obtain ⟨_, hUrζ⟩ := originalLiteralWindow_lower_zeta R U (U.xi 0) yR hu hUR
  let fξ (i : ℕ) := F.xi (Fin.ofNat (nF + 1) i)
  let fζ (i : ℕ) := F.zeta (Fin.ofNat (nF + 1) i)
  -- Value-indexed statements avoid proof-dependent transports across the row offsets.
  have reindex {d : ℕ} (f : Fin (d + 1) → ℤ) (i : ℕ) (hi : i < d + 1) :
      f (Fin.ofNat (d + 1) i) = f ⟨i, hi⟩ := by
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hi)
  have atξ (i : ℕ) (hi : i < nF + 1) : fξ i = F.xi ⟨i, hi⟩ := reindex F.xi i hi
  have atζ (i : ℕ) (hi : i < nF + 1) : fζ i = F.zeta ⟨i, hi⟩ := reindex F.zeta i hi
  have Rξ (i : Fin (nR + 1)) : R.xi i = fξ i.val - q := by
    have h := (hFr i).2
    rw [hQR] at h
    rw [atξ i.val (by omega), sub_eq_add_neg]
    exact h
  have Rζ (i : Fin (nR + 1)) : R.zeta i = max (fζ i.val) q - q := by
    have h := (hFr i).1
    rw [hQR] at h
    rw [atζ i.val (by omega), sub_eq_add_neg]
    exact h
  have Lξ (i : Fin (nL + 1)) : L.xi i = min (fξ (c + i.val)) (L.xi 0) := by
    have h := hFlξ i
    have he : nF - nL = c := by omega
    have hh := atξ (nF - nL + i.val) (by omega)
    rw [← he, hh]
    exact h
  have Lζ (i : Fin (nL + 1)) : L.zeta i = fζ (c + i.val) := by
    have h := hFlζ i
    have he : nF - nL = c := by omega
    have hh := atζ (nF - nL + i.val) (by omega)
    rw [← he, hh]
    exact h
  have Uξ (i : Fin (n + 1)) : U.xi i.succ = fξ (c + i.val + 1) - q := by
    have h := hUrξ i
    rw [Rξ] at h
    have he : nR - (n + 1) = c := by omega
    simpa only [he] using h
  have Uζ (i : Fin (n + 1)) : U.zeta i.castSucc = fζ (c + i.val) - q := by
    have h := hUlζ i
    rw [Lζ, hQU] at h
    exact h
  have hLc (i : Fin (n + 1)) :
      L.xi ⟨i.val + 1, by omega⟩ + (-q) = U.xi i.succ := by
    have h := (hUl i.succ).2
    simpa only [hQU, Fin.val_succ] using h.symm
  have hRc (i : Fin (n + 1)) :
      R.zeta ⟨c + i.val, by omega⟩ = U.zeta i.castSucc := by
    have h := hUrζ i.castSucc
    have he : nR - (n + 1) = c := by omega
    simpa only [he, Fin.val_castSucc] using h.symm
  -- Pass the high border first by swapping the row-extension parameter names.
  let ur : Fin c ⊕ Unit → ℤ := Sum.elim (fun i => fξ i.val - q) (fun _ => fξ c - q)
  let uc : Fin c → ℤ := fun i => fζ i.val - q
  let lr : Fin a → ℤ := fun i => fξ (c + 1 + (n + 1) + i.val) - q
  let lc : Unit ⊕ Fin a → ℤ := fun i => fζ (c + (n + 1) + (commonCoreFinEquiv a i).val) - q
  let ξ : Unit ⊕ Fin n → ℤ := fun i => U.xi (commonCoreFinEquiv n i).succ
  let ζ : Unit ⊕ Fin n → ℤ := fun i => U.zeta (commonCoreFinEquiv n i).castSucc
  -- `R` is the high extension, `L` the low extension.
  have hRsize : nR + 1 = c + 1 + (n + 1 + 0) := by omega
  have hLsize : nL + 1 = 0 + 1 + (n + 1 + a) := by omega
  have hFsize : nF + 1 = c + 1 + (n + 1 + a) := by omega
  have hUpper (i : Fin c) : U.xi 0 ≤ uc i := by
    have h := originalLiteralWindow_lower_prefix_bound F L (L.xi 0) xL hio hFL
      ⟨i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp [c] at *; omega)
    have hu' := atζ i.val (by have := i.isLt; omega)
    dsimp only [uc]
    rw [hu', hUspan]
    omega
  have hLower (i : Fin a) : lr i ≤ U.zeta (Fin.last (n + 1)) := by
    have h := originalLiteralWindow_upper_suffix_bound F R q xR hqF hFR
      ⟨c + 1 + (n + 1) + i.val, by have := i.isLt; omega⟩ (by change nR < c + 1 + (n + 1) + i.val; omega)
    have hl' := atξ (c + 1 + (n + 1) + i.val) (by have := i.isLt; omega)
    dsimp only [lr]
    rw [hl', U.zeta_last]
    omega
  have hRframe : endpointProfileMatches R c n 0 hRsize 0 ur ξ
      (fun i : Fin 0 => i.elim0) uc ζ (fun _ => U.zeta (Fin.last (n + 1))) := by
    apply matching_of_nat_beta_lists
    · intro i; simpa only [zero_add, ur, Sum.elim_inl] using Rξ ⟨i.val, by omega⟩
    · simpa only [zero_add, ur, Sum.elim_inr] using Rξ ⟨c, by omega⟩
    · intro i
      rw [zero_add, Rξ]
      change fξ (c + 1 + (commonCoreFinEquiv n i).val) - q = U.xi (commonCoreFinEquiv n i).succ
      simpa only [Nat.add_right_comm c 1] using (Uξ (commonCoreFinEquiv n i)).symm
    · intro i; exact i.elim0
    · intro i
      rw [zero_add, Rζ]
      have hu' := hUpper i
      dsimp only [uc] at hu' ⊢
      rw [max_eq_left (by omega)]
    · intro i
      rw [zero_add]
      exact hRc (commonCoreFinEquiv n i)
    · rintro (⟨⟩ | i)
      · have he : (⟨c + (n + 1) + (commonCoreFinEquiv 0 (.inl ())).val, by omega⟩ :
            Fin (nR + 1)) = Fin.last nR := by apply Fin.ext; simp; omega
        rw [zero_add, he, R.zeta_last, U.zeta_last]
      · exact i.elim0
  have hLframe : endpointProfileMatches L 0 n a hLsize (-q)
      (fun _ => U.xi 0) ξ lr (fun i : Fin 0 => i.elim0) ζ lc := by
    apply matching_of_nat_beta_lists
    · intro i; exact i.elim0
    · change -q + L.xi 0 = U.xi 0
      omega
    · intro i
      let k := commonCoreFinEquiv n i
      have he : (⟨0 + 1 + k.val, by have := k.isLt; omega⟩ : Fin (nL + 1)) =
          ⟨k.val + 1, by have := k.isLt; omega⟩ := Fin.ext (by change 0 + 1 + k.val = k.val + 1; omega)
      change -q + L.xi ⟨0 + 1 + k.val, by have := k.isLt; omega⟩ = U.xi k.succ
      rw [he, add_comm]
      exact hLc k
    · intro i
      rw [Lξ]
      have h := hLower i
      dsimp only [lr] at h ⊢
      rw [U.zeta_last] at h
      have he : c + (0 + 1 + (n + 1) + i.val) = c + 1 + (n + 1) + i.val := by omega
      rw [he, min_eq_left (by omega)]
      omega
    · intro i; exact i.elim0
    · intro i
      rw [Lζ]
      simp only [Fin.val_mk, Nat.zero_add]
      change -q + fζ (c + (commonCoreFinEquiv n i).val) =
        U.zeta (commonCoreFinEquiv n i).castSucc
      rw [Uζ]
      omega
    · intro i
      rw [Lζ]
      dsimp only [lc]
      rw [show c + (0 + (n + 1) + (commonCoreFinEquiv a i).val) =
        c + (n + 1) + (commonCoreFinEquiv a i).val by omega]
      omega
  have hFframe : endpointProfileMatches F c n a hFsize (-q) ur ξ lr uc ζ lc := by
    apply matching_of_nat_beta_lists
    · intro i
      dsimp only [ur, Sum.elim_inl]
      rw [atξ i.val (by have := i.isLt; omega)]
      omega
    · dsimp only [ur, Sum.elim_inr]
      rw [atξ c (by omega)]
      omega
    · intro i
      let k := commonCoreFinEquiv n i
      change -q + F.xi ⟨c + 1 + k.val, by have := k.isLt; omega⟩ = U.xi k.succ
      rw [Uξ, ← Nat.add_right_comm c 1 k.val]
      rw [atξ (c + 1 + k.val) (by have := k.isLt; omega)]
      omega
    · intro i
      dsimp only [lr]
      rw [atξ (c + 1 + (n + 1) + i.val) (by have := i.isLt; omega)]
      omega
    · intro i
      dsimp only [uc]
      rw [atζ i.val (by have := i.isLt; omega)]
      omega
    · intro i
      let k := commonCoreFinEquiv n i
      change -q + F.zeta ⟨c + k.val, by have := k.isLt; omega⟩ = U.zeta k.castSucc
      rw [Uζ, atζ (c + k.val) (by have := k.isLt; omega)]
      omega
    · intro i
      let k := commonCoreFinEquiv a i
      change -q + F.zeta ⟨c + (n + 1) + k.val, by have := k.isLt; omega⟩ = fζ (c + (n + 1) + k.val) - q
      rw [atζ (c + (n + 1) + k.val) (by have := k.isLt; omega)]
      omega
  exact ⟨c, a, hRsize, hLsize, hFsize, 0, -q, -q, ur, uc, lr, lc, hUpper, hLower,
    hRframe, hLframe, hFframe⟩

private abbrev copyEnd (v : ℕ → ℤ × ℤ) (q : ℤ) (j : ℕ) : ℤ := content (v j) + q

private noncomputable def copyUnion (U : Diagram) (v : ℕ → ℤ × ℤ) (i j : ℕ) : Diagram :=
  (Icc i j).biUnion fun k => translate (v k) U

/-- Consecutive copies give the whole corresponding band in the full chain.
Only neighboring copies can overlap, and their common cells agree literally. -/
theorem literal_subchain_band (U : Diagram) (v : ℕ → ℤ × ℤ) (q : ℤ) (N i j : ℕ)
    (hi : i ≤ j) (hj : j ≤ N)
    (hU : ∀ x ∈ U, 0 ≤ content x ∧ content x < q)
    (hm : ∀ a c : ℕ, a ≤ c → c ≤ N → content (v a) ≤ content (v c))
    (hsep : ∀ k, k + 2 ≤ N → copyEnd v q k ≤ content (v (k + 2)))
    (he : ∀ k < N,
      (translate (v k) U).filter (fun x => content (v (k + 1)) ≤ content x) =
        (translate (v (k + 1)) U).filter (fun x => content x < copyEnd v q k)) :
    copyUnion U v i j = (copyUnion U v 0 N).filter
      (fun x => content (v i) ≤ content x ∧ content x < copyEnd v q j) := by
  have hbound (k : ℕ) (x : ℤ × ℤ) (hx : x ∈ translate (v k) U) :
      content (v k) ≤ content x ∧ content x < copyEnd v q k := by
    have hh := hU _ (mem_translate.mp hx)
    rw [MarkedInner.content_sub] at hh
    dsimp only [copyEnd]
    omega
  ext x
  simp only [copyUnion, mem_filter, mem_biUnion, mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨k, ⟨hik, hkj⟩, hx⟩
    have h := hbound k x hx
    refine ⟨⟨k, hkj.trans hj, hx⟩, (hm i k hik (hkj.trans hj)).trans h.1, ?_⟩
    exact h.2.trans_le (by
      have hh := hm k j hkj hj
      dsimp only [copyEnd]
      omega)
  · rintro ⟨⟨k, hk, hx⟩, hlo, hhi⟩
    by_cases hik : i ≤ k
    · by_cases hkj : k ≤ j
      · exact ⟨k, ⟨hik, hkj⟩, hx⟩
      · have hkn : j + 1 = k := by
          by_contra hne
          have hjk : j + 2 ≤ k := by omega
          have hh := (hsep j (hjk.trans hk)).trans (hm (j + 2) k hjk hk)
          have hcontra := hh.trans (hbound k x hx).1
          omega
        have h' : x ∈ (translate (v (j + 1)) U).filter
            (fun x => content x < copyEnd v q j) :=
          mem_filter.mpr ⟨hkn.symm ▸ hx, hhi⟩
        rw [← he j (by omega)] at h'
        exact ⟨j, ⟨hi, le_rfl⟩, (mem_filter.mp h').1⟩
    · have hki : k + 1 = i := by
        by_contra hne
        have hki' : k + 2 ≤ i := by omega
        have hh := (hsep k (hki'.trans (hi.trans hj))).trans (hm (k + 2) i hki' (hi.trans hj))
        have hcontra := hh.trans hlo
        have hbound' := (hbound k x hx).2
        omega
      have h' : x ∈ (translate (v k) U).filter
          (fun x => content (v (k + 1)) ≤ content x) := mem_filter.mpr ⟨hx, hki.symm ▸ hlo⟩
      rw [he k (by omega)] at h'
      exact ⟨i, ⟨le_rfl, hi⟩, hki ▸ (mem_filter.mp h').1⟩

/-- A content band with singleton endpoints is connected skew. Its
interior diagonal intervals are inherited from the same complete parent. -/
theorem connected_band_of_singletons {D : Diagram} (hD : IsConnectedSkew D)
    {l r : ℤ} (hl : minContent D ≤ l) (hr : r - 1 ≤ maxContent D) (h : l < r)
    (hlo : diagLo D l = diagHi D l) (hhi : diagLo D (r - 1) = diagHi D (r - 1)) :
    IsConnectedSkew (D.filter fun x => l ≤ content x ∧ content x < r) := by
  let n := (r - l).toNat
  have hn : (n : ℤ) = r - l := Int.toNat_of_nonneg (by omega)
  have hsh := isConnectedSkew_iff_diagonal.mp hD
  have hm (k : ℤ) (h₁ : l ≤ k) (h₂ : k < r) : k ∈ contents D :=
    hsh.mem_contents_iff.mpr ⟨hl.trans h₁, (show k ≤ r - 1 by omega).trans hr⟩
  apply isConnectedSkew_iff_diagonal.mpr
  apply CornerGluing.Plan.MarkFacts.hasDiagonalShape_of_intervals (c := l) (n := n) (L := fun a => diagLo D (l + a))
    (R := fun a => diagHi D (l + a)) (by omega)
  · intro a p
    rw [mem_filter, content_mk_add, hsh.mem_iff]
    constructor
    · rintro ⟨⟨_, h₁, h₂⟩, h₃, h₄⟩
      exact ⟨by omega, by omega, h₁, h₂⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨hm _ (by omega) (by omega), h₃, h₄⟩, by omega, by omega⟩
  · intro a h₁ h₂
    exact diagLo_le_diagHi (hm _ (by omega) (by omega))
  · intro a h₁ h₂
    have he := (hsh.2.2.2.1 (l + a) (hm _ (by omega) (by omega))
      (hm _ (by omega) (by omega))).1
    rw [show l + (a - 1) = l + a - 1 by omega]
    simpa only [bitA, mem_insert, mem_singleton] using he
  · intro a h₁ h₂
    have he := (hsh.2.2.2.1 (l + a) (hm _ (by omega) (by omega))
      (hm _ (by omega) (by omega))).2
    rw [show l + (a - 1) = l + a - 1 by omega]
    simpa only [bitB, mem_insert, mem_singleton] using he
  · simpa only [add_zero] using hlo
  · rwa [show l + ((n : ℤ) - 1) = r - 1 by omega]

private theorem copyUnion_single (U : Diagram) (v : ℕ → ℤ × ℤ) (j : ℕ) :
    copyUnion U v j j = translate (v j) U := by
  rw [copyUnion, Icc_self, singleton_biUnion]

private theorem subchain_extrema {n : ℕ} (U : Profile n) (v : ℕ → ℤ × ℤ)
    {i j : ℕ} (hij : i ≤ j)
    (hm : ∀ a k, a ≤ k → k ≤ j → content (v a) ≤ content (v k)) :
    minContent (copyUnion U.cells v i j) = content (v i) ∧
      maxContent (copyUnion U.cells v i j) = copyEnd v (U.xi 0) j - 1 := by
  have hc (t : ℕ) (x : ℤ × ℤ) (hx : x ∈ translate (v t) U.cells) :
      content (v t) ≤ content x ∧ content x < copyEnd v (U.xi 0) t := by
    have h := U.content_bounds_cells (mem_translate.mp hx)
    rw [MarkedInner.content_sub] at h
    dsimp only [copyEnd]
    omega
  constructor
  · apply minContent_eq_of
    · have hx : sw U.cells + v i ∈ translate (v i) U.cells :=
        mem_translate.mpr (by simpa only [add_sub_cancel_right] using sw_mem U.isConnectedSkew_cells.2.1)
      have hm' := content_mem_contents (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨le_rfl, hij⟩, hx⟩ :
        sw U.cells + v i ∈ copyUnion U.cells v i j)
      rwa [content_add, content_sw U.isConnectedSkew_cells.2.1, U.minContent_cells, zero_add] at hm'
    · intro k hk
      obtain ⟨p, hx⟩ := mem_contents_iff.mp hk
      obtain ⟨t, ht, hx⟩ := mem_biUnion.mp hx
      have ht' := mem_Icc.mp ht
      have h := hc t _ hx
      rw [content_mk_add] at h
      exact (hm i t ht'.1 ht'.2).trans h.1
  · apply maxContent_eq_of
    · have hx : ne U.cells + v j ∈ translate (v j) U.cells :=
        mem_translate.mpr (by simpa only [add_sub_cancel_right] using ne_mem U.isConnectedSkew_cells.2.1)
      have hm' := content_mem_contents (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hij, le_rfl⟩, hx⟩ :
        ne U.cells + v j ∈ copyUnion U.cells v i j)
      rw [content_add, content_ne U.isConnectedSkew_cells.2.1, U.maxContent_cells] at hm'
      change content (v j) + U.xi 0 - 1 ∈ contents (copyUnion U.cells v i j)
      rw [show content (v j) + U.xi 0 - 1 = U.xi 0 - 1 + content (v j) by omega]
      exact hm'
    · intro k hk
      obtain ⟨p, hx⟩ := mem_contents_iff.mp hk
      obtain ⟨t, ht, hx⟩ := mem_biUnion.mp hx
      have ht' := mem_Icc.mp ht
      have h := hc t _ hx
      rw [content_mk_add] at h
      have he := hm t j ht'.2 le_rfl
      dsimp only [copyEnd] at h ⊢
      omega

private theorem profile_band_bounds {n : ℕ} (X : Profile n) (v : ℤ × ℤ)
    (B : Diagram) (hX : B = translate v X.cells) :
    minContent B = content v ∧ maxContent B + 1 = content v + X.xi 0 := by
  rw [hX, minContent_translate X.isConnectedSkew_cells.2.1,
    maxContent_translate X.isConnectedSkew_cells.2.1, X.minContent_cells, X.maxContent_cells]
  exact ⟨zero_add _, by ring⟩

private theorem normalized_cut {n m : ℕ} (X : Profile n) (Y : Profile m)
    (x y : ℤ × ℤ) (l r : ℤ)
    (h : translate y Y.cells = (translate x X.cells).filter
      (fun z => content x + l ≤ content z ∧ content z < content x + r)) :
    Y.cells = translate (x - y) (X.cells.filter fun z => l ≤ content z ∧ content z < r) := by
  have h' : (translate x X.cells).filter
      (fun z => content x + l ≤ content z ∧ content z < content x + r) =
      translate x (X.cells.filter fun z => l ≤ content z ∧ content z < r) := by
    simpa only [add_comm (content x)] using filter_translate_band X.cells x l r
  rw [h'] at h
  have he := congrArg (CornerGluing.translate (-y)) h
  rw [translate_translate, neg_add_cancel, translate_zero, translate_translate] at he
  simpa only [sub_eq_add_neg, add_comm (-y) x] using he

/-- Construction of all opposite-end frames for a genuine array of literal copies
whose only intersections are neighboring equal-window splices. The profiles are
the normalized connected truncations of the array. -/
theorem frames_from_literal_chain {n : ℕ} (U : Profile (n + 1))
    (v : ℕ → ℤ × ℤ) (N : ℕ)
    (hParent : IsConnectedSkew (copyUnion U.cells v 0 N))
    (hm : ∀ a c : ℕ, a ≤ c → c ≤ N → content (v a) ≤ content (v c))
    (hsep : ∀ k, k + 2 ≤ N → copyEnd v (U.xi 0) k ≤ content (v (k + 2)))
    (he : ∀ k < N,
      (translate (v k) U.cells).filter (fun x => content (v (k + 1)) ≤ content x) =
        (translate (v (k + 1)) U.cells).filter (fun x => content x < copyEnd v (U.xi 0) k))
    (hlo : ∀ k ≤ N, diagLo (copyUnion U.cells v 0 N) (content (v k)) =
      diagHi (copyUnion U.cells v 0 N) (content (v k)))
    (hhi : ∀ k ≤ N, diagLo (copyUnion U.cells v 0 N) (copyEnd v (U.xi 0) k - 1) =
      diagHi (copyUnion U.cells v 0 N) (copyEnd v (U.xi 0) k - 1)) :
    ∃ P E : ℕ → Σ m : ℕ, Profile m,
      (∀ j ≤ N, ∃ x, copyUnion U.cells v 0 j = translate x (P j).2.cells) ∧
      (∀ j < N, ∃ x, copyUnion U.cells v j (j + 1) = translate x (E j).2.cells) ∧
      (P 0).2.schur = U.schur ∧
      ∀ j < N, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2 := by
  classical
  let q := U.xi 0
  let B := copyUnion U.cells v 0 N
  have hq : 0 < q := by
    change 0 < U.xi 0
    rw [← U.topVar_coe]
    exact_mod_cast U.topVar.pos
  have hrestrict (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
      copyUnion U.cells v i j = B.filter
        (fun x => content (v i) ≤ content x ∧ content x < copyEnd v q j) :=
    literal_subchain_band U.cells v q N i j hij hj (fun _ hx => U.content_bounds_cells hx) hm hsep he
  have hAll := subchain_extrema U v (Nat.zero_le N) hm
  have hcon (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : IsConnectedSkew (copyUnion U.cells v i j) := by
    rw [hrestrict i j hij hj]
    apply connected_band_of_singletons hParent
    · rw [hAll.1]; exact hm 0 i (Nat.zero_le i) (hij.trans hj)
    · rw [hAll.2]
      have hh := hm j N hj le_rfl
      change content (v j) + q - 1 ≤ content (v N) + U.xi 0 - 1
      dsimp only [q]
      omega
    · have hh := hm i j hij hj
      dsimp only [copyEnd]
      omega
    · exact hlo i (hij.trans hj)
    · exact hhi j hj
  let P (j : ℕ) : Σ m : ℕ, Profile m :=
    if hj : j ≤ N then diagramProfile _ (hcon 0 j (Nat.zero_le j) hj) else ⟨n + 1, U⟩
  let E (j : ℕ) : Σ m : ℕ, Profile m :=
    if hj : j < N then diagramProfile _ (hcon j (j + 1) (Nat.le_succ j) hj) else ⟨n + 1, U⟩
  have hP (j : ℕ) (hj : j ≤ N) : ∃ x, copyUnion U.cells v 0 j = translate x (P j).2.cells := by
    have hh : P j = diagramProfile _ (hcon 0 j (Nat.zero_le j) hj) := dif_pos hj
    rw [hh]
    exact diagramProfile_spec _ (hcon 0 j (Nat.zero_le j) hj)
  have hE (j : ℕ) (hj : j < N) : ∃ x, copyUnion U.cells v j (j + 1) = translate x (E j).2.cells := by
    have hh : E j = diagramProfile _ (hcon j (j + 1) (Nat.le_succ j) hj) := dif_pos hj
    rw [hh]
    exact diagramProfile_spec _ (hcon j (j + 1) (Nat.le_succ j) hj)
  have hBase : (P 0).2.schur = U.schur := by
    obtain ⟨x, hx⟩ := hP 0 (Nat.zero_le N)
    rw [copyUnion_single] at hx
    exact (cellSchur_eq_profile (isConnectedSkew_translate _ U.isConnectedSkew_cells) _ x hx).symm.trans
      ((cellSchur_translate _ _ _).trans (cellSchur_cells U))
  refine ⟨P, E, hP, hE, hBase, ?_⟩
  intro j hj
  let L := (P j).2
  let R := (E j).2
  let F := (P (j + 1)).2
  obtain ⟨xL, hL⟩ := hP j hj.le
  obtain ⟨xR, hR⟩ := hE j hj
  obtain ⟨xF, hF⟩ := hP (j + 1) hj
  have hExt (i k : ℕ) (hik : i ≤ k) (hk : k ≤ N) :=
    subchain_extrema U v hik (fun a c hac hck => hm a c hac (hck.trans hk))
  have hLbounds := profile_band_bounds L xL _ hL
  have hRbounds := profile_band_bounds R xR _ hR
  have hFbounds := profile_band_bounds F xF _ hF
  rw [(hExt 0 j (Nat.zero_le j) hj.le).1, (hExt 0 j (Nat.zero_le j) hj.le).2] at hLbounds
  rw [(hExt j (j + 1) (Nat.le_succ _) hj).1, (hExt j (j + 1) (Nat.le_succ _) hj).2] at hRbounds
  rw [(hExt 0 (j + 1) (Nat.zero_le _) hj).1, (hExt 0 (j + 1) (Nat.zero_le _) hj).2] at hFbounds
  let s := content (v j) - content (v 0)
  have hs : 0 ≤ s := sub_nonneg.mpr (hm 0 j (Nat.zero_le j) hj.le)
  have hSL : L.xi 0 = s + q := by dsimp only [copyEnd] at hLbounds; dsimp only [s]; omega
  have hSF : F.xi 0 = content (v (j + 1)) - content (v 0) + q := by
    dsimp only [copyEnd] at hFbounds
    omega
  have hSLF : L.xi 0 ≤ F.xi 0 := by
    have h := hm j (j + 1) (Nat.le_succ j) hj
    dsimp only [s] at hSL
    omega
  have hTopL : copyEnd v q j = content xL + L.xi 0 := by
    change copyEnd v (U.xi 0) j = _
    omega
  have hTopF : copyEnd v q (j + 1) = content xF + F.xi 0 := by
    change copyEnd v (U.xi 0) (j + 1) = _
    omega
  have hFL' := literal_subchain_band U.cells v q (j + 1) 0 j (Nat.zero_le j) (Nat.le_succ j)
    (fun _ hx => U.content_bounds_cells hx) (fun a c hac hc => hm a c hac (hc.trans hj))
    (fun k hk => hsep k (hk.trans hj)) (fun k hk => he k (hk.trans_le hj))
  rw [hL, hF] at hFL'
  rw [hFbounds.1, hTopL, show content xL = content xF by omega] at hFL'
  have hFL := normalized_cut F L xF xL 0 (L.xi 0) (by simpa only [add_zero] using hFL')
  have hFR' := literal_subchain_band U.cells v q (j + 1) j (j + 1) (Nat.le_succ j) le_rfl
    (fun _ hx => U.content_bounds_cells hx) (fun a c hac hc => hm a c hac (hc.trans hj))
    (fun k hk => hsep k (hk.trans hj)) (fun k hk => he k (hk.trans_le hj))
  rw [hR, hF] at hFR'
  rw [show content (v j) = content xF + s by dsimp only [s]; omega,
    hTopF] at hFR'
  have hFR := normalized_cut F R xF xR s (F.xi 0) hFR'
  have hUL' := literal_subchain_band U.cells v q j j j le_rfl le_rfl
    (fun _ hx => U.content_bounds_cells hx) (fun a c hac hc => hm a c hac (hc.trans hj.le))
    (fun k hk => hsep k (hk.trans hj.le)) (fun k hk => he k (hk.trans_le hj.le))
  rw [copyUnion_single, hL] at hUL'
  rw [show content (v j) = content xL + s by dsimp only [s]; omega,
    hTopL] at hUL'
  have hUL := normalized_cut L U xL (v j) s (L.xi 0) hUL'
  have hUR' : translate (v j) U.cells = (translate xR R.cells).filter
      (fun x => content (v j) ≤ content x ∧ content x < copyEnd v q j) := by
    rw [← hR, hrestrict j (j + 1) (Nat.le_succ j) hj, ← copyUnion_single]
    rw [hrestrict j j le_rfl hj.le]
    ext x
    simp only [mem_filter]
    have hh := hm j (j + 1) (Nat.le_succ j) hj
    dsimp only [copyEnd]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, by omega⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [hRbounds.1, show copyEnd v q j = content xR + U.xi 0 by
    dsimp only [copyEnd, q]; omega] at hUR'
  have hUR := normalized_cut R U xR (v j) 0 (U.xi 0) (by simpa only [add_zero] using hUR')
  exact opposite_frame_of_literal_bands U L R F s (xF - xL) (xF - xR) (xL - v j) (xR - v j)
    hs (by omega) hSLF (by omega) hFL hFR hUL hUR

end ChainCells

end SkewPeriodComparison.SquareCapRoot
