/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Inclusive.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Jacobi
import SkewCoframeRigidity.Exchange.Basic

/-!
# The inclusive exchange

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`, `eq:inclusive-exchange`).  Differentiating the equal coherent
determinants in each letter before specializing, the derivative sums the cofactors over the
entries carrying that letter; by `eq:exchange-cofactor` this is `κ [U_D U_{D*}]_{M-i}`.  Hence
`U_A U_{A*} = U_B U_{B*} (mod z^{M+1})`, and the relations for `β = U_B / U_A` follow.
Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Derivative

theorem pderiv_letterOf (i : ℕ) (m : ℤ) :
    MvPolynomial.pderiv i (letterOf (MvPolynomial.X : ℕ → CohRing) m) =
      if m = (i : ℤ) then 1 else 0 := by
  unfold letterOf
  by_cases hm : m < 0
  · have : m ≠ (i : ℤ) := by omega
    simp [hm, this]
  · rw [ite_eq_right hm, MvPolynomial.pderiv_X]
    have : (m.toNat = i) ↔ (m = (i : ℤ)) := by omega
    by_cases h : m = (i : ℤ)
    · simp [h]
    · have h' : m.toNat ≠ i := fun e => h (this.mp e)
      simp [h, h']

theorem pderiv_cohSchur (i : ℕ) (D : BetaDiagram n) :
    MvPolynomial.pderiv i (cohSchur D) =
      ∑ k, ∑ a, (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D).adjugate k a *
        (if D.row a - D.col k = (i : ℤ) then 1 else 0) := by
  unfold cohSchur schurOf
  rw [derivation_det]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [fullMatrixOf, Matrix.of_apply, pderiv_letterOf]

theorem mapMatrix_fullMatrixOf {E : Type*} [Field E] [CharZero E] (h : ℕ → E)
    (D : BetaDiagram n) :
    (evalLetters h : CohRing →+* E).mapMatrix (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D) =
      fullMatrixOf h D := by
  ext i j
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  have := letterOf_map (evalLetters h : CohRing →+* E) (map_zero _)
    (MvPolynomial.X : ℕ → CohRing) (D.row i - D.col j)
  rw [← this]
  congr 1
  funext k
  simp [evalLetters]

/-- The derivative of the coherent determinant in the letter `i`, at the letters `h`: the sum of
the cofactors over the entries carrying `h_i`. -/
theorem eval_pderiv_cohSchur {E : Type*} [Field E] [CharZero E] (h : ℕ → E) (i : ℕ)
    (D : BetaDiagram n) :
    evalLetters h (MvPolynomial.pderiv i (cohSchur D)) =
      ∑ k, ∑ a, (fullMatrixOf h D).adjugate k a *
        (if D.row a - D.col k = (i : ℤ) then 1 else 0) := by
  rw [pderiv_cohSchur]
  change (evalLetters h : CohRing →+* E) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  congr 1
  · rw [← mapMatrix_fullMatrixOf h D, ← RingHom.map_adjugate]
    rfl
  · split_ifs <;> simp

end Derivative

section Product

variable {E : Type*} [Field E] (h : ℕ → E) (D : BetaDiagram (n + 1))

theorem coeff_rotation_eq (hDn : D.col (Fin.last n) = 0) {x : ℕ} (hx : x ≤ span D) :
    (coframeOf h D.rotation).coeff (span D - x) =
      ∑ a, if D.row a = (x : ℤ) then leftVec h D a else 0 := by
  have hn' : D.rotation.col (Fin.last n) = 0 := BetaDiagram.rotation_col_last D hDn
  rw [coeff_coframeOf_eq_sum h D.rotation hn']
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply, BetaDiagram.rotation_col, Fin.rev_rev, leftVec]
  have hM := span_cast D
  have : (D.largestLabel - D.row a = ((span D - x : ℕ) : ℤ)) ↔ D.row a = (x : ℤ) := by
    push_cast [Nat.cast_sub hx]
    omega
  simp only [this]

theorem sum_range_indicator (c : E) (p q : ℤ) (N i : ℕ) (hp : 0 ≤ p) (hq : q ≤ (N : ℤ) + i) :
    ∑ y ∈ Finset.range (N + 1), (if p = (y : ℤ) ∧ q = (y : ℤ) + i then c else 0) =
      if q - p = (i : ℤ) then c else 0 := by
  by_cases hc : q - p = (i : ℤ)
  · rw [ite_eq_left hc, Finset.sum_eq_single p.toNat]
    · rw [ite_eq_left]
      refine ⟨by omega, by omega⟩
    · intro y _ hy
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      exact hy (by omega)
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hc (by omega)

theorem coeff_mul_rotation (hDn : D.col (Fin.last n) = 0) {i : ℕ} (hi : i ≤ span D) :
    (coframeOf h D * coframeOf h D.rotation).coeff (span D - i) =
      ∑ k, ∑ a, if D.row a - D.col k = (i : ℤ) then kerVec h D k * leftVec h D a else 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ y ∈ Finset.range (span D - i + 1),
      (coframeOf h D).coeff y * (coframeOf h D.rotation).coeff (span D - i - y) =
        ∑ k, ∑ a, if D.col k = (y : ℤ) ∧ D.row a = (y : ℤ) + i then
          kerVec h D k * leftVec h D a else 0 := by
    intro y hy
    have hy' := Finset.mem_range.mp hy
    have e : span D - i - y = span D - (y + i) := by omega
    rw [e, coeff_coframeOf_eq_sum h D hDn, coeff_rotation_eq h D hDn (by omega),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    push_cast
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : 0 ≤ D.col k := hDn ▸ D.col_strictAnti.antitone (Fin.le_last k)
  have hq : D.row a ≤ ((span D - i : ℕ) : ℤ) + i := by
    have := D.row_strictAnti.antitone (Fin.zero_le a)
    have := span_cast D
    have := Coframe.row_zero_eq D hDn
    push_cast [Nat.cast_sub hi]
    omega
  exact sum_range_indicator _ _ _ _ _ hp hq

end Product

namespace Point

variable {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The derivative of the coherent determinant in the letter `j ≤ M`, at the point, is
`κ [U_D U_{D*}]_{M-j}`. -/
theorem eval_pderiv_eq {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {j : ℕ} (hj : j ≤ S.M) :
    evalLetters p.h (MvPolynomial.pderiv j (cohSchur D)) =
      cornerOf p.h D * (p.U D * p.U D.rotation).coeff (S.M - j) := by
  rw [eval_pderiv_cohSchur]
  have hM := hD.span_eq
  have h1 := coeff_mul_rotation p.h D hD.normalized (i := j) (by rw [hM]; exact hj)
  rw [hM] at h1
  unfold Point.U
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [adjugate_fullMatrix p.h D (p.properDet_ne_zero hD) (p.graph_member hD)]
  split_ifs <;> ring

theorem product_eq {i : ℕ} (hi : i ≤ S.M) :
    (p.U S.A * p.U S.A.rotation).coeff i = (p.U S.B * p.U S.B.rotation).coeff i := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hBm : S.IsMember S.B := Or.inr rfl
  have h1 := p.eval_pderiv_eq hAm (j := S.M - i) (Nat.sub_le _ _)
  have h2 := p.eval_pderiv_eq hBm (j := S.M - i) (Nat.sub_le _ _)
  rw [S.cohSchur_eq] at h1
  have e : S.M - (S.M - i) = i := by omega
  rw [e] at h1 h2
  rw [h2, p.corner_B] at h1
  exact (mul_left_cancel₀ (p.corner_ne_zero hAm) h1).symm

theorem constantCoeff_U (D : BetaDiagram (n + 1)) :
    PowerSeries.constantCoeff (p.U D : PowerSeries E) = 1 :=
  constantCoeff_coframeOf p.h D

theorem constantCoeff_ne_zero_U (D : BetaDiagram (n + 1)) :
    PowerSeries.constantCoeff (p.U D : PowerSeries E) ≠ 0 := by
  rw [p.constantCoeff_U]; exact one_ne_zero

theorem beta_mul_U : p.beta * (p.U S.A : PowerSeries E) = (p.U S.B : PowerSeries E) := by
  unfold beta
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (p.constantCoeff_ne_zero_U S.A), mul_one]

theorem constantCoeff_beta : PowerSeries.constantCoeff p.beta = 1 := by
  unfold beta
  rw [map_mul, p.constantCoeff_U, PowerSeries.constantCoeff_inv, p.constantCoeff_U]
  simp

theorem coeff_V (D : BetaDiagram (n + 1)) {i : ℕ} (hi : i ≤ S.M) :
    PowerSeries.coeff i (p.V D : PowerSeries E) =
      PowerSeries.coeff i (PowerSeries.mk p.h * (p.U D : PowerSeries E)) := by
  unfold Point.V
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (by omega)]

theorem beta_inv_eq : p.beta⁻¹ = (p.U S.A : PowerSeries E) * (p.U S.B : PowerSeries E)⁻¹ := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [p.constantCoeff_beta]; exact one_ne_zero)]
  unfold beta
  have ha := PowerSeries.mul_inv_cancel _ (p.constantCoeff_ne_zero_U S.A)
  have hb := PowerSeries.mul_inv_cancel _ (p.constantCoeff_ne_zero_U S.B)
  calc (p.U S.A : PowerSeries E) * (p.U S.B : PowerSeries E)⁻¹ *
        ((p.U S.B : PowerSeries E) * (p.U S.A : PowerSeries E)⁻¹)
      = ((p.U S.A : PowerSeries E) * (p.U S.A : PowerSeries E)⁻¹) *
        ((p.U S.B : PowerSeries E) * (p.U S.B : PowerSeries E)⁻¹) := by ring
    _ = 1 := by rw [ha, hb, one_mul]

theorem inclusive :
    (∀ i ≤ S.M, (p.U S.A * p.U S.A.rotation).coeff i = (p.U S.B * p.U S.B.rotation).coeff i) ∧
    (∀ i, (p.U S.B).coeff i = PowerSeries.coeff i (p.beta * (p.U S.A : PowerSeries E))) ∧
    (∀ i ≤ S.M, (p.V S.B).coeff i = PowerSeries.coeff i (p.beta * (p.V S.A : PowerSeries E))) ∧
    (∀ i ≤ S.M, (p.U S.B.rotation).coeff i =
      PowerSeries.coeff i (p.beta⁻¹ * (p.U S.A.rotation : PowerSeries E))) := by
  refine ⟨fun i hi => p.product_eq hi, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [p.beta_mul_U, Polynomial.coeff_coe]
  · rw [← Polynomial.coeff_coe, p.coeff_V S.B hi, ← p.beta_mul_U, mul_comm (p.beta) _]
    have e1 : PowerSeries.coeff i ((p.V S.A : PowerSeries E) * p.beta) =
        PowerSeries.coeff i ((PowerSeries.mk p.h * (p.U S.A : PowerSeries E)) * p.beta) :=
      coeff_mul_congr _ _ _ i fun k hk => p.coeff_V S.A (by omega)
    rw [mul_comm (p.beta) (p.V S.A : PowerSeries E), e1]
    congr 1
    ring
  · set a : PowerSeries E := (p.U S.A : PowerSeries E) with ha
    set b : PowerSeries E := (p.U S.B : PowerSeries E) with hb
    set a' : PowerSeries E := (p.U S.A.rotation : PowerSeries E) with ha'
    set b' : PowerSeries E := (p.U S.B.rotation : PowerSeries E) with hb'
    have hbi : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (p.constantCoeff_ne_zero_U S.B)
    have e1 : PowerSeries.coeff i ((a * a') * b⁻¹) = PowerSeries.coeff i ((b * b') * b⁻¹) :=
      coeff_mul_congr _ _ _ i fun k hk => by
        have := p.product_eq (i := k) (by omega)
        rw [ha, ha', hb, hb', ← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe,
          Polynomial.coeff_coe]
        exact this
    have e2 : (b * b') * b⁻¹ = b' := by
      calc (b * b') * b⁻¹ = (b * b⁻¹) * b' := by ring
        _ = b' := by rw [hbi, one_mul]
    rw [p.beta_inv_eq]
    have e3 : a * b⁻¹ * a' = (a * a') * b⁻¹ := by ring
    rw [e3, e1, e2, Polynomial.coeff_coe]

end Point

end SkewCoframeRigidity.Exchange
