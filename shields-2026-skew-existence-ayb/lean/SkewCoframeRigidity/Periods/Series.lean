/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Series.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.Restrict
import SkewCoframeRigidity.Periods.RootsOfUnity

/-!
# The strict exchange series

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`eq:strict-exchange-series`).

On the graph, the generating series of the restricted row polynomials is
`κ V_A(Tz) U_{A*}(z) (β(Tz)/β(z) - 1)` modulo `z^{M+1}`, and its coefficient of `z^M` vanishes.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  MvPolynomial Polynomial

section TwistAlgebra

variable {E : Type*} [Field E]

theorem twist_mul (f g : PowerSeries E) : twist (f * g) = twist f * twist g := by
  simp [twist]

theorem liftSeries_mul (f g : PowerSeries E) : liftSeries (f * g) = liftSeries f * liftSeries g := by
  simp [liftSeries]

theorem coeff_coeff_twist_mul_lift (f g : PowerSeries E) (t a : ℕ) :
    (PowerSeries.coeff t (twist f * liftSeries g)).coeff a =
      if a ≤ t then PowerSeries.coeff a f * PowerSeries.coeff (t - a) g else 0 := by
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  simp only [coeff_twist, coeff_liftSeries]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      (Polynomial.C (PowerSeries.coeff x.1 f) * Polynomial.X ^ x.1 *
        Polynomial.C (PowerSeries.coeff x.2 g)).coeff a =
      if x.1 = a then PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g else 0 := by
    intro x _
    rw [show Polynomial.C (PowerSeries.coeff x.1 f) * Polynomial.X ^ x.1 *
        Polynomial.C (PowerSeries.coeff x.2 g) =
        Polynomial.C (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) * Polynomial.X ^ x.1 by
      rw [Polynomial.C_mul]; ring, Polynomial.coeff_C_mul_X_pow]
    by_cases h : a = x.1
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hat : a ≤ t
  · rw [if_pos hat, Finset.sum_eq_single (a, t - a)]
    · simp
    · intro b hb hne
      have hb' := Finset.HasAntidiagonal.mem_antidiagonal.1 hb
      have : b.1 ≠ a := fun h => hne (Prod.ext h (by simp only at h hb' ⊢; omega))
      simp [this]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp; omega)) h
  · rw [if_neg hat]
    apply Finset.sum_eq_zero
    intro x hx
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have : x.1 ≠ a := by omega
    simp [this]

end TwistAlgebra

section AtPoint

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The series `V_D` over `E`. -/
noncomputable def serV (D : BetaDiagram (n + 1)) : PowerSeries E := (p.V D : PowerSeries E)

/-- The series `U_{D*}` over `E`. -/
noncomputable def serUstar (D : BetaDiagram (n + 1)) : PowerSeries E :=
  (p.U D.rotation : PowerSeries E)

/-- The product `V_D(Tz) U_{D*}(z)` as a series in `z` over `E[T]`. -/
noncomputable def pairSeries (D : BetaDiagram (n + 1)) : PowerSeries E[X] :=
  twist (serV p D) * liftSeries (serUstar p D)

/-- The restricted row polynomial `D_t(T)|_{s=0}` equals `κ` times the coefficient of `z^t` of
`V_B(Tz) U_{B*}(z) - V_A(Tz) U_{A*}(z)`. -/
theorem rowPoly_map_eq (t : ℕ) (ht : t < S.M) :
    (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) =
      Polynomial.C (cornerOf p.h S.A) *
        (PowerSeries.coeff t (pairSeries p S.B) - PowerSeries.coeff t (pairSeries p S.A)) := by
  ext a
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_sub, pairSeries, pairSeries,
    coeff_coeff_twist_mul_lift, coeff_coeff_twist_mul_lift, coeff_rowPoly]
  by_cases hat : a ≤ t
  · simp only [hat, if_true]
    rw [map_sub]
    show restrictAt p _ - restrictAt p _ = _
    rw [restrictAt_strictRep_eq p (Or.inr rfl) (by omega) (by omega),
      restrictAt_strictRep_eq p (Or.inl rfl) (by omega) (by omega), p.corner_B]
    simp only [serV, serUstar, Polynomial.coeff_coe]
    ring
  · simp [hat]

/-- The series `V_A(Tz) U_{A*}(z) / β(z)`, a series with constant coefficient one. -/
noncomputable def strictP : PowerSeries E[X] := pairSeries p S.A * liftSeries p.beta⁻¹

/-- The series `V_A(Tz) U_{A*}(z) (β(Tz)/β(z) - 1)` of `eq:strict-exchange-series`, written as
`strictP · (β(Tz) - β(z))`. -/
noncomputable def strictW : PowerSeries E[X] :=
  strictP p * (twist p.beta - liftSeries p.beta)

theorem constantCoeff_serV (D : BetaDiagram (n + 1)) : PowerSeries.constantCoeff (serV p D) = 1 := by
  unfold serV
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_V_eq_sum p D (Nat.zero_le _)]
  rw [Finset.sum_eq_single 0]
  · simp [letterOf, p.h_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show (p.U D).coeff 0 = 1 by
        rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact p.constantCoeff_U D]
  · intro y _ hy
    rw [letterOf_of_neg _ (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem constantCoeff_serUstar (D : BetaDiagram (n + 1)) :
    PowerSeries.constantCoeff (serUstar p D) = 1 := p.constantCoeff_U _

theorem constantCoeff_twist (f : PowerSeries E) :
    PowerSeries.constantCoeff (twist f) = Polynomial.C (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twist, pow_zero, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_liftSeries (f : PowerSeries E) :
    PowerSeries.constantCoeff (liftSeries f) = Polynomial.C (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_strictP : PowerSeries.constantCoeff (strictP p) = 1 := by
  unfold strictP pairSeries
  rw [map_mul, map_mul, constantCoeff_twist, constantCoeff_liftSeries, constantCoeff_liftSeries,
    constantCoeff_serV, constantCoeff_serUstar, PowerSeries.constantCoeff_inv,
    p.constantCoeff_beta]
  simp

theorem coeff_mul_congr₂ {R : Type*} [CommRing R] (f f' g g' : PowerSeries R) (t : ℕ)
    (hf : ∀ k ≤ t, PowerSeries.coeff k f = PowerSeries.coeff k f')
    (hg : ∀ k ≤ t, PowerSeries.coeff k g = PowerSeries.coeff k g') :
    PowerSeries.coeff t (f * g) = PowerSeries.coeff t (f' * g') := by
  rw [coeff_mul_congr f f' g t hf, mul_comm f' g, mul_comm f' g',
    coeff_mul_congr g g' f' t hg]

/-- Through degree `M`, `V_B(Tz) U_{B*}(z) - V_A(Tz) U_{A*}(z)` is `strictP · (β(Tz) - β(z))`. -/
theorem coeff_pair_diff {t : ℕ} (ht : t ≤ S.M) :
    PowerSeries.coeff t (pairSeries p S.B) - PowerSeries.coeff t (pairSeries p S.A) =
      PowerSeries.coeff t (strictW p) := by
  obtain ⟨-, -, hV, hU⟩ := inclusive_exchange p
  have hV' : ∀ k ≤ t, PowerSeries.coeff k (twist (serV p S.B)) =
      PowerSeries.coeff k (twist (p.beta * serV p S.A)) := by
    intro k hk
    rw [coeff_twist, coeff_twist]
    congr 2
    exact (Polynomial.coeff_coe _ _).trans (hV k (by omega))
  have hU' : ∀ k ≤ t, PowerSeries.coeff k (liftSeries (serUstar p S.B)) =
      PowerSeries.coeff k (liftSeries (p.beta⁻¹ * serUstar p S.A)) := by
    intro k hk
    rw [coeff_liftSeries, coeff_liftSeries]
    congr 1
    exact (Polynomial.coeff_coe _ _).trans (hU k (by omega))
  have hβ : p.beta⁻¹ * p.beta = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [p.constantCoeff_beta]; exact one_ne_zero)
  have hB : PowerSeries.coeff t (pairSeries p S.B) =
      PowerSeries.coeff t (strictP p * twist p.beta) := by
    unfold pairSeries strictP
    rw [coeff_mul_congr₂ _ (twist (p.beta * serV p S.A)) _ (liftSeries (p.beta⁻¹ * serUstar p S.A))
      t hV' hU', twist_mul, liftSeries_mul]
    have key : ∀ a b c d : PowerSeries E[X], a * c * (b * d) = c * d * b * a := by
      intro a b c d; ring
    rw [key]
    rfl
  have hA : PowerSeries.coeff t (pairSeries p S.A) =
      PowerSeries.coeff t (strictP p * liftSeries p.beta) := by
    unfold strictP
    rw [mul_assoc, ← liftSeries_mul, hβ]
    simp [liftSeries]
  rw [hB, hA, strictW, mul_sub, map_sub]

/-- At a point of the graph, `[V_D]_a [U_{D*}]_{M-a} = 0` for every `a ≤ M`: the replacement of
the row at `a` by itself is the vanishing determinant. -/
theorem coeff_V_mul_coeff_U_rotation {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {a : ℕ}
    (ha : a ≤ S.M) : (p.V D).coeff a * (p.U D.rotation).coeff (S.M - a) = 0 := by
  have h1 := sum_cofactorAt_mul_letter p.h D (M := S.M) (fun j => col_nonneg_of_member hD j)
    (fun j => col_le_of_member hD j) a a
  have h2 : ∑ y ∈ Finset.range (S.M + 1), cofactorAt p.h D a y * letterOf p.h ((a : ℤ) - y) =
      cornerOf p.h D * (p.U D.rotation).coeff (S.M - a) * (p.V D).coeff a := by
    rw [coeff_V_eq_sum p D ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [p.cofactor_eq hD ha]
    ring
  have h3 : ∑ i, (if D.row i = (a : ℤ) then
      ∑ j, (fullMatrixOf p.h D).adjugate j i * letterOf p.h ((a : ℤ) - D.col j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : D.row i = (a : ℤ)
    · rw [if_pos hi]
      have hdet : (fullMatrixOf p.h D).det = 0 := p.graph_member hD
      have e : ∀ j, letterOf p.h ((a : ℤ) - D.col j) = fullMatrixOf p.h D i j := by
        intro j; simp [fullMatrixOf, hi]
      have hm := congrFun (congrFun (Matrix.mul_adjugate (fullMatrixOf p.h D)) i) i
      rw [Matrix.mul_apply, hdet] at hm
      simp only [zero_smul, Matrix.zero_apply] at hm
      rw [← hm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e, mul_comm]
    · rw [if_neg hi]
  rw [h3] at h1
  rw [h1] at h2
  have hk := p.corner_ne_zero hD
  have : cornerOf p.h D * ((p.U D.rotation).coeff (S.M - a) * (p.V D).coeff a) = 0 := by
    rw [← mul_assoc]; exact h2.symm
  have := (mul_eq_zero.1 this).resolve_left hk
  rw [mul_comm]; exact this

theorem coeff_pairSeries_top {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    PowerSeries.coeff S.M (pairSeries p D) = 0 := by
  ext a
  rw [pairSeries, coeff_coeff_twist_mul_lift, Polynomial.coeff_zero]
  split_ifs with ha
  · simp only [serV, serUstar, Polynomial.coeff_coe]
    exact coeff_V_mul_coeff_U_rotation p hD ha
  · rfl

/-- The coefficient of `z^M` of the strict exchange series vanishes. -/
theorem coeff_strictW_top : PowerSeries.coeff S.M (strictW p) = 0 := by
  rw [← coeff_pair_diff p le_rfl, coeff_pairSeries_top p (Or.inr rfl),
    coeff_pairSeries_top p (Or.inl rfl), sub_zero]

/-- `eq:strict-exchange-series`: the restricted row polynomial `D_t(T)|_{s=0}` is `κ` times the
coefficient of `z^t` of `V_A(Tz) U_{A*}(z) (β(Tz)/β(z) - 1)`, for `0 ≤ t < M`. -/
theorem rowPoly_map_eq_strictW (t : ℕ) (ht : t < S.M) :
    (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) =
      Polynomial.C (cornerOf p.h S.A) * PowerSeries.coeff t (strictW p) := by
  rw [rowPoly_map_eq p t ht, coeff_pair_diff p ht.le]

end AtPoint

end SkewCoframeRigidity.Periods
