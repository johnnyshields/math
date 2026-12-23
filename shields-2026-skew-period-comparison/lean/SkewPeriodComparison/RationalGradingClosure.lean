/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import Mathlib.Algebra.Polynomial.Homogenize
import SkewPeriodComparison.GradedDegree
import SkewPeriodComparison.RationalDegree

/-!
# Degree and geometric shape under a rational grading

`lem:graded-degree` and `lem:grading-shape` for a rational function over the fixed base field.
The scale family belongs to the rational function field over the ambient field. Geometric
uniqueness is characteristic-free; descent of the unique finite points uses characteristic zero.
-/

namespace SkewPeriodComparison.RationalGradingClosure

open Polynomial

universe u

variable {K E L : Type u} [Field K] [Field E] [Field L]

private theorem reduced_pair {Q : RatFunc K} {P D : K[X]} (hD : D.Monic)
    (hPD : IsCoprime P D)
    (h : Q = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) D) :
    Q.num = P ∧ Q.denom = D := by
  have hCross := (RatFunc.num_mul_eq_mul_denom_iff hD.ne_zero).2 h
  have hDvd : D ∣ Q.denom := hPD.symm.dvd_of_dvd_mul_left (by rw [← hCross]; exact dvd_mul_left _ _)
  have hDvd' : Q.denom ∣ D := by rw [h]; exact RatFunc.denom_div_dvd P D
  have he : Q.denom = D :=
    eq_of_monic_of_dvd_of_natDegree_le hD Q.monic_denom hDvd
      (natDegree_le_of_dvd hDvd' hD.ne_zero)
  exact ⟨mul_right_cancel₀ hD.ne_zero (by rwa [he] at hCross), he⟩

/-- Extend the coefficient field, without changing the rational variable. -/
noncomputable def coeffMap (f : K →+* E) : RatFunc K →+* RatFunc E :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective f f.injective))

private theorem coeffMap_pair (f : K →+* E) (Q : RatFunc K) :
    (coeffMap f Q).num = Q.num.map f ∧ (coeffMap f Q).denom = Q.denom.map f := by
  apply reduced_pair (Q.monic_denom.map f) (Q.isCoprime_num_denom.map (Polynomial.mapRingHom f))
  conv_lhs => rw [← Q.num_div_denom]
  exact RatFunc.map_apply_div (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective f f.injective)) _ _

@[simp] theorem coeffMap_num (f : K →+* E) (Q : RatFunc K) :
    (coeffMap f Q).num = Q.num.map f := (coeffMap_pair f Q).1

@[simp] theorem coeffMap_denom (f : K →+* E) (Q : RatFunc K) :
    (coeffMap f Q).denom = Q.denom.map f := (coeffMap_pair f Q).2

@[simp] theorem coeffMap_C (f : K →+* E) (c : K) :
    coeffMap f (RatFunc.C c) = RatFunc.C (f c) := by
  rw [← (coeffMap f (RatFunc.C c)).num_div_denom]
  simp [RatFunc.algebraMap_C]

@[simp] theorem coeffMap_X (f : K →+* E) :
    coeffMap f RatFunc.X = RatFunc.X := by
  rw [← (coeffMap f RatFunc.X).num_div_denom]
  simp [RatFunc.algebraMap_X]

/-- Scalar extension preserves the degree of the reduced pair. -/
@[simp] theorem ratMapDegree_coeffMap (f : K →+* E) (Q : RatFunc K) :
    ratMapDegree (coeffMap f Q) = ratMapDegree Q := by
  simp [ratMapDegree, natDegree_map_eq_of_injective f.injective]

/-- Degree of a nonzero Laurent monomial, with signed exponent. -/
theorem ratMapDegree_monomial {c : K} (hc : c ≠ 0) (n : ℤ) :
    ratMapDegree (RatFunc.C c * (RatFunc.X : RatFunc K) ^ n) = n.natAbs := by
  cases n with
  | ofNat n =>
      change ratMapDegree (RatFunc.C c * (RatFunc.X : RatFunc K) ^ (n : ℤ)) = n
      have he : RatFunc.C c * (RatFunc.X : RatFunc K) ^ n =
          algebraMap K[X] (RatFunc K) (C c * X ^ n) := by
        rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [zpow_natCast, he, ratMapDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
        natDegree_one, max_zero, natDegree_C_mul_X_pow _ _ hc]
  | negSucc n =>
      have he : RatFunc.C c * (RatFunc.X : RatFunc K) ^ (Int.negSucc n) =
          algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) (X ^ (n + 1)) := by
        rw [zpow_negSucc, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, div_eq_mul_inv]
      have hcop : IsCoprime (C c) (X ^ (n + 1) : K[X]) := by
        use C c⁻¹, 0
        rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ hc, map_one]
      obtain ⟨hP, hD⟩ := reduced_pair (monic_X.pow (n + 1)) hcop he
      rw [ratMapDegree, hP, hD]
      simp

private theorem ratSubst_eq_eval (Q v : RatFunc K) (hv : ¬ ∃ c : K, v = RatFunc.C c) :
    ratSubst v hv Q = RatFunc.eval (algebraMap K (RatFunc K)) v Q := by
  conv_lhs => rw [← Q.num_div_denom]
  change RatFunc.liftRingHom (Polynomial.aeval v).toRingHom _ _ = _
  rw [RatFunc.liftRingHom_apply_div]
  rfl

private theorem eval_coeffMap (f : K →+* E) (g : E →+* L) (x : L) (Q : RatFunc K) :
    RatFunc.eval g x (coeffMap f Q) = RatFunc.eval (g.comp f) x Q := by
  simp only [RatFunc.eval, coeffMap_num, coeffMap_denom, Polynomial.eval₂_map]

private theorem eval_natural (f : K →+* E) (g : E →+* L) (x : E) (Q : RatFunc K) :
    g (RatFunc.eval f x Q) = RatFunc.eval (g.comp f) (g x) Q := by
  simp only [RatFunc.eval, map_div₀, Polynomial.hom_eval₂]

private theorem not_constant_of_eval_monomial {Q v : RatFunc K} {c : K} (hc : c ≠ 0)
    {d : ℤ} (hd : d ≠ 0)
    (h : RatFunc.eval (algebraMap K (RatFunc K)) v Q = RatFunc.C c * RatFunc.X ^ d) :
    ¬ ∃ x : K, v = RatFunc.C x := by
  rintro ⟨x, rfl⟩
  rw [← RatFunc.algebraMap_eq_C] at h
  have he : RatFunc.eval (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) x) Q =
      algebraMap K (RatFunc K) (RatFunc.eval (RingHom.id K) x Q) := by
    simpa using (eval_natural (RingHom.id K) (algebraMap K (RatFunc K)) x Q).symm
  have hg := congrArg ratMapDegree (he.symm.trans h)
  rw [RatFunc.algebraMap_eq_C, ratMapDegree_monomial hc] at hg
  have hz : ratMapDegree (RatFunc.C (RatFunc.eval (RingHom.id K) x Q)) = 0 := by
    simp [ratMapDegree]
  omega

/-- Full rational degree divisibility from the specialized grading equality. -/
theorem degree_dvd_of_eval_monomial (f : K →+* E) {Q : RatFunc K} {v : RatFunc E}
    {c : E} (hc : c ≠ 0) {d : ℤ} (hd : d ≠ 0)
    (h : RatFunc.eval ((algebraMap E (RatFunc E)).comp f) v Q = RatFunc.C c * RatFunc.X ^ d) :
    (ratMapDegree Q : ℤ) ∣ d := by
  have h' : RatFunc.eval (algebraMap E (RatFunc E)) v (coeffMap f Q) =
      RatFunc.C c * RatFunc.X ^ d := (eval_coeffMap f _ _ _).trans h
  have hv := not_constant_of_eval_monomial hc hd h'
  have hDeg := ratMapDegree_subst (coeffMap f Q) v hv
  rw [ratSubst_eq_eval, h', ratMapDegree_monomial hc, ratMapDegree_coeffMap] at hDeg
  exact Int.natCast_dvd.mpr ⟨ratMapDegree v, hDeg⟩

private theorem grading_eval {f : K →+* E} (γ : E →+* RatFunc E)
    (hFix : ∀ a : K, γ (f a) = RatFunc.C (f a))
    {Q : RatFunc K} {v F : E} {l : K} (hl : l ≠ 0) {d : ℤ}
    (hF : F = f l * RatFunc.eval f v Q) (hGrade : γ F = RatFunc.C F * RatFunc.X ^ d) :
    RatFunc.eval ((algebraMap E (RatFunc E)).comp f) (γ v) Q =
      RatFunc.C (F / f l) * RatFunc.X ^ d := by
  have hScalar : γ.comp f = (algebraMap E (RatFunc E)).comp f := by
    ext a
    exact (hFix a).trans (DFunLike.congr_fun RatFunc.algebraMap_eq_C (f a)).symm
  have h := congrArg γ hF
  rw [hGrade, map_mul, hFix, eval_natural, hScalar] at h
  have hL : RatFunc.C (f l) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr ((_root_.map_ne_zero f).mpr hl)
  apply mul_left_cancel₀ hL
  rw [← h, map_div₀]
  rw [mul_left_comm, ← mul_assoc, div_mul_cancel₀ _ hL]

/-- `lem:graded-degree`. A rational grading fixing the coefficient field gives signed degree
 divisibility. Only the grading morphism and the homogeneous identity at the element are used. -/
theorem graded_degree {f : K →+* E} (γ : E →+* RatFunc E)
    (hFix : ∀ a : K, γ (f a) = RatFunc.C (f a))
    {Q : RatFunc K} {v F : E} (hF₀ : F ≠ 0) {l : K} (hl : l ≠ 0)
    {d : ℤ} (hd : d ≠ 0) (hF : F = f l * RatFunc.eval f v Q)
    (hGrade : γ F = RatFunc.C F * RatFunc.X ^ d) : (ratMapDegree Q : ℤ) ∣ d :=
  degree_dvd_of_eval_monomial f (div_ne_zero hF₀ ((map_ne_zero f).mpr hl)) hd
    (grading_eval γ hFix hl hF hGrade)

/-! ### The geometric zero and pole -/

/-- Evaluation of a degree-`n` homogeneous polynomial on the affine and infinite charts.
`none` represents infinity; its value is the coefficient at degree `n`. -/
def atPoint (p : K[X]) (n : ℕ) (x : Option K) : K :=
  match x with
  | some x => p.eval x
  | none => p.coeff n

/-- The affine-chart coordinate of a projective point given by a reduced rational pair. -/
noncomputable def projectiveValue (v : RatFunc K) (x : Option K) : Option K := by
  classical
  exact if atPoint v.denom (ratMapDegree v) x = 0 then none
    else some (atPoint v.num (ratMapDegree v) x / atPoint v.denom (ratMapDegree v) x)

private theorem top_pair_ne (v : RatFunc K) :
    v.num.coeff (ratMapDegree v) ≠ 0 ∨ v.denom.coeff (ratMapDegree v) ≠ 0 := by
  rcases le_total v.num.natDegree v.denom.natDegree with h | h
  · right
    rw [ratMapDegree, max_eq_right h, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr v.denom_ne_zero
  · by_cases h₀ : v = 0
    · subst v
      right
      simp [ratMapDegree]
    left
    rw [ratMapDegree, max_eq_left h, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero h₀)

private theorem atPoint_pair_ne (v : RatFunc K) (x : Option K) :
    atPoint v.num (ratMapDegree v) x ≠ 0 ∨ atPoint v.denom (ratMapDegree v) x ≠ 0 := by
  cases x with
  | none => exact top_pair_ne v
  | some x => exact (v.isCoprime_num_denom.map (evalRingHom x)).ne_zero_or_ne_zero

private theorem degree_pos_of_nonconstant (v : RatFunc K) (hv : ¬ ∃ c : K, v = RatFunc.C c) :
    0 < ratMapDegree v := by
  by_contra! he
  have ha := le_max_left v.num.natDegree v.denom.natDegree
  have hb := le_max_right v.num.natDegree v.denom.natDegree
  change max v.num.natDegree v.denom.natDegree ≤ 0 at he
  exact hv ((RatFunc.eq_C_iff v).2 ⟨by omega, by omega⟩)

private theorem projectiveValue_surjective [IsAlgClosed K] {v : RatFunc K}
    (hv : ¬ ∃ c : K, v = RatFunc.C c) : Function.Surjective (projectiveValue v) := by
  intro y
  have hN := degree_pos_of_nonconstant v hv
  cases y with
  | none =>
    by_cases hb : 0 < v.denom.natDegree
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root v.denom
        (ne_of_gt (natDegree_pos_iff_degree_pos.mp hb))
      exact ⟨some x, by simp [projectiveValue, atPoint, hx.eq_zero]⟩
    · exact ⟨none, by simp [projectiveValue, atPoint,
        coeff_eq_zero_of_natDegree_lt (show v.denom.natDegree < ratMapDegree v by omega)]⟩
  | some y =>
    let R := v.num - C y * v.denom
    have hp (x : Option K)
        (he : atPoint v.num (ratMapDegree v) x = y * atPoint v.denom (ratMapDegree v) x) :
        projectiveValue v x = some y := by
      have hb : atPoint v.denom (ratMapDegree v) x ≠ 0 := by
        intro hB
        exact (atPoint_pair_ne v x).elim (fun hA => hA (by simp [he, hB])) (fun hB' => hB' hB)
      simp [projectiveValue, hb, he]
    by_cases hdeg : 0 < R.natDegree
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root R (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdeg))
      refine ⟨some x, hp _ ?_⟩
      exact sub_eq_zero.mp (by simpa [R, atPoint] using hx.eq_zero)
    · refine ⟨none, hp _ ?_⟩
      have hc : R.coeff (ratMapDegree v) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      exact sub_eq_zero.mp (by simpa [R, atPoint, coeff_sub, coeff_C_mul] using hc)

private theorem eval_homogenize_at_infinity (p : K[X]) (n : ℕ) (a : K) :
    MvPolynomial.eval ![a, 0] (p.homogenize n) = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [homogenize_add, map_add, hp, hq, coeff_add, add_mul]
  | monomial m c =>
      by_cases hm : m ≤ n
      · conv_lhs => rw [← C_mul_X_pow_eq_monomial, homogenize_C_mul, homogenize_X_pow hm]
        rw [coeff_monomial]
        by_cases hmn : m = n
        · subst m
          simp
        · have hs : n - m ≠ 0 := by omega
          simp [hmn, zero_pow hs]
      · rw [homogenize_monomial_of_lt (by omega), map_zero, coeff_monomial]
        simp [show m ≠ n by omega]

private noncomputable def pullback (p : K[X]) (n : ℕ) (v : RatFunc K) : K[X] :=
  MvPolynomial.eval₂Hom C ![v.num, v.denom] (p.homogenize n)

private theorem pullback_eval (p : K[X]) (n : ℕ) (v : RatFunc K) (x : K) :
    (pullback p n v).eval x =
      MvPolynomial.eval ![v.num.eval x, v.denom.eval x] (p.homogenize n) := by
  change evalRingHom x (MvPolynomial.eval₂Hom C ![v.num, v.denom] (p.homogenize n)) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (evalRingHom x).comp C = RingHom.id K := by ext c; simp
  rw [hC]
  have he : (fun i => evalRingHom x (![v.num, v.denom] i)) = ![v.num.eval x, v.denom.eval x] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

private theorem pullback_image (p : K[X]) {n : ℕ} (hp : p.natDegree ≤ n) (v : RatFunc K) :
    algebraMap K[X] (RatFunc K) (pullback p n v) =
      Polynomial.aeval v p * (algebraMap K[X] (RatFunc K) v.denom) ^ n := by
  unfold pullback
  rw [MvPolynomial.map_eval₂Hom]
  let g : Fin 2 → RatFunc K :=
    ![algebraMap K[X] (RatFunc K) v.num, algebraMap K[X] (RatFunc K) v.denom]
  have hg : (fun i => algebraMap K[X] (RatFunc K) (![v.num, v.denom] i)) = g := by
    funext i
    fin_cases i <;> rfl
  have hC : (algebraMap K[X] (RatFunc K)).comp C = algebraMap K (RatFunc K) := by
    ext c
    simp [RatFunc.algebraMap_eq_C]
  rw [hg, hC]
  change MvPolynomial.eval₂ (algebraMap K (RatFunc K)) g (p.homogenize n) = _
  rw [← MvPolynomial.eval_map, ← Polynomial.homogenize_map, Polynomial.eval_homogenize
    (by simpa using hp) g (RatFunc.algebraMap_ne_zero v.denom_ne_zero)]
  change (p.map (algebraMap K (RatFunc K))).eval
    (algebraMap K[X] (RatFunc K) v.num / algebraMap K[X] (RatFunc K) v.denom) * _ = _
  rw [RatFunc.num_div_denom, ← Polynomial.eval₂_eq_eval_map]
  rfl

private theorem pullback_zero_iff (p : K[X]) {n : ℕ} (hp : p.natDegree ≤ n)
    (v : RatFunc K) (x : K) :
    (pullback p n v).eval x = 0 ↔ atPoint p n (projectiveValue v (some x)) = 0 := by
  rw [pullback_eval]
  by_cases hb : v.denom.eval x = 0
  · have ha : v.num.eval x ≠ 0 :=
      (atPoint_pair_ne v (some x)).resolve_right (not_not_intro hb)
    simp [projectiveValue, atPoint, hb, eval_homogenize_at_infinity, pow_ne_zero n ha]
  · rw [Polynomial.eval_homogenize hp ![v.num.eval x, v.denom.eval x] hb]
    simp [projectiveValue, atPoint, hb, pow_ne_zero n hb]

private theorem no_zero_or_pole_at_nonzero {Q v : RatFunc K} {c : K} (hc : c ≠ 0)
    {d : ℤ} (hv : ¬ ∃ a : K, v = RatFunc.C a)
    (h : RatFunc.eval (algebraMap K (RatFunc K)) v Q = RatFunc.C c * RatFunc.X ^ d)
    {x : K} (hx : x ≠ 0) :
    atPoint Q.num (ratMapDegree Q) (projectiveValue v (some x)) ≠ 0 ∧
      atPoint Q.denom (ratMapDegree Q) (projectiveValue v (some x)) ≠ 0 := by
  let P := pullback Q.num (ratMapDegree Q) v
  let D := pullback Q.denom (ratMapDegree Q) v
  have hp := pullback_image Q.num (le_max_left _ Q.denom.natDegree) v
  have hq := pullback_image Q.denom (le_max_right Q.num.natDegree _) v
  change algebraMap K[X] (RatFunc K) P = _ at hp
  change algebraMap K[X] (RatFunc K) D = _ at hq
  have hB := pow_ne_zero (max Q.num.natDegree Q.denom.natDegree)
    (RatFunc.algebraMap_ne_zero v.denom_ne_zero)
  have hDen : algebraMap K[X] (RatFunc K) D ≠ 0 := by
    rw [hq]
    have hInj := transcendental_iff_injective.mp (v.transcendental_of_ne_C hv)
    exact mul_ne_zero (fun h₀ => Q.denom_ne_zero (hInj (by simpa using h₀))) hB
  have hFrac : algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) D =
      RatFunc.C c * RatFunc.X ^ d := by
    rw [hp, hq, mul_div_mul_right _ _ hB]
    exact h
  have hpq : P.eval x = 0 ↔ D.eval x = 0 := by
    cases d with
    | ofNat n =>
      change _ = RatFunc.C c * (RatFunc.X : RatFunc K) ^ (n : ℤ) at hFrac
      have he : RatFunc.C c * (RatFunc.X : RatFunc K) ^ n =
          algebraMap K[X] (RatFunc K) (C c * X ^ n) := by
        rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [zpow_natCast, he] at hFrac
      have e : P = (C c * X ^ n) * D :=
        RatFunc.algebraMap_injective K (by rw [map_mul]; exact (div_eq_iff hDen).mp hFrac)
      rw [e]
      simp [hc, pow_ne_zero n hx]
    | negSucc n =>
      have he : RatFunc.C c * (RatFunc.X : RatFunc K) ^ (Int.negSucc n) =
          algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) (X ^ (n + 1)) := by
        rw [zpow_negSucc, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, div_eq_mul_inv]
      rw [he] at hFrac
      have hX := RatFunc.algebraMap_ne_zero (pow_ne_zero (n + 1) (X_ne_zero (R := K)))
      have e : P * X ^ (n + 1) = C c * D :=
        RatFunc.algebraMap_injective K (by
          simpa only [map_mul] using ((div_eq_div_iff hDen hX).mp hFrac))
      have he' := congrArg (fun p : K[X] => p.eval x) e
      simp only [eval_mul, eval_pow, eval_X, eval_C] at he'
      calc
        P.eval x = 0 ↔ P.eval x * x ^ (n + 1) = 0 := by simp [pow_ne_zero (n + 1) hx]
        _ ↔ D.eval x = 0 := by rw [he']; simp [hc]
  change (pullback Q.num (ratMapDegree Q) v).eval x = 0 ↔
    (pullback Q.denom (ratMapDegree Q) v).eval x = 0 at hpq
  rw [pullback_zero_iff (n := ratMapDegree Q) Q.num (le_max_left _ Q.denom.natDegree),
    pullback_zero_iff (n := ratMapDegree Q) Q.denom (le_max_right Q.num.natDegree _)] at hpq
  rcases atPoint_pair_ne Q (projectiveValue v (some x)) with ha | hb
  · exact ⟨ha, fun hb => ha (hpq.mpr hb)⟩
  · exact ⟨fun ha => hb (hpq.mp ha), hb⟩

private theorem exists_atPoint_zero [IsAlgClosed K] {p : K[X]} {n : ℕ}
    (hn : 0 < n) : ∃ x : Option K, atPoint p n x = 0 := by
  by_cases hp : 0 < p.natDegree
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (ne_of_gt (natDegree_pos_iff_degree_pos.mp hp))
    exact ⟨some x, hx.eq_zero⟩
  · exact ⟨none, coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- Over an algebraically closed field the numerator and denominator each have exactly one
projective root. This part of `lem:grading-shape` does not require characteristic zero. -/
theorem geometric_shape [IsAlgClosed K] {Q v : RatFunc K} {c : K} (hc : c ≠ 0) {d : ℤ}
    (hd : d ≠ 0)
    (h : RatFunc.eval (algebraMap K (RatFunc K)) v Q = RatFunc.C c * RatFunc.X ^ d) :
    ∃ z p : Option K, z ≠ p ∧ 0 < ratMapDegree Q ∧
      (∀ x, atPoint Q.num (ratMapDegree Q) x = 0 ↔ x = z) ∧
      (∀ x, atPoint Q.denom (ratMapDegree Q) x = 0 ↔ x = p) := by
  have hv := not_constant_of_eval_monomial hc hd h
  have hDeg := ratMapDegree_subst Q v hv
  rw [ratSubst_eq_eval, h, ratMapDegree_monomial hc] at hDeg
  have hQ : 0 < ratMapDegree Q := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at hDeg
    exact hd (Int.natAbs_eq_zero.mp hDeg)
  let v₀ := projectiveValue v (some 0)
  let vInf := projectiveValue v none
  have hSupp (x : Option K)
      (he : atPoint Q.num (ratMapDegree Q) x = 0 ∨ atPoint Q.denom (ratMapDegree Q) x = 0) :
      x = v₀ ∨ x = vInf := by
    obtain ⟨y, rfl⟩ := projectiveValue_surjective hv x
    cases y with
    | none => exact Or.inr rfl
    | some y =>
      by_cases hy : y = 0
      · exact Or.inl (by rw [hy])
      rcases no_zero_or_pole_at_nonzero hc hv h hy with ⟨h₁, h₂⟩
      exact (he.elim h₁ h₂).elim
  obtain ⟨z, hz⟩ := exists_atPoint_zero (p := Q.num) hQ
  obtain ⟨p, hp⟩ := exists_atPoint_zero (p := Q.denom) hQ
  have hDisjoint (x y : Option K)
      (ha : atPoint Q.num (ratMapDegree Q) x = 0)
      (hb : atPoint Q.denom (ratMapDegree Q) y = 0) : x ≠ y := by
    rintro rfl
    exact (atPoint_pair_ne Q x).elim (fun h' => h' ha) (fun h' => h' hb)
  have hzp := hDisjoint z p hz hp
  have hTwo (x : Option K) (hx : x = v₀ ∨ x = vInf) : x = z ∨ x = p := by
    rcases hSupp z (Or.inl hz) with hz' | hz' <;>
      rcases hSupp p (Or.inr hp) with hp' | hp' <;> aesop
  refine ⟨z, p, hzp, hQ, ?_, ?_⟩
  · intro x
    refine ⟨fun hx => (hTwo x (hSupp x (Or.inl hx))).resolve_right (hDisjoint x p hx hp), ?_⟩
    rintro rfl
    exact hz
  · intro x
    refine ⟨fun hx => (hTwo x (hSupp x (Or.inr hx))).resolve_left (Ne.symm (hDisjoint z x hz hx)), ?_⟩
    rintro rfl
    exact hp

/-! ### Descent of the projective roots -/

/-- Affine factor of a projective point: the factor at infinity is the constant one. -/
noncomputable def linearFactor : Option K → K[X]
  | none => 1
  | some a => X - C a

/-- A projective linear ratio with the indicated zero and pole. -/
noncomputable def linearRatio (z p : Option K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (linearFactor z) /
    algebraMap K[X] (RatFunc K) (linearFactor p)

/-- A fractional linear function over the indicated coefficient field. -/
def IsFractionalLinear (M : RatFunc K) : Prop :=
  ∃ a b c e : K, a * e - b * c ≠ 0 ∧
    M = (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C e)

/-- Distinct zero and pole give a nondegenerate fractional linear function. -/
theorem linearRatio_isFractionalLinear {z p : Option K} (h : z ≠ p) :
    IsFractionalLinear (linearRatio z p) := by
  cases z with
  | none =>
    cases p with
    | none => exact (h rfl).elim
    | some b =>
      refine ⟨0, 1, 1, -b, by simp, ?_⟩
      simp [linearRatio, linearFactor, RatFunc.algebraMap_X, RatFunc.algebraMap_C, sub_eq_add_neg]
  | some a =>
    cases p with
    | none =>
      refine ⟨1, -a, 0, 1, by simp, ?_⟩
      simp [linearRatio, linearFactor, RatFunc.algebraMap_X, RatFunc.algebraMap_C, sub_eq_add_neg]
    | some b =>
      refine ⟨1, -a, 1, -b, ?_, ?_⟩
      · have hab : a ≠ b := fun he => h (congrArg some he)
        simpa only [one_mul, mul_one, neg_sub_neg] using sub_ne_zero.mpr hab
      · simp [linearRatio, linearFactor, RatFunc.algebraMap_X, RatFunc.algebraMap_C, sub_eq_add_neg]

private theorem descend_atPoint [CharZero K] [IsAlgClosed L] (f : K →+* L)
    {P : K[X]} (hP : P ≠ 0) {n : ℕ} (hn : 0 < n) (hdeg : P.natDegree ≤ n)
    {r : Option L} (hRoot : ∀ x, atPoint (P.map f) n x = 0 ↔ x = r) :
    ∃ a : Option K, r = a.map f ∧ P = C P.leadingCoeff * (linearFactor a) ^ n := by
  cases r with
  | none =>
    have hConst : P.natDegree = 0 := by
      by_contra hd
      have hd' : 0 < (P.map f).natDegree := by
        rw [natDegree_map_eq_of_injective f.injective]
        omega
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map f)
        (ne_of_gt (natDegree_pos_iff_degree_pos.mp hd'))
      have hne : some x = (none : Option L) := (hRoot (some x)).mp hx.eq_zero
      cases hne
    refine ⟨none, rfl, ?_⟩
    simpa [linearFactor, leadingCoeff, hConst] using eq_C_of_natDegree_eq_zero hConst
  | some r =>
    have hTop : (P.map f).coeff n ≠ 0 := by
      intro hzero
      have hne := (hRoot none).mp hzero
      cases hne
    have hDeg : P.natDegree = n := by
      refine eq_of_le_of_not_lt hdeg fun hlt => hTop (coeff_eq_zero_of_natDegree_lt ?_)
      simpa only [natDegree_map_eq_of_injective f.injective] using hlt
    have hCard : (P.map f).roots.card = (P.map f).natDegree :=
      IsAlgClosed.card_roots_eq_natDegree
    have hRep : (P.map f).roots = Multiset.replicate n r := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [hCard, natDegree_map_eq_of_injective f.injective, hDeg], fun x hx => ?_⟩
      exact Option.some.inj ((hRoot (some x)).mp (mem_roots'.mp hx).2)
    have hPow := C_leadingCoeff_mul_prod_multiset_X_sub_C hCard
    rw [hRep, Multiset.map_replicate, Multiset.prod_replicate, leadingCoeff_map] at hPow
    let a : K := -P.nextCoeff / (P.leadingCoeff * (n : K))
    have hN₀ : (n : L) ≠ 0 := by
      have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simpa only [map_natCast] using ((_root_.map_ne_zero f).mpr hK)
    have hlc : f P.leadingCoeff ≠ 0 :=
      (_root_.map_ne_zero f).mpr (leadingCoeff_ne_zero.mpr hP)
    have hNext := congrArg nextCoeff hPow
    rw [nextCoeff_map_eq, nextCoeff_C_mul, (monic_X_sub_C r).nextCoeff_pow,
      nextCoeff_X_sub_C, nsmul_eq_mul] at hNext
    have ha : f a = r := by
      dsimp only [a]
      rw [map_div₀, map_neg, map_mul, map_natCast]
      apply (div_eq_iff (mul_ne_zero hlc hN₀)).mpr
      rw [← hNext]
      ring
    refine ⟨some a, congrArg some ha.symm, map_injective f f.injective ?_⟩
    simpa [linearFactor, ha] using hPow.symm

/-- Full rational shape from the specialized grading relation. The zero and the pole are
distinct points over `K`, and the displayed linear ratio is raised to the reduced map degree.
Uniqueness is measured over the algebraic closure of the ambient coefficient field `E`. -/
theorem shape_of_eval_monomial [CharZero K] (f : K →+* E)
    {Q : RatFunc K} {v : RatFunc E} {c : E} (hc : c ≠ 0) {d : ℤ} (hd : d ≠ 0)
    (h : RatFunc.eval ((algebraMap E (RatFunc E)).comp f) v Q = RatFunc.C c * RatFunc.X ^ d) :
    let f' := (algebraMap E (AlgebraicClosure E)).comp f
    let Q' := coeffMap f' Q
    ∃ (c₀ : K) (z p : Option K), c₀ ≠ 0 ∧ z ≠ p ∧ 0 < ratMapDegree Q ∧
      Q = RatFunc.C c₀ * (linearRatio z p) ^ ratMapDegree Q ∧
      IsFractionalLinear (linearRatio z p) ∧
      (∀ x, atPoint Q'.num (ratMapDegree Q) x = 0 ↔ x = z.map f') ∧
      (∀ x, atPoint Q'.denom (ratMapDegree Q) x = 0 ↔ x = p.map f') := by
  let Ω := AlgebraicClosure E
  let g : E →+* Ω := algebraMap E Ω
  let f' := g.comp f
  let Q' := coeffMap f' Q
  have hCoeff : (coeffMap g).comp ((algebraMap E (RatFunc E)).comp f) =
      (algebraMap Ω (RatFunc Ω)).comp f' := by
    ext x
    change coeffMap g (algebraMap E (RatFunc E) (f x)) =
      algebraMap Ω (RatFunc Ω) (g (f x))
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, coeffMap_C]
  have h' := congrArg (coeffMap g) h
  rw [eval_natural, hCoeff, map_mul, coeffMap_C, map_zpow₀, coeffMap_X, ← eval_coeffMap] at h'
  change RatFunc.eval (algebraMap Ω (RatFunc Ω)) (coeffMap g v) Q' =
    RatFunc.C (g c) * RatFunc.X ^ d at h'
  obtain ⟨z', p', hDistinct, hPos, hz, hp⟩ :=
    geometric_shape ((_root_.map_ne_zero g).mpr hc) hd h'
  have hDeg : ratMapDegree Q' = ratMapDegree Q := ratMapDegree_coeffMap f' Q
  rw [hDeg] at hPos hz hp
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp [ratMapDegree] at hPos
  have hNum := RatFunc.num_ne_zero hQ
  have hLeading : Q.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hNum
  change (∀ x, atPoint (coeffMap f' Q).num (ratMapDegree Q) x = 0 ↔ x = z') at hz
  change (∀ x, atPoint (coeffMap f' Q).denom (ratMapDegree Q) x = 0 ↔ x = p') at hp
  simp only [coeffMap_num] at hz
  simp only [coeffMap_denom] at hp
  obtain ⟨z, hz', hN⟩ := descend_atPoint f' hNum hPos (le_max_left _ _) hz
  obtain ⟨p, hp', hD⟩ := descend_atPoint f' Q.denom_ne_zero hPos (le_max_right _ _) hp
  have hzp : z ≠ p := fun he => hDistinct (by rw [hz', hp', he])
  refine ⟨_, z, p, hLeading, hzp, hPos, ?_, linearRatio_isFractionalLinear hzp, ?_, ?_⟩
  · rw [Q.monic_denom.leadingCoeff, C_1, one_mul] at hD
    calc
      Q = algebraMap K[X] (RatFunc K) Q.num / algebraMap K[X] (RatFunc K) Q.denom :=
        Q.num_div_denom.symm
      _ = algebraMap K[X] (RatFunc K) (C Q.num.leadingCoeff * (linearFactor z) ^ ratMapDegree Q) /
          algebraMap K[X] (RatFunc K) ((linearFactor p) ^ ratMapDegree Q) :=
        congrArg₂ (fun A B => algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) hN hD
      _ = _ := by
        rw [linearRatio, div_pow, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, mul_div_assoc]
  · intro x
    change atPoint (coeffMap f' Q).num (ratMapDegree Q) x = 0 ↔ x = z.map f'
    rw [coeffMap_num, ← hz']
    exact hz x
  · intro x
    change atPoint (coeffMap f' Q).denom (ratMapDegree Q) x = 0 ↔ x = p.map f'
    rw [coeffMap_denom, ← hp']
    exact hp x

/-- `lem:grading-shape`, over the printed coefficient field. No rationality of the two
geometric points or nonconstancy of the scale family is an extra hypothesis. -/
theorem grading_shape [CharZero K] {f : K →+* E} (γ : E →+* RatFunc E)
    (hFix : ∀ a : K, γ (f a) = RatFunc.C (f a))
    {Q : RatFunc K} {v F : E} (hF₀ : F ≠ 0) {l : K} (hl : l ≠ 0)
    {d : ℤ} (hd : d ≠ 0) (hF : F = f l * RatFunc.eval f v Q)
    (hGrade : γ F = RatFunc.C F * RatFunc.X ^ d) :
    let f' := (algebraMap E (AlgebraicClosure E)).comp f
    let Q' := coeffMap f' Q
    ∃ (c₀ : K) (z p : Option K), c₀ ≠ 0 ∧ z ≠ p ∧ 0 < ratMapDegree Q ∧
      Q = RatFunc.C c₀ * (linearRatio z p) ^ ratMapDegree Q ∧
      IsFractionalLinear (linearRatio z p) ∧
      (∀ x, atPoint Q'.num (ratMapDegree Q) x = 0 ↔ x = z.map f') ∧
      (∀ x, atPoint Q'.denom (ratMapDegree Q) x = 0 ↔ x = p.map f') :=
  shape_of_eval_monomial f (div_ne_zero hF₀ ((_root_.map_ne_zero f).mpr hl)) hd
    (grading_eval γ hFix hl hF hGrade)

/-- The polynomial conclusion of `lem:grading-shape`, allowing a rational scale family
over an extension field. The pole of the polynomial is at infinity, so the unique linear
factor is monic affine over the original field. -/
theorem polynomial_shape_of_eval_monomial [CharZero K] (f : K →+* E)
    {P : K[X]} {v : RatFunc E} {c : E} (hc : c ≠ 0) {d : ℤ} (hd : d ≠ 0)
    (h : P.eval₂ ((algebraMap E (RatFunc E)).comp f) v = RatFunc.C c * RatFunc.X ^ d) :
    ∃ c₀ a : K, c₀ ≠ 0 ∧ P = C c₀ * (X - C a) ^ P.natDegree := by
  let Q := algebraMap K[X] (RatFunc K) P
  have hEval : RatFunc.eval ((algebraMap E (RatFunc E)).comp f) v Q =
      RatFunc.C c * RatFunc.X ^ d := by
    simpa only [Q, RatFunc.eval, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      eval₂_one, div_one] using h
  obtain ⟨c₀, z, p, hc₀, hzp, hPos, hShape, -, -, hPole⟩ :=
    shape_of_eval_monomial f hc hd hEval
  have hDeg : ratMapDegree Q = P.natDegree := by
    change ratMapDegree (algebraMap K[X] (RatFunc K) P) = P.natDegree
    rw [ratMapDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one, max_zero]
  have hAtInf := (hPole none).mp (by
    have hDenom : (coeffMap ((algebraMap E (AlgebraicClosure E)).comp f) Q).denom = 1 := by
      simp [Q]
    rw [hDenom]
    change (1 : (AlgebraicClosure E)[X]).coeff (ratMapDegree Q) = 0
    simp [coeff_one, hPos.ne'])
  have hpn : p = none := by
    cases p with
    | none => rfl
    | some a => cases hAtInf
  subst p
  cases z with
  | none => exact (hzp rfl).elim
  | some a =>
    refine ⟨c₀, a, hc₀, RatFunc.algebraMap_injective K ?_⟩
    rw [map_mul, map_pow, RatFunc.algebraMap_C]
    simpa only [Q, hDeg, linearRatio, linearFactor, map_one, div_one] using hShape

end SkewPeriodComparison.RationalGradingClosure
