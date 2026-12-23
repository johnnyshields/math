/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.PathContinuant
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.NormNum

/-!
# Boundary comparison after reading the common cap

The signed edge product need not agree in advance. Equality of the three
complete boundary observations and the inherited four-minor identities
forces the ordered boundary pair, its whole-reversal alternative, or constant
resonance. The last alternative does not by itself give an endpoint minor.
-/

namespace SkewAreaInduction.ContinuantPath

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem eq_or_neg_of_square_add_constant {U V : K[X]} {a b : K}
    (h : U ^ 2 + C a = V ^ 2 + C b) :
    U = V ∨ U = -V ∨ U.natDegree = 0 ∧ V.natDegree = 0 := by
  have hf : (U - V) * (U + V) = C (b - a) := by
    rw [map_sub]
    linear_combination h
  by_cases hz : b - a = 0
  · rw [hz, map_zero, mul_eq_zero] at hf
    exact hf.elim (fun h => Or.inl (sub_eq_zero.mp h))
      (fun h => Or.inr (Or.inl (eq_neg_iff_add_eq_zero.mpr h)))
  · have hn : (C (b - a) : K[X]) ≠ 0 := (map_ne_zero_iff C C_injective).2 hz
    have hne := mul_ne_zero_iff.mp (show (U - V) * (U + V) ≠ 0 by rw [hf]; exact hn)
    have hd := congrArg natDegree hf
    rw [natDegree_mul hne.1 hne.2, natDegree_C] at hd
    obtain ⟨x, hx⟩ := natDegree_eq_zero.mp (by omega : (U - V).natDegree = 0)
    obtain ⟨y, hy⟩ := natDegree_eq_zero.mp (by omega : (U + V).natDegree = 0)
    have ht (j : ℕ) (hj : 0 < j) : U.coeff j = 0 ∧ V.coeff j = 0 := by
      have h₁ := congrArg (fun P : K[X] => P.coeff j) hx
      have h₂ := congrArg (fun P : K[X] => P.coeff j) hy
      simp only [coeff_C, hj.ne', ite_false, coeff_sub, coeff_add] at h₁ h₂
      have hU : (2 : K) * U.coeff j = 0 := by linear_combination -h₁ - h₂
      have hV : (2 : K) * V.coeff j = 0 := by linear_combination h₁ - h₂
      exact ⟨(mul_eq_zero.mp hU).resolve_left (by norm_num),
        (mul_eq_zero.mp hV).resolve_left (by norm_num)⟩
    have degree_zero (P : K[X]) (h : ∀ j > 0, P.coeff j = 0) : P.natDegree = 0 := by
      by_contra hp
      have hpos := Nat.pos_of_ne_zero hp
      have hz := h P.natDegree hpos
      rw [coeff_natDegree, leadingCoeff_eq_zero] at hz
      exact (ne_zero_of_natDegree_gt hpos) hz
    exact Or.inr (Or.inr ⟨degree_zero U (fun j hj => (ht j hj).1),
      degree_zero V (fun j hj => (ht j hj).2)⟩)

/-- Compare the inherited minors after the three complete common-cap
observations agree in one directed endpoint alignment. Either the inherited
pair agrees, the equal-endpoint pair is exchanged, or both differences are
constant at equal endpoints. -/
theorem boundary_alternatives {Q A B E A' B' E' : K[X]} {u v γ γ' : K}
    (hQ : Q.Monic) (hq : 0 < Q.natDegree)
    (hA : A.natDegree < Q.natDegree) (hB : B.natDegree < Q.natDegree)
    (hA' : A'.natDegree < Q.natDegree) (hB' : B'.natDegree < Q.natDegree)
    (hsum : A + B = A' + B')
    (hH : (X - C v) * A + (X - C u) * B + E =
      (X - C v) * A' + (X - C u) * B' + E')
    (hD : A * B - Q * E = C γ) (hD' : A' * B' - Q * E' = C γ') :
    (A = A' ∧ B = B' ∧ E = E') ∨
    (u = v ∧ A = B' ∧ B = A' ∧ E = E') ∨
    (u = v ∧ (B - A).natDegree = 0 ∧ (B' - A').natDegree = 0) := by
  let W := Q * C (u - v)
  let U := B - A + W
  let V := B' - A' + W
  have hx : U ^ 2 + C (4 * γ) = V ^ 2 + C (4 * γ') := by
    dsimp only [U, V, W]
    simp only [map_mul, map_sub, map_ofNat]
    linear_combination 4 * (hD' - hD - Q * hH) +
      (A + B + A' + B' + 4 * (X - C u) * Q + 2 * Q * (C u - C v)) * hsum
  have hf (a b : K[X]) (ha : a.natDegree < Q.natDegree) (hb : b.natDegree < Q.natDegree)
      (hne : u ≠ v) : (b - a + W).natDegree = Q.natDegree ∧
      (b - a + W).leadingCoeff = u - v := by
    have hW : W.natDegree = Q.natDegree := by
      dsimp only [W]
      rw [mul_comm, natDegree_C_mul (sub_ne_zero.mpr hne)]
    have hl : (b - a).natDegree < W.natDegree := by
      rw [hW]
      exact (natDegree_sub_le b a).trans_lt (max_lt_iff.mpr ⟨hb, ha⟩)
    refine ⟨(natDegree_add_eq_right_of_natDegree_lt hl).trans hW, ?_⟩
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hl)]
    dsimp only [W]
    rw [mul_comm, leadingCoeff_mul_monic hQ, leadingCoeff_C]
  have htwo : (2 : K[X]) ≠ 0 := by norm_num
  rcases eq_or_neg_of_square_add_constant hx with h | h | ⟨h, h'⟩
  · have ha : A = A' := by
      apply mul_left_cancel₀ htwo
      change B - A + W = B' - A' + W at h
      linear_combination hsum - h
    have hb : B = B' := by linear_combination hsum - ha
    exact Or.inl ⟨ha, hb, by simpa only [ha, hb, add_right_inj] using hH⟩
  · have he : u = v := by
      by_contra hne
      have hl := congrArg leadingCoeff h
      rw [leadingCoeff_neg, (hf A B hA hB hne).2, (hf A' B' hA' hB' hne).2] at hl
      have hv : (2 : K) * (u - v) = 0 := by linear_combination hl
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (by norm_num)))
    subst v
    have ha : A = B' := by
      apply mul_left_cancel₀ htwo
      simp only [U, V, W, sub_self, map_zero, mul_zero, add_zero] at h
      linear_combination hsum - h
    have hb : B = A' := by linear_combination hsum - ha
    refine Or.inr (Or.inl ⟨rfl, ha, hb, ?_⟩)
    apply add_left_cancel (a := (X - C u) * A' + (X - C u) * B')
    rwa [ha, hb, add_comm ((X - C u) * B') ((X - C u) * A')] at hH
  · have he : u = v := by
      by_contra hne
      exact hq.ne' ((hf A B hA hB hne).1.symm.trans h)
    subst v
    exact Or.inr (Or.inr ⟨rfl, by
      simpa only [U, W, sub_self, map_zero, mul_zero, add_zero] using h, by
      simpa only [V, W, sub_self, map_zero, mul_zero, add_zero] using h'⟩)

/-- A single transcendental cap coordinate separates the three complete
polynomial coefficients, not just a selected finite set of scalar evaluations. -/
theorem free_cap_coefficients {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a : L} (ha : Transcendental F a) {P₂ P₁ P₀ Q₂ Q₁ Q₀ : F[X]}
    (h :
      P₂.map (algebraMap F L) * C (a ^ 2) + P₁.map (algebraMap F L) * C a +
        P₀.map (algebraMap F L) =
      Q₂.map (algebraMap F L) * C (a ^ 2) + Q₁.map (algebraMap F L) * C a +
        Q₀.map (algebraMap F L)) :
    P₂ = Q₂ ∧ P₁ = Q₁ ∧ P₀ = Q₀ := by
  have hcoeff (j : ℕ) :
      C (P₂.coeff j) * X ^ 2 + C (P₁.coeff j) * X + C (P₀.coeff j) =
      C (Q₂.coeff j) * X ^ 2 + C (Q₁.coeff j) * X + C (Q₀.coeff j) := by
    apply (transcendental_iff_injective.mp ha)
    have hj := congrArg (fun p : L[X] => p.coeff j) h
    simp only [coeff_add, coeff_mul_C, coeff_map] at hj
    simpa only [map_add, map_mul, map_pow, aeval_C, aeval_X] using hj
  refine ⟨Polynomial.ext fun j => ?_, Polynomial.ext fun j => ?_, Polynomial.ext fun j => ?_⟩
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using
      congrArg (fun p : F[X] => p.coeff 2) (hcoeff j)
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using
      congrArg (fun p : F[X] => p.coeff 1) (hcoeff j)
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using
      congrArg (fun p : F[X] => p.coeff 0) (hcoeff j)

omit [CharZero K] in
/-- The linear and constant common-cap coefficients determine the unordered
endpoint offsets and the interior boundary sum. When the offsets are aligned,
they also determine the entire remaining boundary polynomial. -/
theorem endpoint_offsets_of_coefficients
    {Q A B E A' B' E' : K[X]} {u v u' v' : K}
    (hQ : Q.Monic)
    (hA : A.natDegree < Q.natDegree) (hB : B.natDegree < Q.natDegree)
    (hE : E.natDegree < Q.natDegree)
    (hA' : A'.natDegree < Q.natDegree) (hB' : B'.natDegree < Q.natDegree)
    (hE' : E'.natDegree < Q.natDegree)
    (h₁ : (2 * X - C (u + v)) * Q + (A + B) =
      (2 * X - C (u' + v')) * Q + (A' + B'))
    (h₀ : (X - C u) * (X - C v) * Q + ((X - C v) * A + (X - C u) * B + E) =
      (X - C u') * (X - C v') * Q + ((X - C v') * A' + (X - C u') * B' + E')) :
    ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧ A + B = A' + B' ∧
    (u = u' → v = v' →
      (X - C v) * A + (X - C u) * B + E =
        (X - C v) * A' + (X - C u) * B' + E') := by
  have hlow (P : K[X]) (hp : P.natDegree < Q.natDegree) : P.coeff Q.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt hp
  have hs : C (u + v) * Q - C (u' + v') * Q = A + B - (A' + B') := by
    linear_combination -h₁
  have hs' := congrArg (fun P : K[X] => P.coeff Q.natDegree) hs
  simp only [coeff_sub, coeff_add, coeff_C_mul, hQ.coeff_natDegree, mul_one,
    hlow A hA, hlow B hB, hlow A' hA', hlow B' hB', add_zero, sub_zero] at hs'
  have hsum := sub_eq_zero.mp hs'
  have he : A + B = A' + B' := by simpa only [hsum, add_right_inj] using h₁
  have hp : C (u * v) * Q - C (u' * v') * Q =
      C v * A + C u * B - E - (C v' * A' + C u' * B' - E') := by
    simp only [map_mul]
    have hS := congrArg (C : K →+* K[X]) hsum
    simp only [map_add] at hS
    linear_combination h₀ + Q * X * hS - X * he
  have hp' := congrArg (fun P : K[X] => P.coeff Q.natDegree) hp
  simp only [coeff_sub, coeff_add, coeff_C_mul, hQ.coeff_natDegree, mul_one,
    hlow A hA, hlow B hB, hlow E hE, hlow A' hA', hlow B' hB', hlow E' hE',
    mul_zero, add_zero, sub_zero] at hp'
  have hprod := sub_eq_zero.mp hp'
  refine ⟨?_, he, ?_⟩
  · have hh : (u - u') * (u - v') = 0 := by linear_combination u * hsum - hprod
    rcases mul_eq_zero.mp hh with hx | hx
    · have hx' := sub_eq_zero.mp hx
      exact Or.inl ⟨hx', by linear_combination hsum - hx'⟩
    · have hx' := sub_eq_zero.mp hx
      exact Or.inr ⟨hx', by linear_combination hsum - hx'⟩
  · rintro rfl rfl
    exact add_left_cancel h₀

/-- Embed the inherited labels and add the same physical shift to every
diagonal. Edge weights are embedded without any shift. -/
def mapShift {F L : Type*} [Field F] [Field L] (f : F →+* L) (s : L) :
    ContinuantPath F → ContinuantPath L
  | .last v => .last (f v + s)
  | .cons v d t => .cons (f v + s) (f d) (mapShift f s t)

private theorem shifted_minors {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (s : L) (p : ContinuantPath F) :
    ((mapShift f s p).minors.1.comp (X + C s) = p.minors.1.map f) ∧
    ((mapShift f s p).minors.2.comp (X + C s) = p.minors.2.map f) ∧
    ((mapShift f s p).rightMinors.1.comp (X + C s) = p.rightMinors.1.map f) ∧
    ((mapShift f s p).rightMinors.2.comp (X + C s) = p.rightMinors.2.map f) := by
  have hc (v : F) : (X + C s - C (f v + s) : L[X]) = X - C (f v) := by rw [map_add]; ring
  induction p with
  | last v => simp [mapShift, minors, rightMinors]
  | cons v d p ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [mapShift, minors, rightMinors, add_comp, mul_comp, sub_comp, X_comp, C_comp,
      h₁, h₂, h₃, h₄, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hc]
    trivial

/-- A homogeneous path with its interior diagonals shifted by twice the
reference cap, and its two endpoints by the reference cap once. -/
def atCommonCap {F L : Type*} [Field F] [Field L] (f : F →+* L)
    (a : L) (u v l r : F) (p : ContinuantPath F) :
    ContinuantPath L :=
  .cons (f u + a) (f l) ((mapShift f (2 * a) p).snoc (f r) (f v + a))

private theorem full_atCommonCap {F L : Type*} [Field F] [Field L] (f : F →+* L)
    (a : L) (u v l r : F) (p : ContinuantPath F) :
    let Q := p.minors.1
    let A := C l * p.minors.2
    let B := C r * p.rightMinors.1
    let E := C l * C r * p.rightMinors.2
    let H := (X - C v) * A + (X - C u) * B + E
    (atCommonCap f a u v l r p).minors.1.comp (X + C (2 * a)) =
      Q.map f * C (a ^ 2) + ((2 * X - C (u + v)) * Q + (A + B)).map f * C a +
        ((X - C u) * (X - C v) * Q + H).map f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := shifted_minors f (2 * a) p
  have hf := congrArg (fun P : L[X] => P.comp (X + C (2 * a)))
    (endpoint_expansion (mapShift f (2 * a) p) (f l) (f r) (f u + a) (f v + a)).1
  dsimp only
  change (atCommonCap f a u v l r p).minors.1.comp (X + C (2 * a)) = _
  change (atCommonCap f a u v l r p).minors.1.comp (X + C (2 * a)) = _ at hf
  rw [hf]
  simp only [add_comp, mul_comp, sub_comp, X_comp, C_comp, h₁, h₂, h₃, h₄]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    Polynomial.map_ofNat, map_ofNat, map_add, map_mul, map_pow]
  ring

/-- At one free reference cap, the actual shifted continuants determine the
common interior polynomial, the unordered endpoint offsets, and the full
boundary data in an aligned orientation. -/
theorem boundary_of_free_cap {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a : L} (ha : Transcendental F a)
    {u v u' v' l r l' r' : F} {p q : ContinuantPath F}
    (h : (atCommonCap (algebraMap F L) a u v l r p).minors.1 =
      (atCommonCap (algebraMap F L) a u' v' l' r' q).minors.1) :
    let A := C l * p.minors.2
    let B := C r * p.rightMinors.1
    let E := C l * C r * p.rightMinors.2
    let A' := C l' * q.minors.2
    let B' := C r' * q.rightMinors.1
    let E' := C l' * C r' * q.rightMinors.2
    p.minors.1 = q.minors.1 ∧
    ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧ A + B = A' + B' ∧
    (u = u' → v = v' →
      (X - C v) * A + (X - C u) * B + E =
        (X - C v) * A' + (X - C u) * B' + E') := by
  let f := algebraMap F L
  have h' := congrArg (fun P : L[X] => P.comp (X + C (2 * a))) h
  change (atCommonCap f a u v l r p).minors.1.comp (X + C (2 * a)) =
    (atCommonCap f a u' v' l' r' q).minors.1.comp (X + C (2 * a)) at h'
  rw [full_atCommonCap, full_atCommonCap] at h'
  obtain ⟨hQ, h₁, h₂⟩ := free_cap_coefficients ha h'
  obtain ⟨hm, _, hA, hB, hE⟩ := endpoint_expansion_degrees p l r
  obtain ⟨_, _, hA', hB', hE'⟩ := endpoint_expansion_degrees q l' r'
  rw [← hQ] at h₁ h₂ hA' hB' hE'
  exact ⟨hQ, endpoint_offsets_of_coefficients hm hA hB hE hA' hB' hE' h₁ h₂⟩

omit [Field K] [CharZero K] in
private theorem comp_add_C_injective {L : Type*} [Field L] (s : L) :
    Function.Injective (fun P : L[X] => P.comp (X + C s)) := by
  intro P Q h
  have hc := congrArg (fun R : L[X] => R.comp (X - C s)) h
  have he : ((X + C s : L[X]).comp (X - C s)) = X := by
    simp only [add_comp, X_comp, C_comp]
    ring
  simpa only [comp_assoc, he, comp_X] using hc

/-- The full interior and weighted right deletion give the inherited minor
after removing the first run, with the last cap retained. -/
theorem first_deleted_of_common_cap {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a : L} {u v l r l' r' : F} {p q : ContinuantPath F}
    (hQ : p.minors.1 = q.minors.1)
    (hB : C r * p.rightMinors.1 = C r' * q.rightMinors.1) :
    (atCommonCap (algebraMap F L) a u v l r p).minors.2 =
      (atCommonCap (algebraMap F L) a u v l' r' q).minors.2 := by
  let f := algebraMap F L
  apply comp_add_C_injective (2 * a)
  have ep := (endpoint_expansion (mapShift f (2 * a) p) (f l) (f r) (f u + a) (f v + a)).2.1
  have eq := (endpoint_expansion (mapShift f (2 * a) q) (f l') (f r') (f u + a) (f v + a)).2.1
  change ((cons (f u + a) (f l) ((mapShift f (2 * a) p).snoc (f r) (f v + a))).minors.2).comp _ =
    ((cons (f u + a) (f l') ((mapShift f (2 * a) q).snoc (f r') (f v + a))).minors.2).comp _
  rw [ep, eq]
  obtain ⟨hp₁, _, hp₃, _⟩ := shifted_minors f (2 * a) p
  obtain ⟨hq₁, _, hq₃, _⟩ := shifted_minors f (2 * a) q
  simp only [add_comp, mul_comp, sub_comp, X_comp, C_comp, hp₁, hp₃, hq₁, hq₃, hQ]
  have he := congrArg (Polynomial.map f) hB
  simpa only [Polynomial.map_mul, map_C, add_right_inj] using he

/-- With distinct aligned endpoint offsets the free-cap observation pays the
correctly oriented first-deleted minor. No product of the edge labels is input. -/
theorem minors_of_free_cap_distinct {F L : Type*} [Field F] [CharZero F]
    [Field L] [Algebra F L] {a : L} (ha : Transcendental F a)
    {u v l r l' r' : F} (huv : u ≠ v) {p q : ContinuantPath F}
    (h : (atCommonCap (algebraMap F L) a u v l r p).minors.1 =
      (atCommonCap (algebraMap F L) a u v l' r' q).minors.1) :
    (atCommonCap (algebraMap F L) a u v l r p).minors =
      (atCommonCap (algebraMap F L) a u v l' r' q).minors := by
  let f := algebraMap F L
  obtain ⟨hQ, _, hsum, hH⟩ := boundary_of_free_cap ha h
  obtain ⟨hqm, hqp, hA, hB, _⟩ := endpoint_expansion_degrees p l r
  obtain ⟨_, _, hA', hB', _⟩ := endpoint_expansion_degrees q l' r'
  have hp := (endpoint_expansion p l r u v).2.2
  have hq := (endpoint_expansion q l' r' u v).2.2
  rw [← hQ] at hA' hB' hq
  have hB₀ : C r * p.rightMinors.1 = C r' * q.rightMinors.1 := by
    rcases boundary_alternatives hqm hqp hA hB hA' hB' hsum (hH rfl rfl) hp hq with e | e | e
    · exact e.2.1
    · exact (huv e.1).elim
    · exact (huv e.1).elim
  exact Prod.ext h (first_deleted_of_common_cap hQ hB₀)

/-- For equal endpoint offsets the full observation fixes the double-end
deletion and the weighted end sum. The two weighted one-end minors are
either matched in order, exchanged, or have constant differences. -/
theorem equal_end_boundary_of_free_cap {F L : Type*} [Field F] [CharZero F]
    [Field L] [Algebra F L] {a : L} (ha : Transcendental F a)
    {u l r l' r' : F} {p q : ContinuantPath F}
    (h : (atCommonCap (algebraMap F L) a u u l r p).minors.1 =
      (atCommonCap (algebraMap F L) a u u l' r' q).minors.1) :
    let A := C l * p.minors.2
    let B := C r * p.rightMinors.1
    let E := C l * C r * p.rightMinors.2
    let A' := C l' * q.minors.2
    let B' := C r' * q.rightMinors.1
    let E' := C l' * C r' * q.rightMinors.2
    p.minors.1 = q.minors.1 ∧ A + B = A' + B' ∧ E = E' ∧
      ((A = A' ∧ B = B') ∨ (A = B' ∧ B = A') ∨
        ((B - A).natDegree = 0 ∧ (B' - A').natDegree = 0)) := by
  intro A B E A' B' E'
  obtain ⟨hQ, _, hsum, hH⟩ := boundary_of_free_cap ha h
  change A + B = A' + B' at hsum
  have hE : E = E' := by
    have hh := hH rfl rfl
    change (X - C u) * A + (X - C u) * B + E =
      (X - C u) * A' + (X - C u) * B' + E' at hh
    rwa [← mul_add, ← mul_add, hsum, add_right_inj] at hh
  obtain ⟨hm, hpos, hA, hB, _⟩ := endpoint_expansion_degrees p l r
  obtain ⟨_, _, hA', hB', _⟩ := endpoint_expansion_degrees q l' r'
  have hp := (endpoint_expansion p l r u u).2.2
  have hq := (endpoint_expansion q l' r' u u).2.2
  rw [← hQ] at hA' hB' hq
  refine ⟨hQ, hsum, hE, ?_⟩
  rcases boundary_alternatives hm hpos hA hB hA' hB' hsum (hH rfl rfl) hp hq with h | h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.2.1, h.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.2.1, h.2.2⟩)

end SkewAreaInduction.ContinuantPath
