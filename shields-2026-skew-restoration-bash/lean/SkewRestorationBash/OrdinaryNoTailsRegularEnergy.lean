/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTails

/-!
# Constant coefficient of the original marked energy

Clear the same physical pole on both sides of the differentiated whole
identity. Its highest polynomial coefficient is exactly the regular
coefficient in the reciprocal monic; all moving terms are kept until
this coefficient is taken. The same operation applies to the original
mixed self trace, including its coherent homogeneous unit case.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial

section Coefficient

variable {L K : Type*} [Field L] [Field K]
variable {d : ℕ}
local notation "Mat" R => Matrix (Fin d) (Fin d) R

private theorem no_tail_quadratic_pay_constant (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) {a b c a' b' c' : L}
    (h : let f := e.comp (C : L →+* L[X])
         let u := (e (X - C α))⁻¹
         f a + u * f b + u ^ 2 * f c = f a' + u * f b' + u ^ 2 * f c') : a = a' := by
  let p : L[X] := X - C α
  let x := e p
  let f := e.comp (C : L →+* L[X])
  have hx : x ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  let P (a b c : L) : L[X] := p ^ 2 * C a + p * C b + C c
  have hclear (a b c : L) :
      e (P a b c) = x ^ 2 * (f a + x⁻¹ * f b + (x⁻¹) ^ 2 * f c) := by
    change e (p ^ 2 * C a + p * C b + C c) = _
    simp only [map_add, map_mul, map_pow, show e p = x from rfl]
    change x ^ 2 * f a + x * f b + f c = _
    field_simp [hx]
  have hEq : e (P a b c) = e (P a' b' c') := by
    rw [hclear a b c, hclear a' b' c']
    exact congrArg (fun y : K => x ^ 2 * y) h
  have hcoeff (a b c : L) : (P a b c).coeff 2 = a := by
    have hp : p.Monic := monic_X_sub_C α
    have hd : p.natDegree = 1 := natDegree_X_sub_C α
    have hd₁ : (p ^ 2).natDegree = 2 := by rw [natDegree_pow, hd]
    have hp₂ : (p ^ 2).coeff 2 = 1 := by
      calc
        _ = (p ^ 2).coeff (p ^ 2).natDegree := congrArg (fun k => (p ^ 2).coeff k) hd₁.symm
        _ = (p ^ 2).leadingCoeff := coeff_natDegree
        _ = 1 := (hp.pow 2).leadingCoeff
    have hp₁ : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd]; decide)
    change (p ^ 2 * C a + p * C b + C c).coeff 2 = a
    rw [coeff_add, coeff_add, coeff_mul_C, coeff_mul_C, hp₂, hp₁]
    simp
  have h := congrArg (fun Q : L[X] => Q.coeff 2) (he hEq)
  rwa [hcoeff, hcoeff] at h

private theorem no_tail_regular_matrix_constant (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) {A B C₀ A' B' C₀' : Mat L}
    (h : let f := e.comp (C : L →+* L[X])
         let u := (e (X - C α))⁻¹
         A.map f + u • B.map f + u ^ 2 • C₀.map f =
           A'.map f + u • B'.map f + u ^ 2 • C₀'.map f) : A = A' := by
  apply Matrix.ext
  intro i j
  apply no_tail_quadratic_pay_constant e he α
    (b := B i j) (c := C₀ i j) (b' := B' i j) (c' := C₀' i j)
  exact congrArg (fun Q : Mat K => Q i j) h

private theorem no_tail_regular_edge_expand {R : Type*} [CommRing R]
    (u : R) (T W V A B A' B' : Mat R) :
    pathEdge T (W + u • V) (A + u • A') (B + u • B') =
      pathEdge T W A B + u • (B' * T * A + B * T * A' + B' * W + B * V - V * A - W * A') +
        u ^ 2 • pathEdge T V A' B' := by
  simp only [pathEdge, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_sub, smul_smul, pow_two]
  abel

private theorem no_tail_regular_trace_expand {R : Type*} [CommRing R]
    (u : R) (T A B : Mat R) :
    tracePair T T (A + u • B) (A + u • B) =
      tracePair T T A A + u * (tracePair T T A B + tracePair T T B A) +
        u ^ 2 * tracePair T T B B := by
  simp only [tracePair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_smul]
  ring

/-- The low-field self trace maps to the same trace in the original field. -/
theorem no_tail_map_trace_pair (f : L →+* K) (T A B : Mat L) :
    tracePair (T.map f) (T.map f) (A.map f) (B.map f) = f (tracePair T T A B) := by
  simp only [tracePair, Matrix.trace, Matrix.diag_apply, map_sum,
    ← Matrix.map_mul, Matrix.map_apply]

/-- Mapping the low field retains the fixed shift and both moving edge terms. -/
theorem no_tail_map_path_edge (f : L →+* K) (T W A B : Mat L) :
    pathEdge (T.map f) (W.map f) (A.map f) (B.map f) = (pathEdge T W A B).map f := by
  change pathEdge (f.mapMatrix T) (f.mapMatrix W) (f.mapMatrix A) (f.mapMatrix B) =
    f.mapMatrix (pathEdge T W A B)
  simp only [pathEdge, map_add, map_sub, map_mul]

private theorem no_tail_regular_map_add (f : L →+* K) (A B : Mat L) :
    (A + B).map f = A.map f + B.map f := (f.mapMatrix).map_add A B

private theorem no_tail_regular_map_sub (f : L →+* K) (A B : Mat L) :
    (A - B).map f = A.map f - B.map f := (f.mapMatrix).map_sub A B

private theorem no_tail_regular_map_zero (f : L →+* K) :
    (0 : Mat L).map f = 0 := (f.mapMatrix).map_zero

/-- Equality of two complete paired Laurent edges forces equality of the
regular paired edges. The four original moving operators may be different. -/
theorem ordinary_no_tail_original_regular_edge (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (T : Mat L) (W V A Ap B Bp W' V' A' Ap' B' Bp' : Bool → Mat L)
    (h : let f := e.comp (C : L →+* L[X])
         let u := (e (X - C α))⁻¹
         let lift (P Q : Bool → Mat L) (σ : Bool) := (P σ).map f + u • (Q σ).map f
         pathEdge (T.map f) (lift W V false) (lift A Ap false) (lift B Bp false) +
           pathEdge (T.map f) (lift W V true) (lift A Ap true) (lift B Bp true) =
         pathEdge (T.map f) (lift W' V' false) (lift A' Ap' false) (lift B' Bp' false) +
           pathEdge (T.map f) (lift W' V' true) (lift A' Ap' true) (lift B' Bp' true)) :
    pathEdge T (W false) (A false) (B false) + pathEdge T (W true) (A true) (B true) =
      pathEdge T (W' false) (A' false) (B' false) + pathEdge T (W' true) (A' true) (B' true) := by
  let f := e.comp (C : L →+* L[X])
  let u := (e (X - C α))⁻¹
  let C₀ (W A B : Bool → Mat L) (σ : Bool) := pathEdge T (W σ) (A σ) (B σ)
  let C₁ (W V A Ap B Bp : Bool → Mat L) (σ : Bool) :=
    Bp σ * T * A σ + B σ * T * Ap σ + Bp σ * W σ + B σ * V σ - V σ * A σ - W σ * Ap σ
  have hc (W V A Ap B Bp : Bool → Mat L) (σ : Bool) :
      pathEdge (T.map f) ((W σ).map f + u • (V σ).map f)
          ((A σ).map f + u • (Ap σ).map f) ((B σ).map f + u • (Bp σ).map f) =
        (C₀ W A B σ).map f + u • (C₁ W V A Ap B Bp σ).map f + u ^ 2 • (C₀ V Ap Bp σ).map f := by
    rw [no_tail_regular_edge_expand]
    simp only [C₀, C₁, no_tail_map_path_edge, ← Matrix.map_mul,
      no_tail_regular_map_add, no_tail_regular_map_sub]
  dsimp only at h
  change pathEdge (T.map f) ((W false).map f + u • (V false).map f)
        ((A false).map f + u • (Ap false).map f) ((B false).map f + u • (Bp false).map f) +
      pathEdge (T.map f) ((W true).map f + u • (V true).map f)
        ((A true).map f + u • (Ap true).map f) ((B true).map f + u • (Bp true).map f) =
    pathEdge (T.map f) ((W' false).map f + u • (V' false).map f)
        ((A' false).map f + u • (Ap' false).map f) ((B' false).map f + u • (Bp' false).map f) +
      pathEdge (T.map f) ((W' true).map f + u • (V' true).map f)
        ((A' true).map f + u • (Ap' true).map f) ((B' true).map f + u • (Bp' true).map f) at h
  rw [hc W V A Ap B Bp false, hc W V A Ap B Bp true,
    hc W' V' A' Ap' B' Bp' false, hc W' V' A' Ap' B' Bp' true] at h
  apply no_tail_regular_matrix_constant e he α
    (B := C₁ W V A Ap B Bp false + C₁ W V A Ap B Bp true)
    (C₀ := C₀ V Ap Bp false + C₀ V Ap Bp true)
    (B' := C₁ W' V' A' Ap' B' Bp' false + C₁ W' V' A' Ap' B' Bp' true)
    (C₀' := C₀ V' Ap' Bp' false + C₀ V' Ap' Bp' true)
  dsimp only
  simp only [no_tail_regular_map_add, smul_add]
  convert h using 1 <;> abel

/-- Extract the constant regular part of the full original paired self trace. -/
theorem ordinary_no_tail_original_regular_self (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (T : Mat L) (A Ap B Bp : Bool → Mat L)
    (h : let f := e.comp (C : L →+* L[X])
         let u := (e (X - C α))⁻¹
         let ts (P Q : Bool → Mat L) (σ : Bool) :=
           let R := (P σ).map f + u • (Q σ).map f
           tracePair (T.map f) (T.map f) R R
         ts A Ap false + ts A Ap true = ts B Bp false + ts B Bp true) :
    tracePair T T (A false) (A false) + tracePair T T (A true) (A true) =
      tracePair T T (B false) (B false) + tracePair T T (B true) (B true) := by
  let f := e.comp (C : L →+* L[X])
  let u := (e (X - C α))⁻¹
  let self (P : Bool → Mat L) (σ : Bool) := tracePair T T (P σ) (P σ)
  let cross (P Q : Bool → Mat L) (σ : Bool) :=
    tracePair T T (P σ) (Q σ) + tracePair T T (Q σ) (P σ)
  have hh (P Q : Bool → Mat L) (σ : Bool) :
      let R := (P σ).map f + u • (Q σ).map f
      tracePair (T.map f) (T.map f) R R =
        f (self P σ) + u * f (cross P Q σ) + u ^ 2 * f (self Q σ) := by
    dsimp only
    rw [no_tail_regular_trace_expand]
    simp only [self, cross, no_tail_map_trace_pair, map_add]
  change _ at h
  dsimp only at h
  rw [hh A Ap false, hh A Ap true, hh B Bp false, hh B Bp true] at h
  apply no_tail_quadratic_pay_constant e he α
    (b := cross A Ap false + cross A Ap true) (c := self Ap false + self Ap true)
    (b' := cross B Bp false + cross B Bp true) (c' := self Bp false + self Bp true)
  dsimp only
  simp only [map_add, mul_add]
  convert h using 1 <;> ring

/-- The original paired low constant sums are compared only after the
physical pole is cleared. -/
theorem ordinary_no_tail_original_regular_node (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (A Ap B Bp : Bool → Mat L)
    (h : let f := e.comp (C : L →+* L[X])
         let u := (e (X - C α))⁻¹
         let R (P Q : Bool → Mat L) (σ : Bool) := (P σ).map f + u • (Q σ).map f
         R A Ap false + R A Ap true = R B Bp false + R B Bp true) :
    A false + A true = B false + B true := by
  apply no_tail_regular_matrix_constant e he α (B := Ap false + Ap true) (C₀ := 0)
    (B' := Bp false + Bp true) (C₀' := 0)
  dsimp only
  simp only [no_tail_regular_map_add, smul_add, no_tail_regular_map_zero, smul_zero, add_zero]
  dsimp only at h
  convert h using 1 <;> abel

end Coefficient

end SkewRestorationBash
