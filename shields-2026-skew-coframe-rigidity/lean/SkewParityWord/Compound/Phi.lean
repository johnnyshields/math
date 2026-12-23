/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Compound/Phi.lean (hop-history model for the chronological departure colors)
import Mathlib
import SkewParityWord.Compound

/-!
# The derivation induced on the compound space

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`): a one-particle operator `X` acts on `W = ⋀^{N+1} R²` by the
derivation `D_X`, the exponential of which is the induced action of `exp X`, and the map
`X ↦ D_X` preserves brackets.

**Differs from the paper's route.**  The derivation is defined as the first-order part of the
compound matrix over the dual numbers, `cmp (1 + ε X) = 1 + ε phi X`.  Multiplicativity of
`cmp` then gives additivity, `R`-linearity and the bracket rule at once, and a doubling argument
gives the exponential.

Sorry-free.
-/

namespace SkewParityWord

variable {N : ℕ}

/-- Group commutator of two square-zero-like elements. -/
theorem comm_nil {M : Type*} [Ring M] (x y : M) (hx : x * x = 0) (hy : y * y = 0)
    (hxyx : x * y * x = 0) (hyxy : y * x * y = 0) :
    (1 + x) * (1 + y) * (1 + -x) * (1 + -y) = 1 + (x * y - y * x) := by
  have e : (1 + x) * (1 + y) * (1 + -x) * (1 + -y) =
      1 + (x * y - y * x) - x * y * x - x * x - y * y - x * y * y + y * x * y
        + x * y * x * y + x * x * y := by noncomm_ring
  have h1 : x * y * y = 0 := by rw [mul_assoc, hy, mul_zero]
  have h2 : x * y * x * y = 0 := by rw [hxyx, zero_mul]
  have h3 : x * x * y = 0 := by rw [hx, zero_mul]
  rw [e]; simp [hxyx, hx, hy, h1, hyxy]

/-- The group commutator of two scalar shears with nilpotent parameters. -/
theorem comm_expand {Q ι : Type*} [CommRing Q] [Fintype ι] [DecidableEq ι] (a b : Q)
    (ha : a * a = 0) (hb : b * b = 0) (A B : Matrix ι ι Q) :
    (1 + a • A) * (1 + b • B) * (1 + (-a) • A) * (1 + (-b) • B) =
      1 + (a * b) • (A * B - B * A) := by
  have hab : a * b * a = 0 := by rw [mul_right_comm, ha, zero_mul]
  have hba : b * a * b = 0 := by rw [mul_right_comm, hb, zero_mul]
  have h1 : (a • A) * (b • B) * (a • A) = 0 := by
    have : (a • A) * (b • B) * (a • A) = (a * b * a) • (A * B * A) := by
      simp [smul_smul, mul_assoc]
    rw [this, hab, zero_smul]
  have h2 : (b • B) * (a • A) * (b • B) = 0 := by
    have : (b • B) * (a • A) * (b • B) = (b * a * b) • (B * A * B) := by
      simp [smul_smul, mul_assoc]
    rw [this, hba, zero_smul]
  have := comm_nil (a • A) (b • B) (by rw [smul_mul_smul_comm, ha, zero_smul])
    (by rw [smul_mul_smul_comm, hb, zero_smul]) h1 h2
  rw [neg_smul, neg_smul]
  rw [this, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b a, ← smul_sub]

/-- The matrix `1 + ε X` over the dual numbers `R[ε]`. -/
noncomputable def epsOne {R : Type*} [CommRing R]
    (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (Fin (nSlots N)) (Fin (nSlots N)) (DualNumber R) :=
  1 + (DualNumber.eps : DualNumber R) • X.map (TrivSqZeroExt.inl : R → DualNumber R)

/-- The first-order part of the compound matrix: `cmp (1 + ε X) = 1 + ε phi X` over the dual
numbers.

**Differs from the paper's route.**  The derivation induced on the compound space is defined
through the dual numbers instead of through the action on `⋀^{N+1} R²`. -/
noncomputable def phi {R : Type*} [CommRing R]
    (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) : Matrix (St N) (St N) R :=
  Matrix.of fun S' S ↦ TrivSqZeroExt.snd (cmp (epsOne X) S' S)

/-- Modulo `ε` the matrix `1 + ε X` is the identity. -/
theorem epsOne_map_fst {R : Type*} [CommRing R]
    (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    (epsOne X).map (TrivSqZeroExt.fst : DualNumber R → R) = 1 := by
  ext i j
  simp [epsOne, Matrix.one_apply]
  split_ifs <;> simp

/-- Definition of `phi`: the compound matrix of `1 + ε X` is `1 + ε phi X`. -/
theorem cmp_one_add_eps {R : Type*} [CommRing R]
    (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp (epsOne X) =
      (1 + (DualNumber.eps : DualNumber R) • (phi X).map (TrivSqZeroExt.inl : R → DualNumber R) :
        Matrix (St N) (St N) (DualNumber R)) := by
  have h1 : (cmp (epsOne X)).map (TrivSqZeroExt.fst : DualNumber R → R) = 1 := by
    have := cmp_map (N := N) (TrivSqZeroExt.fstHom R R R).toRingHom (epsOne X)
    have e : (epsOne X).map (TrivSqZeroExt.fstHom R R R).toRingHom = 1 := epsOne_map_fst X
    rw [e, cmp_one] at this
    exact this.symm
  ext S' S
  · have := congrFun (congrFun h1 S') S
    simp [Matrix.one_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  · simp [phi, Matrix.one_apply]
    split_ifs <;> simp

/-- The algebra map `R[ε] → Q` sending `ε` to a square-zero element `ν`. -/
noncomputable def epsLift {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] (ν : Q)
    (hν : ν * ν = 0) : DualNumber R →ₐ[R] Q :=
  DualNumber.lift ⟨(Algebra.ofId R Q, ν), hν, fun _ ↦ Commute.all _ _⟩

theorem epsLift_inl {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] (ν : Q)
    (hν : ν * ν = 0) (r : R) : epsLift ν hν (TrivSqZeroExt.inl r) = algebraMap R Q r := by
  simp [epsLift]

theorem epsLift_eps {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] (ν : Q)
    (hν : ν * ν = 0) : epsLift ν hν (DualNumber.eps : DualNumber R) = ν := by
  simp [epsLift]

/-- For any algebra `Q` over `R` and any `ν ∈ Q` with `ν² = 0`, the compound matrix of
`1 + ν X` is `1 + ν phi X`. -/
theorem cmp_one_add_nil {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] (ν : Q)
    (hν : ν * ν = 0) (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp (N := N) (1 + ν • X.map (algebraMap R Q) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) Q) =
      (1 + ν • (phi X).map (algebraMap R Q) : Matrix (St N) (St N) Q) := by
  have h := cmp_map (N := N) (epsLift ν hν).toRingHom (epsOne X)
  rw [cmp_one_add_eps] at h
  have e1 : (epsOne X).map (epsLift ν hν).toRingHom =
      (1 + ν • X.map (algebraMap R Q) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) Q) := by
    ext i j
    simp [epsOne, Matrix.one_apply, epsLift_inl, epsLift_eps]
  rw [e1] at h
  rw [h]
  ext i j
  simp [Matrix.one_apply, epsLift_inl, epsLift_eps]

/-- `(1 + eA)(1 + eB) = 1 + e(A + B)` for `e² = 0`. -/
theorem one_add_smul_mul {Q ι : Type*} [CommRing Q] [Fintype ι] [DecidableEq ι] (e : Q)
    (he : e * e = 0) (A B : Matrix ι ι Q) :
    (1 + e • A) * (1 + e • B) = 1 + e • (A + B) := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, he, zero_smul,
    smul_add]
  abel

/-- The `ε`-part of `1 + ε A` determines `A`. -/
theorem eps_inj {R ι : Type*} [CommRing R] [DecidableEq ι] (A B : Matrix ι ι R)
    (h : (1 + (DualNumber.eps : DualNumber R) • A.map (TrivSqZeroExt.inl : R → DualNumber R) :
        Matrix ι ι (DualNumber R)) =
      1 + (DualNumber.eps : DualNumber R) • B.map (TrivSqZeroExt.inl : R → DualNumber R)) :
    A = B := by
  ext i j
  have := congrArg TrivSqZeroExt.snd (congr_fun (congr_fun h i) j)
  simpa using this

theorem map_inl_add {R ι κ : Type*} [CommRing R] (A B : Matrix ι κ R) :
    (A + B).map (TrivSqZeroExt.inl : R → DualNumber R) =
      A.map (TrivSqZeroExt.inl : R → DualNumber R) +
        B.map (TrivSqZeroExt.inl : R → DualNumber R) := by
  ext i j <;> simp

theorem phi_add {R : Type*} [CommRing R] (X Y : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    phi (X + Y) = phi X + phi Y := by
  have h : epsOne X * epsOne Y = epsOne (X + Y) := by
    unfold epsOne
    rw [one_add_smul_mul _ DualNumber.eps_mul_eps, map_inl_add]
  have h2 := congrArg cmp h
  rw [cmp_mul, cmp_one_add_eps, cmp_one_add_eps, cmp_one_add_eps,
    one_add_smul_mul _ DualNumber.eps_mul_eps] at h2
  apply eps_inj
  rw [map_inl_add]; exact h2.symm


theorem phi_smul {R : Type*} [CommRing R] (r : R)
    (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) : phi (r • X) = r • phi X := by
  have hν : (TrivSqZeroExt.inl r * DualNumber.eps : DualNumber R) *
      (TrivSqZeroExt.inl r * DualNumber.eps) = 0 := by
    rw [mul_mul_mul_comm, DualNumber.eps_mul_eps, mul_zero]
  have h := cmp_one_add_nil (N := N) (R := R) (Q := DualNumber R)
    (TrivSqZeroExt.inl r * DualNumber.eps) hν X
  have e : (1 + (TrivSqZeroExt.inl r * DualNumber.eps : DualNumber R) •
      X.map (algebraMap R (DualNumber R)) :
        Matrix (Fin (nSlots N)) (Fin (nSlots N)) (DualNumber R)) = epsOne (r • X) := by
    ext i j <;> simp [epsOne, Matrix.one_apply, TrivSqZeroExt.algebraMap_eq_inl']
  rw [e, cmp_one_add_eps] at h
  apply eps_inj
  rw [h]
  ext i j <;> simp [Matrix.one_apply, TrivSqZeroExt.algebraMap_eq_inl']


/-- Multiplication by `ε₁ ε₂` is injective on the image of `R` in `R[ε₁][ε₂]`. -/
theorem nu_mul_algebraMap_eq_zero {R : Type*} [CommRing R] (r : R)
    (h : (TrivSqZeroExt.inl (DualNumber.eps : DualNumber R) *
      (DualNumber.eps : DualNumber (DualNumber R))) *
        algebraMap R (DualNumber (DualNumber R)) r = 0) : r = 0 := by
  have := congrArg (fun x ↦ TrivSqZeroExt.snd (TrivSqZeroExt.snd x)) h
  simp [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_mul] at this
  exact this

/-- The map `X ↦ phi X` preserves brackets.

**Differs from the paper's route.**  Proved from multiplicativity of `cmp` over
`R[ε₁][ε₂]` and the group commutator, not from the commutator of derivations. -/
theorem phi_lie {R : Type*} [CommRing R] (X Y : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    phi (X * Y - Y * X) = phi X * phi Y - phi Y * phi X := by
  set e1 : DualNumber (DualNumber R) := TrivSqZeroExt.inl (DualNumber.eps : DualNumber R) with he1d
  set e2 : DualNumber (DualNumber R) := DualNumber.eps with he2d
  have he1 : e1 * e1 = 0 := by
    rw [he1d, ← TrivSqZeroExt.inlHom_apply (R := DualNumber R) (M := DualNumber R), ← map_mul,
      DualNumber.eps_mul_eps, map_zero]
  have he2 : e2 * e2 = 0 := DualNumber.eps_mul_eps
  have hn : (e1 * e2) * (e1 * e2) = 0 := by
    linear_combination (e2 * e2) * he1
  have hn1 : (-e1) * (-e1) = 0 := by linear_combination he1
  have hn2 : (-e2) * (-e2) = 0 := by linear_combination he2
  have A1 := cmp_one_add_nil (N := N) e1 he1 X
  have A2 := cmp_one_add_nil (N := N) e2 he2 Y
  have A3 := cmp_one_add_nil (N := N) (-e1) hn1 X
  have A4 := cmp_one_add_nil (N := N) (-e2) hn2 Y
  have A5 := cmp_one_add_nil (N := N) (e1 * e2) hn (X * Y - Y * X)
  have hc := comm_expand e1 e2 he1 he2 (X.map (algebraMap R (DualNumber (DualNumber R))))
    (Y.map (algebraMap R (DualNumber (DualNumber R))))
  have hc' := comm_expand e1 e2 he1 he2 ((phi X).map (algebraMap R (DualNumber (DualNumber R))))
    ((phi Y).map (algebraMap R (DualNumber (DualNumber R))))
  have h := congrArg (cmp (N := N)) hc
  rw [cmp_mul, cmp_mul, cmp_mul, A1, A2, A3, A4, hc'] at h
  have m1 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R),
      (A * B - B * A).map (algebraMap R (DualNumber (DualNumber R))) =
        A.map (algebraMap R (DualNumber (DualNumber R))) *
          B.map (algebraMap R (DualNumber (DualNumber R))) -
        B.map (algebraMap R (DualNumber (DualNumber R))) *
          A.map (algebraMap R (DualNumber (DualNumber R))) := by
    intro ι _ _ A B
    have := map_sub (algebraMap R (DualNumber (DualNumber R))).mapMatrix (A * B) (B * A)
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  rw [← m1 (phi X) (phi Y), ← m1 X Y, A5] at h
  have h2 := add_left_cancel h
  ext S' S
  have h3 := congr_fun (congr_fun h2 S') S
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h3
  have h4 := nu_mul_algebraMap_eq_zero (((phi X * phi Y - phi Y * phi X) S' S) -
    phi (X * Y - Y * X) S' S) (by rw [map_sub, mul_sub, sub_eq_zero]; exact h3)
  exact (sub_eq_zero.1 h4).symm


/-- The doubling recursion `Σ_k P_k P_{j-k} = 2^j P_j` determines `P_j = Φ^j / j!`. -/
theorem exp_coeffs {M : Type*} [Ring M] [Algebra ℚ M] (P : ℕ → M) (Φ : M)
    (h0 : P 0 = 1) (h1 : P 1 = Φ)
    (hrel : ∀ j, ∑ k ∈ Finset.range (j + 1), P k * P (j - k) = ((2 ^ j : ℕ) : ℚ) • P j)
    (j : ℕ) : (j.factorial : ℚ) • P j = Φ ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | m + 2, ih =>
      set j := m + 2 with hj
      have hr := hrel j
      rw [Finset.sum_range_succ', Finset.sum_range_succ] at hr
      -- middle terms
      have hmid : ∀ k ∈ Finset.range (m + 1),
          (j.factorial : ℚ) • (P (k + 1) * P (j - (k + 1))) =
            ((j.choose (k + 1) : ℕ) : ℚ) • Φ ^ j := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hk1 : k + 1 < j := by omega
        have hk2 : j - (k + 1) < j := by omega
        have e1 := ih (k + 1) hk1
        have e2 := ih (j - (k + 1)) hk2
        have hch := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ j by omega)
        have : (j.factorial : ℚ) = (j.choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) *
            ((j - (k + 1)).factorial : ℚ) := by
          rw [← hch]; push_cast; ring
        have key : ((k + 1).factorial : ℚ) • (((j - (k + 1)).factorial : ℚ) •
            (P (k + 1) * P (j - (k + 1)))) =
            (((k + 1).factorial : ℚ) • P (k + 1)) * (((j - (k + 1)).factorial : ℚ) •
              P (j - (k + 1))) := by
          rw [smul_mul_smul_comm, mul_smul]
        rw [this, mul_smul, mul_smul, key, e1, e2, ← pow_add]
        congr 2; omega
      have hsum : ∑ k ∈ Finset.range (m + 1), ((j.choose (k + 1) : ℕ) : ℚ) = 2 ^ j - 2 := by
        have h2 := Nat.sum_range_choose j
        rw [Finset.sum_range_succ', hj, Finset.sum_range_succ] at h2
        have h3 : ((∑ k ∈ Finset.range (m + 1), (m + 2).choose (k + 1)) + 1 + 1 : ℕ) =
            2 ^ (m + 2) := by
          rw [← h2]; simp [Nat.choose_self]
        have h4 : ((∑ k ∈ Finset.range (m + 1), (m + 2).choose (k + 1) : ℕ) : ℚ) =
            2 ^ (m + 2) - 2 := by
          have := congrArg (fun x : ℕ ↦ (x : ℚ)) h3
          push_cast at this ⊢
          linarith
        rw [hj]; push_cast at h4 ⊢; exact h4
      have e : j - (m + 1 + 1) = 0 := by omega
      have e' : m + 1 + 1 = j := by omega
      rw [e, e', h0, mul_one, one_mul, Nat.sub_zero] at hr
      have hr' := congrArg (fun x ↦ (j.factorial : ℚ) • x) hr
      simp only [smul_add, Finset.smul_sum] at hr'
      rw [Finset.sum_congr rfl hmid, ← Finset.sum_smul, hsum, smul_comm (j.factorial : ℚ)] at hr'
      have c0 : ((2 : ℚ) ^ j - 2) ≠ 0 := by
        have : (4 : ℚ) ≤ 2 ^ j := by
          calc (4 : ℚ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      apply smul_right_injective M c0
      simp only
      push_cast at hr'
      linear_combination (norm := module) (-1 : ℚ) • hr'


open Polynomial

section Exp

variable {R : Type*} [CommRing R]

/-- Coefficient `j` of every entry. -/
def coeffMat {ι κ : Type*} (j : ℕ) (A : Matrix ι κ R[X]) : Matrix ι κ R :=
  A.map fun p ↦ p.coeff j

theorem coeffMat_mul {ι : Type*} [Fintype ι] (j : ℕ) (A B : Matrix ι ι R[X]) :
    coeffMat j (A * B) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, coeffMat p.1 A * coeffMat p.2 B := by
  ext i k
  simp only [coeffMat, Matrix.map_apply, Matrix.mul_apply, Polynomial.coeff_mul, Matrix.sum_apply,
    finsetSum_coeff]
  rw [Finset.sum_comm]


/-- The polynomial shear `1 + t X`. -/
noncomputable def polyShear (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (Fin (nSlots N)) (Fin (nSlots N)) R[X] :=
  1 + (Polynomial.X : R[X]) • X.map Polynomial.C

theorem polyShear_sq (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (hX : X * X = 0) :
    polyShear X * polyShear X =
      (polyShear X).map (Polynomial.compRingHom (C 2 * Polynomial.X)) := by
  have hM : X.map (Polynomial.C : R →+* R[X]) * X.map Polynomial.C = 0 := by
    rw [← Matrix.map_mul, hX]; simp
  unfold polyShear
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, hM, smul_zero]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.one_apply]
  split_ifs <;> simp <;> rw [show (C 2 : R[X]) = 2 from map_ofNat C 2] <;> ring


/-- The compound matrix of the polynomial shear. -/
noncomputable def polyCmp (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (St N) (St N) R[X] :=
  cmp (polyShear X)

theorem polyCmp_sq (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (hX : X * X = 0) :
    polyCmp X * polyCmp X =
      (polyCmp X).map (Polynomial.compRingHom (C 2 * Polynomial.X)) := by
  unfold polyCmp
  rw [← cmp_mul, polyShear_sq X hX, cmp_map]

/-- Substituting `t ↦ 2 t` scales the `j`-th coefficient by `2^j`. -/
theorem coeffMat_map_comp [Algebra ℚ R] {ι κ : Type*} (j : ℕ) (A : Matrix ι κ R[X]) :
    coeffMat j (A.map (Polynomial.compRingHom (C 2 * Polynomial.X))) =
      ((2 ^ j : ℕ) : ℚ) • coeffMat j A := by
  ext i k
  simp only [coeffMat, Matrix.map_apply, Matrix.smul_apply]
  rw [Polynomial.coe_compRingHom_apply, Polynomial.comp_C_mul_X_coeff, Algebra.smul_def]
  have : (algebraMap ℚ R) 2 = 2 := map_ofNat _ 2
  simp [this, mul_comm]

theorem coeffMat_zero_polyCmp (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    coeffMat 0 (polyCmp X) = 1 := by
  have h := cmp_map (N := N) (Polynomial.constantCoeff : R[X] →+* R) (polyShear X)
  have e : (polyShear X).map (Polynomial.constantCoeff : R[X] →+* R) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp [polyShear, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, cmp_one] at h
  ext i j
  have := congr_fun (congr_fun h i) j
  simpa [coeffMat, polyCmp, Polynomial.constantCoeff_apply] using this.symm

/-- The `ε`-coefficient of the image of a polynomial under `t ↦ ε` is its linear coefficient. -/
theorem snd_aeval_eps (p : R[X]) :
    TrivSqZeroExt.snd (Polynomial.aeval (DualNumber.eps : DualNumber R) p) = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_mul]
    · have : (DualNumber.eps : DualNumber R) ^ (n + 2) = 0 := by
        rw [pow_add, DualNumber.eps_pow_two, mul_zero]
      simp [Polynomial.coeff_monomial, this]


theorem coeffMat_one_polyCmp (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    coeffMat 1 (polyCmp X) = phi X := by
  let ψ : R[X] →+* DualNumber R := (Polynomial.aeval (DualNumber.eps : DualNumber R)).toRingHom
  have h := cmp_map (N := N) ψ (polyShear X)
  have e : (polyShear X).map ψ = epsOne X := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [polyShear, epsOne, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    simp [ψ, TrivSqZeroExt.algebraMap_eq_inl']
    rw [mul_comm]
  rw [e] at h
  ext i j
  have := congrArg TrivSqZeroExt.snd (congr_fun (congr_fun h i) j)
  simpa [coeffMat, polyCmp, phi, ψ, snd_aeval_eps] using this.symm

/-- The entries of the compound matrix of `1 + t X` have degree at most `N + 1`. -/
theorem natDegree_polyCmp_le (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (S' S : St N) :
    (polyCmp X S' S).natDegree ≤ N + 1 := by
  change (cmp (polyShear X) S' S).natDegree ≤ N + 1
  have e : (polyShear X).submatrix (sortedSel S') (sortedSel S) =
      (Polynomial.X : R[X]) • ((X.submatrix (sortedSel S') (sortedSel S)).map Polynomial.C) +
        (((1 : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R).submatrix (sortedSel S')
          (sortedSel S)).map Polynomial.C) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [polyShear, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
    ring
  have := Polynomial.natDegree_det_X_add_C_le
    (X.submatrix (sortedSel S') (sortedSel S))
    ((1 : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R).submatrix (sortedSel S') (sortedSel S))
  simpa [polyCmp, cmp_apply, e] using this

/-- The compound matrix of `1 + X` is the sum of the coefficient matrices of `polyCmp X`. -/
theorem cmp_one_add_eq_sum_coeffMat (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp (N := N) (1 + X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) =
      ∑ j ∈ Finset.range (N + 2), coeffMat j (polyCmp X) := by
  have h := cmp_map (N := N) (Polynomial.evalRingHom (1 : R)) (polyShear X)
  have e : (polyShear X).map (Polynomial.evalRingHom (1 : R)) = 1 + X := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [polyShear, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e] at h
  rw [h]
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, coeffMat]
  change Polynomial.eval 1 (polyCmp X i j) = _
  rw [Polynomial.eval_eq_sum_range' (n := N + 2)
    (by have := natDegree_polyCmp_le X i j; omega)]
  simp


/-- The compound matrix of `1 + X` with `X² = 0` is the exponential of `phi X`
(a finite sum, since the compound matrix has polynomial entries).

**Differs from the paper's route.**  The exponential is obtained from the doubling identity
`cmp (1 + tX)² = cmp (1 + 2tX)` rather than from the action of `exp` on derivations. -/
theorem cmp_one_add_of_sq_zero [Algebra ℚ R] (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hX : X * X = 0) :
    ∃ K : ℕ, cmp (N := N) (1 + X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) =
      ∑ j ∈ Finset.range K, ((j.factorial : ℚ)⁻¹) • (phi X) ^ j := by
  refine ⟨N + 2, ?_⟩
  rw [cmp_one_add_eq_sum_coeffMat]
  have hrel : ∀ j, ∑ k ∈ Finset.range (j + 1),
      coeffMat k (polyCmp X) * coeffMat (j - k) (polyCmp X) =
        ((2 ^ j : ℕ) : ℚ) • coeffMat j (polyCmp X) := by
    intro j
    have h := coeffMat_mul j (polyCmp X) (polyCmp X)
    rw [polyCmp_sq X hX, coeffMat_map_comp] at h
    rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have key := exp_coeffs (fun j ↦ coeffMat j (polyCmp X)) (phi X) (coeffMat_zero_polyCmp X)
    (coeffMat_one_polyCmp X) hrel
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := key j
  rw [← hj, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j), one_smul]

end Exp

end SkewParityWord
