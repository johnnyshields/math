/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs
import SkewRibbonTensor.FirstColumn.BoxConvolution

/-!
# First-column prefix operators, setup, and polynomial evaluation

Formalizes `subsec:prefix` and `subsec:rigidity` of `shields-2026-skew-ribbon-tensor.tex`:
the prefix operators `opX`, `opD`, `prefixU`, `opPhi`, `opPsi`, `prefixDiff` (`eq:prefix-test`),
ring-homomorphism transport `map_prefixDiff`, the unified full/restricted hypothesis
`RestrictedPrefixHyp` (`lem:rigidity`), discrepancy spacing lemmas, and the degree-1/2/3
evaluation machinery in `MvPolynomial (Fin 2) ℚ`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset MvPolynomial

/-! ### Prefix operators and ring-homomorphism transport (`subsec:prefix`) -/

section PrefixOperators

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The unmasked prefix resolvent `X = (1 - y)⁻¹` as a lower-unitriangular matrix. -/
def opX (y : Trunc m R) : Matrix (Fin m) (Fin m) R :=
  invUnitri (1 - mulMat y)

/-- The masked prefix resolvent `𝒟_C = (I - C y)⁻¹ C` as a lower-triangular matrix. -/
def opD (y : Trunc m R) (C : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  invUnitri (1 - Matrix.diagonal C * mulMat y) * Matrix.diagonal C

/-- The first-column boundary series `U_P = 𝒟_P(1)`. -/
def prefixU (y : Trunc m R) (P : Fin m → R) : Trunc m R :=
  opD y P *ᵥ tOne

/-- The direct-side operator `Φ = 𝒟_B (X + 𝒟_A)`. -/
def opPhi (y : Trunc m R) (A B : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  opD y B * (opX y + opD y A)

/-- The reflected-side operator `Ψ = (X + 𝒟_B) 𝒟_A`. -/
def opPsi (y : Trunc m R) (A B : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  (opX y + opD y B) * opD y A

/-- The difference between the left and right sides of `eq:prefix-test`. -/
def prefixDiff (y : Trunc m R) (P Q Pb Qb A B : Fin m → R) : Trunc m R :=
  tMul (opPhi y A B *ᵥ prefixU y Q) (tInv (prefixU y Q) 1) -
    tMul (opPhi y A B *ᵥ prefixU y P) (tInv (prefixU y P) 1) -
    (tMul (opPsi y A B *ᵥ prefixU y Qb) (tInv (prefixU y Qb) 1) -
      tMul (opPsi y A B *ᵥ prefixU y Pb) (tInv (prefixU y Pb) 1))

theorem invUnitri_unique {M N : Matrix (Fin m) (Fin m) R}
    (hM : IsUnitri M) (hMN : M * N = 1) : N = invUnitri M := by
  calc N = 1 * N := (Matrix.one_mul N).symm
    _ = (invUnitri M * M) * N := by rw [invUnitri_mul hM]
    _ = invUnitri M * (M * N) := Matrix.mul_assoc _ _ _
    _ = invUnitri M * 1 := by rw [hMN]
    _ = invUnitri M := Matrix.mul_one _

theorem isUnitri_one_sub_mulMat {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) :
    IsUnitri (1 - mulMat y) := by
  refine ⟨isLowerTri_sub isLowerTri_one (isLowerTri_mulMat y), fun i => ?_⟩
  have hm : 0 < m := i.pos
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, mulMat_diag y i hm, hy0 hm, sub_zero]

theorem isUnitri_one_sub_diag_mulMat {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (C : Fin m → R) : IsUnitri (1 - Matrix.diagonal C * mulMat y) := by
  refine ⟨isLowerTri_sub isLowerTri_one
    (isLowerTri_mul (isLowerTri_diagonal C) (isLowerTri_mulMat y)), fun i => ?_⟩
  have hm : 0 < m := i.pos
  simp only [Matrix.sub_apply, Matrix.one_apply_eq]
  rw [mul_diag_of_isLowerTri (isLowerTri_diagonal C) (isLowerTri_mulMat y) i,
    Matrix.diagonal_apply_eq, mulMat_diag y i hm, hy0 hm, mul_zero, sub_zero]

theorem opX_eq_mulMat_tInv {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) :
    opX y = mulMat (tInv (tOne - y) 1) := by
  symm
  refine invUnitri_unique (isUnitri_one_sub_mulMat hy0) ?_
  have h1 : 1 - mulMat y = mulMat (tOne - y) := by rw [mulMat_sub, mulMat_one]
  rw [h1]
  refine mulMat_mul_tInv (tOne - y) 1 fun hm => ?_
  simp only [Pi.sub_apply, tOne, ite_true, hy0 hm, sub_zero, mul_one]

theorem opD_recurrence {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (C : Fin m → R) :
    (1 - Matrix.diagonal C * mulMat y) * opD y C = Matrix.diagonal C := by
  rw [opD, ← Matrix.mul_assoc, mul_invUnitri (isUnitri_one_sub_diag_mulMat hy0 C), Matrix.one_mul]

theorem prefixU_zero {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (P : Fin m → R) {hm : 0 < m} (hP0 : P ⟨0, hm⟩ = 1) :
    prefixU y P ⟨0, hm⟩ = 1 := by
  have hrec : prefixU y P =
      Matrix.diagonal P *ᵥ tOne + Matrix.diagonal P *ᵥ (mulMat y *ᵥ prefixU y P) := by
    have h1 := congrArg (· *ᵥ tOne) (opD_recurrence hy0 P)
    rw [← Matrix.mulVec_mulVec] at h1
    change (1 - Matrix.diagonal P * mulMat y) *ᵥ prefixU y P = Matrix.diagonal P *ᵥ tOne at h1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_iff_eq_add] at h1
    simpa only [add_comm] using h1
  rw [hrec]
  simp only [Pi.add_apply, Matrix.mulVec_diagonal, tOne, hP0, mulMat_mulVec, ite_true, one_mul,
    tMul_zero_apply hm, hy0 hm, zero_mul, add_zero]

/-- Interchanging the endpoints `(P, Q)` and `(Pb, Qb)` negates `prefixDiff` (`subsec:rigidity`). -/
theorem prefixDiff_swap (y : Trunc m R) (P Q Pb Qb A B : Fin m → R) :
    prefixDiff y Q P Qb Pb A B = -prefixDiff y P Q Pb Qb A B := by
  unfold prefixDiff; abel

end PrefixOperators

section RingHomTransport

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

private lemma map_tOne : (fun i : Fin m => φ (tOne i)) = tOne := by
  ext i; simp only [tOne]; split_ifs <;> simp

namespace PrefixTransport

lemma map_trunc_add (f g : Trunc m R) :
    (fun i => φ ((f + g) i)) = (fun i => φ (f i)) + (fun i => φ (g i)) :=
  map_add (φ.compLeft (Fin m)) f g

lemma map_mulVec (M : Matrix (Fin m) (Fin m) R) (v : Trunc m R) :
    (fun i => φ ((M *ᵥ v) i)) = M.map φ *ᵥ (fun i => φ (v i)) :=
  funext (RingHom.map_mulVec φ M v)

lemma map_mulMat (y : Trunc m R) : (mulMat y).map φ = mulMat (fun i => φ (y i)) := by
  ext i j; simp only [Matrix.map_apply, mulMat_apply]; split_ifs <;> simp

lemma map_tMul (f g : Trunc m R) :
    (fun i => φ (tMul f g i)) = tMul (fun i => φ (f i)) (fun i => φ (g i)) := by
  ext i; simp only [tMul, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp

lemma map_tInv {f : Trunc m R} (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) :
    (fun i => φ (tInv f 1 i)) = tInv (fun i => φ (f i)) 1 := by
  refine tInv_unique _ _ 1 (fun hm => by rw [hf0 hm, map_one, mul_one]) ?_
  rw [← map_tMul, tMul_tInv f 1 (fun hm => by rw [hf0 hm, mul_one]), map_tOne]

private lemma isUnitri_map {M : Matrix (Fin m) (Fin m) R} (hM : IsUnitri M) : IsUnitri (M.map φ) :=
  ⟨fun i j hij => by simp [hM.1 i j hij], fun i => by simp [hM.2 i]⟩

lemma map_invUnitri {M : Matrix (Fin m) (Fin m) R} (hM : IsUnitri M) :
    (invUnitri M).map φ = invUnitri (M.map φ) := by
  refine invUnitri_unique (isUnitri_map φ hM) ?_
  rw [← Matrix.map_mul, mul_invUnitri hM, Matrix.map_one (n := Fin m) φ (map_zero φ) (map_one φ)]

end PrefixTransport

/-- Coefficient-ring maps commute with the unmasked prefix operator. -/
theorem map_opX {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) :
    (opX y).map φ = opX (fun i => φ (y i)) := by
  rw [opX, PrefixTransport.map_invUnitri φ (isUnitri_one_sub_mulMat hy0),
    Matrix.map_sub φ (map_sub φ), Matrix.map_one (n := Fin m) φ (map_zero φ) (map_one φ),
    PrefixTransport.map_mulMat, opX]

/-- Coefficient-ring maps commute with the masked prefix operator. -/
theorem map_opD {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (C : Fin m → R) :
    (opD y C).map φ = opD (fun i => φ (y i)) (fun i => φ (C i)) := by
  rw [opD, Matrix.map_mul, PrefixTransport.map_invUnitri φ (isUnitri_one_sub_diag_mulMat hy0 C),
    Matrix.map_sub φ (map_sub φ), Matrix.map_one (n := Fin m) φ (map_zero φ) (map_one φ),
    Matrix.map_mul, Matrix.diagonal_map (f := φ) (d := C) (map_zero φ), PrefixTransport.map_mulMat,
    opD]

/-- The prefix boundary series is preserved by coefficient-ring maps. -/
theorem map_prefixU {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (P : Fin m → R) :
    (fun i => φ (prefixU y P i)) = prefixU (fun i => φ (y i)) (fun i => φ (P i)) := by
  rw [prefixU, PrefixTransport.map_mulVec, map_opD φ hy0, map_tOne, prefixU]

theorem map_prefixDiff {y : Trunc m R} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    {P Q Pb Qb A B : Fin m → R}
    (hP0 : ∀ hm : 0 < m, P ⟨0, hm⟩ = 1) (hQ0 : ∀ hm : 0 < m, Q ⟨0, hm⟩ = 1)
    (hPb0 : ∀ hm : 0 < m, Pb ⟨0, hm⟩ = 1) (hQb0 : ∀ hm : 0 < m, Qb ⟨0, hm⟩ = 1) :
    (fun i => φ (prefixDiff y P Q Pb Qb A B i)) =
      prefixDiff (fun i => φ (y i)) (fun i => φ (P i)) (fun i => φ (Q i))
        (fun i => φ (Pb i)) (fun i => φ (Qb i)) (fun i => φ (A i)) (fun i => φ (B i)) := by
  have hPhi : (opPhi y A B).map φ = opPhi (fun i => φ (y i))
      (fun i => φ (A i)) (fun i => φ (B i)) := by
    rw [opPhi, Matrix.map_mul, Matrix.map_add φ (map_add φ), map_opD φ hy0, map_opX φ hy0,
      map_opD φ hy0, opPhi]
  have hPsi : (opPsi y A B).map φ = opPsi (fun i => φ (y i))
      (fun i => φ (A i)) (fun i => φ (B i)) := by
    rw [opPsi, Matrix.map_mul, Matrix.map_add φ (map_add φ), map_opX φ hy0, map_opD φ hy0,
      map_opD φ hy0, opPsi]
  ext r
  simp only [prefixDiff, Pi.sub_apply, map_sub]
  have hterm : ∀ (M : Matrix (Fin m) (Fin m) R) (M' : Matrix (Fin m) (Fin m) S)
      (C : Fin m → R) (hC0 : ∀ hm : 0 < m, C ⟨0, hm⟩ = 1), M.map φ = M' →
      φ (tMul (M *ᵥ prefixU y C) (tInv (prefixU y C) 1) r) =
        tMul (M' *ᵥ prefixU (fun i => φ (y i)) (fun i => φ (C i)))
          (tInv (prefixU (fun i => φ (y i)) (fun i => φ (C i))) 1) r := by
    intro M M' C hC0 hM
    have hU0 : ∀ hm : 0 < m, prefixU y C ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 C (hC0 hm)
    have h1 := congrFun (PrefixTransport.map_tMul φ (M *ᵥ prefixU y C) (tInv (prefixU y C) 1)) r
    rw [h1, PrefixTransport.map_mulVec, hM, PrefixTransport.map_tInv φ hU0, map_prefixU φ hy0]
  rw [hterm _ _ Q hQ0 hPhi, hterm _ _ P hP0 hPhi, hterm _ _ Qb hQb0 hPsi, hterm _ _ Pb hPb0 hPsi]

end RingHomTransport

/-! ### Binary masks, switches, discrepancies, and `RestrictedPrefixHyp` (`subsec:rigidity`) -/

section Setup

/-- A mask `C : Fin m → ℤ` is binary if every entry is `0` or `1`. -/
def IsBinaryMask {m : ℕ} (C : Fin m → ℤ) : Prop :=
  ∀ i : Fin m, C i = 0 ∨ C i = 1

/-- A mask `C : Fin m → ℤ` has cyclic period `p`. -/
def HasCyclicPeriod (m : ℕ) (C : Fin m → ℤ) (p : ℕ) : Prop :=
  ∀ (hm : 0 < m) (i : Fin m), C ⟨(i.val + p) % m, Nat.mod_lt _ hm⟩ = C i

/-- Switch contrast `σ_i = Q_i - P_i`, extended by `0` outside `< m`. -/
def sigma {m : ℕ} (P Q : Fin m → ℤ) (i : ℕ) : ℤ :=
  if h : i < m then Q ⟨i, h⟩ - P ⟨i, h⟩ else 0

/-- Discrepancy contrast `τ_i = Pb_i - P_i`, extended by `0` outside `< m`. -/
def tau {m : ℕ} (P Pb : Fin m → ℤ) (i : ℕ) : ℤ :=
  if h : i < m then Pb ⟨i, h⟩ - P ⟨i, h⟩ else 0

/-- Switch set `S = {i ∈ (0, m) : σ_i ≠ 0}`. -/
def switchSet {m : ℕ} (P Q : Fin m → ℤ) : Finset ℕ :=
  (Finset.Ioo 0 m).filter fun i => sigma P Q i ≠ 0

/-- Discrepancy set `{i ∈ (0, m) : τ_i ≠ 0}`. -/
def discSet {m : ℕ} (P Pb : Fin m → ℤ) : Finset ℕ :=
  (Finset.Ioo 0 m).filter fun i => tau P Pb i ≠ 0

/-- Switch gcd `g = gcd(m, S)`. -/
def switchGcd (m : ℕ) (P Q : Fin m → ℤ) : ℕ :=
  Nat.gcd m ((switchSet P Q).gcd id)

/-- Grid variable series `∑_{1 ≤ i < m} y_i t^i` in `Trunc m GridRing`. -/
noncomputable def gridSeries (m : ℕ) : Trunc m GridRing :=
  fun i => if i.val = 0 then 0 else MvPolynomial.X i.val

/-- Integer-valued mask embedded into `GridRing`. -/
noncomputable def intMask {m : ℕ} (C : Fin m → ℤ) : Fin m → GridRing :=
  fun i => (C i : GridRing)

/-- The two modes (full or restricted after shortening) of `lem:rigidity`. -/
inductive PrefixMode (m : ℕ) (P Q Pb Qb A B : Fin m → ℤ) : Prop
  | full
      (hPb_rev : ∀ i : Fin m, ∀ _hi0 : 0 < i.val, Pb i = Q ⟨m - i.val, by omega⟩)
      (hQb_rev : ∀ i : Fin m, ∀ _hi0 : 0 < i.val, Qb i = P ⟨m - i.val, by omega⟩)
      (h_signed : ∀ x y : ZMod m,
        let σz : ZMod m → ℤ := fun t => sigma P Q t.val
        let τz : ZMod m → ℤ := fun t => tau P Pb t.val
        σz x * τz y ≠ 0 → σz x * τz y = σz x * τz (x + y) + σz (x + y) * τz y)
      (h_bstar : ∀ _hne : (discSet P Pb).Nonempty, ∀ s ∈ switchSet P Q,
        (∀ i ∈ switchSet P Q, s ≤ i) →
        switchGcd m P Q ∣ Nat.gcd m ((discSet P Pb).gcd id) ∧
          switchGcd m P Q < Nat.gcd m ((discSet P Pb).gcd id) ∧
          2 * s < Nat.gcd m ((discSet P Pb).gcd id))
      (h_deg3 : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 3 →
        (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
          (intMask A) (intMask B) r).coeff μ = 0)
  | restricted (h : ℕ) (hh_pos : 0 < h) (hh_dvd : h ∣ m)
      (hPb_eq : Pb = P) (hQb_eq : Qb = Q)
      (h_grid : ∀ i : Fin m, h ∣ i.val → P i = Q i)
      (h_off : ∀ i : Fin m, ∀ _hi0 : 0 < i.val, ¬ h ∣ i.val →
        Q i = P ⟨m - i.val, by omega⟩)
      (hA_per : ∀ (hm : 0 < m) (i : Fin m), A ⟨(i.val + h) % m, Nat.mod_lt _ hm⟩ = A i)
      (hB_per : ∀ (hm : 0 < m) (i : Fin m), B ⟨(i.val + h) % m, Nat.mod_lt _ hm⟩ = B i)
      (h_deg3 : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 3 →
        (∀ k ∈ μ.support, ¬ h ∣ k) →
        (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
          (intMask A) (intMask B) r).coeff μ = 0)

/-- Unified hypothesis for `lem:rigidity`, `lem:six-slots`, and `lem:switch-period`. -/
structure RestrictedPrefixHyp (m : ℕ) (P Q Pb Qb A B : Fin m → ℤ) : Prop where
  hm : 0 < m
  hP : IsBinaryMask P
  hQ : IsBinaryMask Q
  hPb : IsBinaryMask Pb
  hQb : IsBinaryMask Qb
  hA : IsBinaryMask A
  hB : IsBinaryMask B
  hP0 : P ⟨0, hm⟩ = 1
  hQ0 : Q ⟨0, hm⟩ = 1
  hPb0 : Pb ⟨0, hm⟩ = 1
  hQb0 : Qb ⟨0, hm⟩ = 1
  hpair : ∀ i : Fin m, Q i - P i = Qb i - Pb i
  hS_ne : (switchSet P Q).Nonempty
  mode : PrefixMode m P Q Pb Qb A B
  h_deg1 : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 1 →
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
      (intMask A) (intMask B) r).coeff μ = 0
  h_deg2 : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 2 →
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
      (intMask A) (intMask B) r).coeff μ = 0

lemma zmod_neg_val_of_lt {m i : ℕ} (hi0 : 0 < i) (him : i < m) :
    (-(i : ZMod m)).val = m - i := by
  have hm : 0 < m := hi0.trans him
  have : NeZero m := ⟨hm.ne'⟩
  have hval : (i : ZMod m).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt him]
  have hne : (i : ZMod m) ≠ 0 := fun h => by
    have h0 := congrArg ZMod.val h; rw [hval, ZMod.val_zero] at h0; omega
  rw [ZMod.neg_val, hval, ite_eq_right hne]

lemma sigma_of_lt {m : ℕ} {P Q : Fin m → ℤ} {i : ℕ} (hi : i < m) :
    sigma P Q i = Q ⟨i, hi⟩ - P ⟨i, hi⟩ := dite_eq_left hi

lemma tau_of_lt {m : ℕ} {P Pb : Fin m → ℤ} {i : ℕ} (hi : i < m) :
    tau P Pb i = Pb ⟨i, hi⟩ - P ⟨i, hi⟩ := dite_eq_left hi

lemma sigma_zero {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B) :
    sigma P Q 0 = 0 := by rw [sigma_of_lt H.hm, H.hP0, H.hQ0, sub_self]
lemma tau_zero {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B) :
    tau P Pb 0 = 0 := by rw [tau_of_lt H.hm, H.hP0, H.hPb0, sub_self]

lemma sigma_vals {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (i : ℕ) : sigma P Q i = -1 ∨ sigma P Q i = 0 ∨ sigma P Q i = 1 := by
  by_cases hi : i < m
  · rw [sigma_of_lt hi]
    rcases H.hP ⟨i, hi⟩ with hP | hP <;> rcases H.hQ ⟨i, hi⟩ with hQ | hQ <;> omega
  · simp [sigma, hi]

lemma tau_vals {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (i : ℕ) : tau P Pb i = -1 ∨ tau P Pb i = 0 ∨ tau P Pb i = 1 := by
  by_cases hi : i < m
  · rw [tau_of_lt hi]
    rcases H.hP ⟨i, hi⟩ with hP | hP <;> rcases H.hPb ⟨i, hi⟩ with hPb | hPb <;> omega
  · simp [tau, hi]

lemma tau_eq_Qb_sub_Q {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (i : Fin m) : tau P Pb i.val = Qb i - Q i := by
  rw [tau_of_lt i.isLt]; simp only [Fin.eta]; have hp := H.hpair i; omega

lemma sigma_disjoint_tau {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (i : ℕ) : sigma P Q i = 0 ∨ tau P Pb i = 0 := by
  by_cases hi : i < m
  · rw [sigma_of_lt hi, tau_of_lt hi]
    have hp := H.hpair ⟨i, hi⟩
    rcases H.hP ⟨i, hi⟩ with h1 | h1 <;> rcases H.hQ ⟨i, hi⟩ with h2 | h2 <;>
      rcases H.hPb ⟨i, hi⟩ with h3 | h3 <;> rcases H.hQb ⟨i, hi⟩ with h4 | h4 <;> omega
  · left; simp [sigma, hi]

lemma sigma_rev {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) : sigma P Q (m - i) = -sigma P Q i := by
  rw [sigma_of_lt (by omega : m - i < m), sigma_of_lt him]
  rcases H.mode with ⟨hPb, hQb, _, _, _⟩ | ⟨h, hh0, hhd, _, _, hgrid, hoff, _, _, _⟩
  · rw [← hPb ⟨i, him⟩ hi0, ← hQb ⟨i, him⟩ hi0]; have hp := H.hpair ⟨i, him⟩; omega
  · by_cases hd : h ∣ i
    · have hd' : h ∣ m - i := Nat.dvd_sub hhd hd
      rw [hgrid ⟨m - i, by omega⟩ hd', hgrid ⟨i, him⟩ hd]; omega
    · have hd' : ¬ h ∣ m - i := fun hdv => hd (by
        have := Nat.dvd_sub hhd hdv; rwa [Nat.sub_sub_self him.le] at this)
      have h1 := hoff ⟨i, him⟩ hi0 hd
      have h2 := hoff ⟨m - i, by omega⟩ (Nat.sub_pos_of_lt him) hd'
      have heq : (⟨m - (m - i), by omega⟩ : Fin m) = ⟨i, him⟩ := Fin.ext (by dsimp only; omega)
      dsimp only at h2; rw [heq] at h2; rw [h1, h2]; ring

lemma tau_rev {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) : tau P Pb (m - i) = -tau P Pb i := by
  rw [tau_of_lt (by omega : m - i < m), tau_of_lt him]
  rcases H.mode with ⟨hPb, hQb, _, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · have hPb1 := hPb ⟨i, him⟩ hi0
    have hPb2 := hPb ⟨m - i, by omega⟩ (Nat.sub_pos_of_lt him)
    have hQb2 := hQb ⟨m - i, by omega⟩ (Nat.sub_pos_of_lt him)
    have heq : (⟨m - (m - i), by omega⟩ : Fin m) = ⟨i, him⟩ := Fin.ext (by dsimp only; omega)
    dsimp only at hPb1 hPb2 hQb2; rw [heq] at hPb2 hQb2
    have hp := H.hpair ⟨m - i, by omega⟩
    rw [hPb2, hQb2] at hp; rw [hPb1, hPb2]; omega
  · simp [hPbe]

lemma mem_switchSet_iff {m : ℕ} {P Q : Fin m → ℤ} {i : ℕ} :
    i ∈ switchSet P Q ↔ 0 < i ∧ i < m ∧ sigma P Q i ≠ 0 := by simp [switchSet, and_assoc]
lemma mem_discSet_iff {m : ℕ} {P Pb : Fin m → ℤ} {i : ℕ} :
    i ∈ discSet P Pb ↔ 0 < i ∧ i < m ∧ tau P Pb i ≠ 0 := by simp [discSet, and_assoc]
lemma m_sub_mem_switchSet {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {i : ℕ} (hi : i ∈ switchSet P Q) :
    m - i ∈ switchSet P Q := by
  rw [mem_switchSet_iff] at hi ⊢
  exact ⟨by omega, by omega, by rw [sigma_rev H hi.1 hi.2.1]; omega⟩
/-- Smallest switch `s = min S`. -/
def minSwitch {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : ℕ := (switchSet P Q).min' H.hS_ne
lemma minSwitch_mem {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : minSwitch H ∈ switchSet P Q :=
  Finset.min'_mem _ H.hS_ne
lemma minSwitch_le {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {i : ℕ} (hi : i ∈ switchSet P Q) :
    minSwitch H ≤ i := Finset.min'_le _ _ hi
lemma minSwitch_pos {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : 0 < minSwitch H :=
  (mem_switchSet_iff.mp (minSwitch_mem H)).1
lemma two_mul_minSwitch_lt_m {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : 2 * minSwitch H < m := by
  have hm := mem_switchSet_iff.mp (minSwitch_mem H)
  have hle := minSwitch_le H (m_sub_mem_switchSet H (minSwitch_mem H))
  have hne : minSwitch H ≠ m - minSwitch H := fun heq => by
    have h1 := sigma_rev H hm.1 hm.2.1; rw [← heq] at h1; exact hm.2.2 (by omega)
  omega
lemma three_le_m {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : 3 ≤ m := by
  have := minSwitch_pos H; have := two_mul_minSwitch_lt_m H; omega
lemma g_dvd_m {m : ℕ} (P Q : Fin m → ℤ) : switchGcd m P Q ∣ m := Nat.gcd_dvd_left _ _
lemma g_dvd_mem_switchSet {m : ℕ} {P Q : Fin m → ℤ} {i : ℕ} (hi : i ∈ switchSet P Q) :
    switchGcd m P Q ∣ i := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hi)
lemma g_pos {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ} (H : RestrictedPrefixHyp m P Q Pb Qb A B) :
    0 < switchGcd m P Q := Nat.gcd_pos_of_pos_left _ H.hm
lemma g_le_minSwitch {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : switchGcd m P Q ≤ minSwitch H :=
  Nat.le_of_dvd (minSwitch_pos H) (g_dvd_mem_switchSet (minSwitch_mem H))

lemma tau_eq_zero_of_not_g_dvd {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {i : ℕ} (hi0 : 0 < i) (him : i < m)
    (hnd : ¬ switchGcd m P Q ∣ i) : tau P Pb i = 0 := by
  by_contra hne
  have hmem : i ∈ discSet P Pb := mem_discSet_iff.mpr ⟨hi0, him, hne⟩
  rcases H.mode with ⟨_, _, _, hbstar, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · have hb := hbstar ⟨i, hmem⟩ (minSwitch H) (minSwitch_mem H) (fun _ hj => minSwitch_le H hj)
    exact hnd (dvd_trans hb.1 (dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem)))
  · have h0 : tau P Pb i = 0 := by rw [tau_of_lt him, hPbe, sub_self]
    exact hne h0

lemma disc_bounds {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {k : ℕ} (hk0 : 0 < k) (hkm : k < m)
    (htau : tau P Pb k ≠ 0) : 2 * minSwitch H < k ∧ k < m - 2 * minSwitch H := by
  have hmem : k ∈ discSet P Pb := mem_discSet_iff.mpr ⟨hk0, hkm, htau⟩
  rcases H.mode with ⟨_, _, _, hbstar, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · obtain ⟨_, _, h2s⟩ := hbstar ⟨k, hmem⟩ (minSwitch H) (minSwitch_mem H)
      (fun _ hj => minSwitch_le H hj)
    set bstar := Nat.gcd m ((discSet P Pb).gcd id)
    have hbk : bstar ∣ k := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem)
    have h1 : bstar ≤ k := Nat.le_of_dvd hk0 hbk
    have h2 : bstar ≤ m - k := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_left _ _) hbk)
    omega
  · have h0 : tau P Pb k = 0 := by rw [tau_of_lt hkm, hPbe, sub_self]
    exact absurd h0 htau

lemma disc_triple_unique {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {j : ℕ}
    (hj0 : 0 < j) (hlm : j + 2 * minSwitch H < m) :
    (tau P Pb (j + minSwitch H) ≠ 0 → tau P Pb j = 0 ∧ tau P Pb (j + 2 * minSwitch H) = 0) ∧
    (tau P Pb j ≠ 0 → tau P Pb (j + minSwitch H) = 0 ∧ tau P Pb (j + 2 * minSwitch H) = 0) := by
  set s := minSwitch H
  have hs0 : 0 < s := minSwitch_pos H
  have hsub : ∀ {a b : ℕ}, 0 < a → b < m → a < b → b - a ≤ 2 * s →
      tau P Pb a ≠ 0 → tau P Pb b ≠ 0 → False := by
    intro a b ha0 hbm hab hle hta htb
    have hmem : a ∈ discSet P Pb := mem_discSet_iff.mpr ⟨ha0, by omega, hta⟩
    have hmem' : b ∈ discSet P Pb := mem_discSet_iff.mpr ⟨by omega, hbm, htb⟩
    rcases H.mode with ⟨_, _, _, hbstar, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
    · obtain ⟨_, _, h2s⟩ := hbstar ⟨a, hmem⟩ s (minSwitch_mem H) (fun _ hx => minSwitch_le H hx)
      set bstar := Nat.gcd m ((discSet P Pb).gcd id)
      have hba : bstar ∣ a := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem)
      have hbb : bstar ∣ b := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem')
      have hle' : bstar ≤ b - a := Nat.le_of_dvd (by omega) (Nat.dvd_sub hbb hba)
      omega
    · have h0 : tau P Pb a = 0 := by
        rw [tau_of_lt (by omega : a < m), congrFun hPbe ⟨a, by omega⟩, sub_self]
      exact hta h0
  refine ⟨fun htk => ⟨?_, ?_⟩, fun htj => ⟨?_, ?_⟩⟩
  · by_contra htj; exact hsub hj0 (by omega) (by omega) (by omega) htj htk
  · by_contra htl; exact hsub (by omega) hlm (by omega) (by omega) htk htl
  · by_contra htk; exact hsub hj0 (by omega) (by omega) (by omega) htj htk
  · by_contra htl; exact hsub hj0 hlm (by omega) (by omega) htj htl

lemma disc_neighbors {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (hσs : sigma P Q (minSwitch H) = 1)
    {j : ℕ} (hj0 : 0 < j) (hlm : j + 2 * minSwitch H < m)
    (htk : tau P Pb (j + minSwitch H) ≠ 0) :
    tau P Pb j = 0 ∧ tau P Pb (j + 2 * minSwitch H) = 0 ∧
      sigma P Q j = -1 ∧ sigma P Q (j + minSwitch H) = 0 ∧
      sigma P Q (j + 2 * minSwitch H) = 1 := by
  set s := minSwitch H
  have hs0 : 0 < s := minSwitch_pos H
  have hs_lt : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  obtain ⟨htj, htl⟩ := (disc_triple_unique H hj0 hlm).1 htk
  have hσk : sigma P Q (j + s) = 0 := by
    rcases sigma_disjoint_tau H (j + s) with h | h
    · exact h
    · exact absurd h htk
  refine ⟨htj, htl, ?_, hσk, ?_⟩
  · rcases H.mode with ⟨_, _, hsigned, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
    · have : NeZero m := ⟨H.hm.ne'⟩
      have h1 := hsigned (-(s : ZMod m)) ((j + s : ℕ) : ZMod m) (by
        dsimp only
        rw [zmod_neg_val_of_lt hs0 hs_lt, ZMod.val_natCast,
          Nat.mod_eq_of_lt (show j + s < m by omega), sigma_rev H hs0 hs_lt, hσs]
        exact mul_ne_zero (by decide) htk)
      dsimp only at h1
      rw [zmod_neg_val_of_lt hs0 hs_lt, show -(s : ZMod m) + ((j + s : ℕ) : ZMod m) =
          (j : ZMod m) by push_cast; ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), sigma_rev H hs0 hs_lt, hσs, htj, mul_zero, zero_add] at h1
      have hmul : (-1 - sigma P Q j) * tau P Pb (j + s) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hmul with h | h <;> [omega; exact absurd h htk]
    · exact absurd (by rw [tau_of_lt (by omega : j + s < m), congrFun hPbe _, sub_self]) htk
  · rcases H.mode with ⟨_, _, hsigned, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
    · have : NeZero m := ⟨H.hm.ne'⟩
      have h1 := hsigned (s : ZMod m) ((j + s : ℕ) : ZMod m) (by
        dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt, ZMod.val_natCast,
          Nat.mod_eq_of_lt (show j + s < m by omega), hσs]
        exact mul_ne_zero (by decide) htk)
      dsimp only at h1
      rw [show (s : ZMod m) + ((j + s : ℕ) : ZMod m) = ((j + 2 * s : ℕ) : ZMod m) by
          push_cast; ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt hlm, hσs, htl,
        mul_zero, zero_add] at h1
      have hmul : (1 - sigma P Q (j + 2 * s)) * tau P Pb (j + s) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hmul with h | h <;> [omega; exact absurd h htk]
    · exact absurd (by rw [tau_of_lt (by omega : j + s < m), congrFun hPbe _, sub_self]) htk

/-- Swapping `P ↔ Q` and `Pb ↔ Qb` preserves `RestrictedPrefixHyp` and negates `σ`. -/
lemma RestrictedPrefixHyp.swap {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : RestrictedPrefixHyp m Q P Qb Pb A B := by
  have hS_eq : switchSet Q P = switchSet P Q := by
    ext i; simp only [mem_switchSet_iff, sigma]; split_ifs <;> omega
  have hD_eq : discSet Q Qb = discSet P Pb := by
    ext i; simp only [mem_discSet_iff]
    constructor <;> rintro ⟨hi0, him, hne⟩ <;> refine ⟨hi0, him, ?_⟩
    · have h := H.hpair ⟨i, him⟩; rw [tau_of_lt him] at hne ⊢; omega
    · have h := H.hpair ⟨i, him⟩; rw [tau_of_lt him] at hne ⊢; omega
  have hg_eq : switchGcd m Q P = switchGcd m P Q := by simp [switchGcd, hS_eq]
  have hsw : ∀ (r : Fin m) (μ : ℕ →₀ ℕ), (prefixDiff (gridSeries m) (intMask Q) (intMask P)
      (intMask Qb) (intMask Pb) (intMask A) (intMask B) r).coeff μ = -(prefixDiff (gridSeries m)
      (intMask P) (intMask Q) (intMask Pb) (intMask Qb) (intMask A) (intMask B) r).coeff μ :=
    fun r μ => by rw [prefixDiff_swap, Pi.neg_apply, MvPolynomial.coeff_neg]
  refine
    { hm := H.hm, hP := H.hQ, hQ := H.hP, hPb := H.hQb, hQb := H.hPb, hA := H.hA, hB := H.hB
      hP0 := H.hQ0, hQ0 := H.hP0, hPb0 := H.hQb0, hQb0 := H.hPb0
      hpair := fun i => by have := H.hpair i; omega
      hS_ne := hS_eq ▸ H.hS_ne, mode := ?_
      h_deg1 := fun r μ hdeg => by rw [hsw, H.h_deg1 r μ hdeg, neg_zero]
      h_deg2 := fun r μ hdeg => by rw [hsw, H.h_deg2 r μ hdeg, neg_zero] }
  rcases H.mode with ⟨hPb, hQb, hsigned, hbstar, hdeg3⟩ |
      ⟨h, hh0, hhd, hPbe, hQbe, hgrid, hoff, hAper, hBper, hdeg3⟩
  · refine PrefixMode.full hQb hPb ?_ ?_ fun r μ hdeg => by rw [hsw, hdeg3 r μ hdeg, neg_zero]
    · intro x y
      dsimp only
      intro hne
      have hσ_neg : ∀ t : ZMod m, sigma Q P t.val = -sigma P Q t.val := fun t => by
        by_cases ht : t.val < m <;> [rw [sigma_of_lt ht, sigma_of_lt ht]; simp [sigma, ht]]; ring
      have hτ_eq : ∀ t : ZMod m, tau Q Qb t.val = tau P Pb t.val := fun t => by
        by_cases ht : t.val < m
        · rw [tau_of_lt ht, tau_of_lt ht]; have := H.hpair ⟨t.val, ht⟩; omega
        · simp [tau, ht]
      have hne' : sigma P Q x.val * tau P Pb y.val ≠ 0 := by
        simpa only [hσ_neg, hτ_eq, neg_mul, neg_ne_zero] using hne
      have heq := hsigned x y hne'
      dsimp only at heq
      simp only [hσ_neg, hτ_eq]
      linear_combination -heq
    · intro _hne s hs hmin; rw [hD_eq, hg_eq]; rw [hS_eq] at hs hmin
      exact hbstar (hD_eq ▸ _hne) s hs hmin
  · refine PrefixMode.restricted h hh0 hhd hQbe hPbe (fun i hi => (hgrid i hi).symm) ?_
        hAper hBper fun r μ hdeg hsupp => by rw [hsw, hdeg3 r μ hdeg hsupp, neg_zero]
    intro i hi0 hnd
    have hnd' : ¬ h ∣ m - i.val := fun hdv => hnd (by
      have := Nat.dvd_sub hhd hdv; rwa [Nat.sub_sub_self i.isLt.le] at this)
    have h1 := hoff ⟨m - i.val, by omega⟩ (Nat.sub_pos_of_lt i.isLt) hnd'
    have heq : (⟨m - (m - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    dsimp only at h1; rw [heq] at h1; exact h1.symm

end Setup

/-! ### Algebraic evaluation in `MvPolynomial (Fin 2) ℚ` -/

section PolyEval

/-- Two-variable rational polynomial ring `ℚ[u, v]` (or `ℚ[x, Y]`). -/
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ

/-- Order at least `k` for polynomials in `R2`. -/
def ordGE2 (k : ℕ) (f : R2) : Prop := ∀ μ : Fin 2 →₀ ℕ, μ.degree < k → f.coeff μ = 0

lemma ordGE2_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {f : R2} (hf : ordGE2 k₂ f) : ordGE2 k₁ f :=
  fun μ hμ => hf μ (lt_of_lt_of_le hμ h)
lemma ordGE2_zero (k : ℕ) : ordGE2 k 0 := fun _ _ => by simp
lemma ordGE2_add {k : ℕ} {f g : R2} (hf : ordGE2 k f) (hg : ordGE2 k g) : ordGE2 k (f + g) :=
  fun μ hμ => by simp [hf μ hμ, hg μ hμ]
lemma ordGE2_C_mul {k : ℕ} (c : ℚ) {f : R2} (hf : ordGE2 k f) : ordGE2 k (C c * f) :=
  fun μ hμ => by rw [coeff_C_mul, hf μ hμ, mul_zero]

lemma ordGE2_mul {k₁ k₂ : ℕ} {f g : R2} (hf : ordGE2 k₁ f) (hg : ordGE2 k₂ g) :
    ordGE2 (k₁ + k₂) (f * g) := by
  intro μ hμ; rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < k₁
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma ordGE2_X (j : Fin 2) : ordGE2 1 (X j : R2) := by
  intro μ hμ
  have h0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
  subst h0; exact coeff_zero_X j

lemma ordGE2_pow {k e : ℕ} {f : R2} (hf : ordGE2 k f) : ordGE2 (e * k) (f ^ e) := by
  induction e with
  | zero => rw [zero_mul, pow_zero]; exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ e ih => rw [pow_succ, Nat.succ_mul]; exact ordGE2_mul ih hf

lemma ordGE2_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (a : ι → R2)
    (h : ∀ i ∈ s, ordGE2 (n i) (a i)) : ordGE2 (∑ i ∈ s, n i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]; exact fun _ hμ => absurd hμ (Nat.not_lt_zero _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact ordGE2_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma fin2_degree_eq (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ μ.support)
    (fun i _ hi => by by_contra h; exact hi (Finsupp.mem_support_iff.mpr h)), Fin.sum_univ_two]

/-- Vanishing ideal on exponent box `μ 0 ≤ a, μ 1 ≤ b` in `R2`. -/
def IsIdealBox (a b : ℕ) (f : R2) : Prop :=
  ∀ μ : Fin 2 →₀ ℕ, μ 0 ≤ a → μ 1 ≤ b → f.coeff μ = 0

lemma isIdealBox_zero (a b : ℕ) : IsIdealBox a b 0 := fun _ _ _ => by simp
lemma isIdealBox_add {a b : ℕ} {f g : R2} (hf : IsIdealBox a b f) (hg : IsIdealBox a b g) :
    IsIdealBox a b (f + g) := fun μ h0 h1 => by simp [hf μ h0 h1, hg μ h0 h1]
lemma isIdealBox_sub {a b : ℕ} {f g : R2} (hf : IsIdealBox a b f) (hg : IsIdealBox a b g) :
    IsIdealBox a b (f - g) := fun μ h0 h1 => by rw [coeff_sub, hf μ h0 h1, hg μ h0 h1, sub_zero]
lemma isIdealBox_neg {a b : ℕ} {f : R2} (hf : IsIdealBox a b f) : IsIdealBox a b (-f) :=
  fun μ h0 h1 => by simp [hf μ h0 h1]
lemma isIdealBox_sum {a b : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R2)
    (hf : ∀ i ∈ s, IsIdealBox a b (f i)) : IsIdealBox a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsIdealBox a b) (fun _ _ => isIdealBox_add) (isIdealBox_zero a b) hf

lemma isIdealBox_mul_left {a b : ℕ} (c : R2) {f : R2} (hf : IsIdealBox a b f) :
    IsIdealBox a b (c * f) := by
  intro μ h0 h1; rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h20 : x.2 0 ≤ a := by
    have := congrArg (fun t : Fin 2 →₀ ℕ => t 0) hx'; simp at this; omega
  have h21 : x.2 1 ≤ b := by
    have := congrArg (fun t : Fin 2 →₀ ℕ => t 1) hx'; simp at this; omega
  rw [hf x.2 h20 h21, mul_zero]
lemma isIdealBox_mul_right {a b : ℕ} {f : R2} (c : R2) (hf : IsIdealBox a b f) :
    IsIdealBox a b (f * c) := by rw [mul_comm]; exact isIdealBox_mul_left c hf
lemma isIdealBox_of_ordGE2 {a b : ℕ} {f : R2} (hf : ordGE2 (a + b + 1) f) :
    IsIdealBox a b f := fun μ h0 h1 => hf μ (by rw [fin2_degree_eq]; omega)
lemma isIdealBox_X_pow {a b e : ℕ} (j : Fin 2) (hj : (if j = 0 then a else b) < e) :
    IsIdealBox a b ((X j : R2) ^ e) := fun μ h0 h1 => by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.coeff_monomial,
    ite_eq_right]
  intro heq; subst heq; fin_cases j <;> simp_all <;> omega

/-- Entrywise congruence modulo `IsIdealBox a b` on truncated series. -/
def TruncCongrBox (a b : ℕ) {m : ℕ} (f g : Trunc m R2) : Prop :=
  ∀ r : Fin m, IsIdealBox a b (f r - g r)

lemma TruncCongrBox.refl {a b m : ℕ} (f : Trunc m R2) : TruncCongrBox a b f f :=
  fun r => by rw [sub_self]; exact isIdealBox_zero a b
lemma TruncCongrBox.symm {a b m : ℕ} {f g : Trunc m R2} (h : TruncCongrBox a b f g) :
    TruncCongrBox a b g f := fun r => by rw [← neg_sub]; exact isIdealBox_neg (h r)
lemma TruncCongrBox.trans {a b m : ℕ} {f g k : Trunc m R2}
    (h1 : TruncCongrBox a b f g) (h2 : TruncCongrBox a b g k) : TruncCongrBox a b f k :=
  fun r => by
    rw [show f r - k r = (f r - g r) + (g r - k r) by ring]; exact isIdealBox_add (h1 r) (h2 r)
lemma TruncCongrBox.add {a b m : ℕ} {f₁ f₂ g₁ g₂ : Trunc m R2}
    (h1 : TruncCongrBox a b f₁ g₁) (h2 : TruncCongrBox a b f₂ g₂) :
    TruncCongrBox a b (f₁ + f₂) (g₁ + g₂) := fun r => by
  rw [Pi.add_apply, Pi.add_apply,
    show f₁ r + f₂ r - (g₁ r + g₂ r) = (f₁ r - g₁ r) + (f₂ r - g₂ r) by ring]
  exact isIdealBox_add (h1 r) (h2 r)
lemma TruncCongrBox.sub {a b m : ℕ} {f₁ f₂ g₁ g₂ : Trunc m R2}
    (h1 : TruncCongrBox a b f₁ g₁) (h2 : TruncCongrBox a b f₂ g₂) :
    TruncCongrBox a b (f₁ - f₂) (g₁ - g₂) := fun r => by
  rw [Pi.sub_apply, Pi.sub_apply,
    show f₁ r - f₂ r - (g₁ r - g₂ r) = (f₁ r - g₁ r) - (f₂ r - g₂ r) by ring]
  exact isIdealBox_sub (h1 r) (h2 r)

lemma TruncCongrBox.tMul {a b m : ℕ} {f₁ f₂ g₁ g₂ : Trunc m R2}
    (h1 : TruncCongrBox a b f₁ g₁) (h2 : TruncCongrBox a b f₂ g₂) :
    TruncCongrBox a b (SkewRibbonTensor.tMul f₁ f₂) (SkewRibbonTensor.tMul g₁ g₂) := by
  have h1' : TruncCongrBox a b (SkewRibbonTensor.tMul f₁ f₂) (SkewRibbonTensor.tMul g₁ f₂) :=
    fun r => by
      change IsIdealBox a b
        ((SkewRibbonTensor.tMul f₁ f₂ - SkewRibbonTensor.tMul g₁ f₂ : Trunc m R2) r)
      rw [← sub_tMul]; simp only [SkewRibbonTensor.tMul]
      refine isIdealBox_sum _ _ fun j _ => ?_
      split_ifs <;> [exact isIdealBox_mul_right _ (h1 _); exact isIdealBox_zero a b]
  have h2' : TruncCongrBox a b (SkewRibbonTensor.tMul g₁ f₂) (SkewRibbonTensor.tMul g₁ g₂) :=
    fun r => by
      change IsIdealBox a b
        ((SkewRibbonTensor.tMul g₁ f₂ - SkewRibbonTensor.tMul g₁ g₂ : Trunc m R2) r)
      rw [← tMul_sub]; simp only [SkewRibbonTensor.tMul]
      refine isIdealBox_sum _ _ fun j _ => ?_
      split_ifs <;> [exact isIdealBox_mul_left _ (h2 _); exact isIdealBox_zero a b]
  exact TruncCongrBox.trans h1' h2'

private lemma mat_mul_ordGE2 {m k₁ k₂ : ℕ} {M N : Matrix (Fin m) (Fin m) R2}
    (hM : ∀ x y : Fin m, ordGE2 k₁ (M x y)) (hN : ∀ x y : Fin m, ordGE2 k₂ (N x y)) :
    ∀ x y : Fin m, ordGE2 (k₁ + k₂) ((M * N) x y) := fun x y μ hμ => by
  simp only [Matrix.mul_apply, coeff_sum]
  exact Finset.sum_eq_zero fun c _ => ordGE2_mul (hM x c) (hN c y) μ hμ

private lemma tMul_ordGE2 {m k₁ k₂ : ℕ} {f g : Trunc m R2}
    (hf : ∀ r, ordGE2 k₁ (f r)) (hg : ∀ r, ordGE2 k₂ (g r)) :
    ∀ r, ordGE2 (k₁ + k₂) (tMul f g r) := fun r μ hμ => by
  simp only [tMul, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> [exact ordGE2_mul (hf _) (hg _) μ hμ; simp]

private lemma mulMat_ordGE2_of {m : ℕ} {y : Trunc m R2} (hy : ∀ r, ordGE2 1 (y r)) :
    ∀ a b : Fin m, ordGE2 1 (mulMat y a b) := fun a b => by
  simp only [mulMat_apply]; split_ifs <;> [exact hy _; exact ordGE2_zero 1]

private lemma diag_mulMat_ordGE2_of {m : ℕ} (DC : Fin m → ℤ) {y : Trunc m R2}
    (hy : ∀ r, ordGE2 1 (y r)) :
    ∀ a b : Fin m, ordGE2 1 ((Matrix.diagonal (fun r => (C (DC r : ℚ) : R2)) * mulMat y) a b) :=
  fun a b => by rw [Matrix.diagonal_mul]; exact ordGE2_C_mul _ (mulMat_ordGE2_of hy a b)

private lemma diag_congrBox {m a b : ℕ} (D : Fin m → ℤ) {u v : Trunc m R2}
    (huv : TruncCongrBox a b u v) :
    TruncCongrBox a b (Matrix.diagonal (fun r => (C (D r : ℚ) : R2)) *ᵥ u)
      (Matrix.diagonal (fun r => (C (D r : ℚ) : R2)) *ᵥ v) := fun r => by
  change IsIdealBox a b ((Matrix.diagonal (fun r => (C (D r : ℚ) : R2)) *ᵥ u) r -
    (Matrix.diagonal (fun r => (C (D r : ℚ) : R2)) *ᵥ v) r)
  simp only [Matrix.mulVec_diagonal, ← mul_sub]
  exact isIdealBox_mul_left _ (huv r)

private lemma invUnitri_congrBox_geom {m a b : ℕ} (M S P : Matrix (Fin m) (Fin m) R2)
    (hM_unit : IsUnitri (1 - M)) (h1 : (1 - M) * S = 1 - P)
    (hP : ∀ x y : Fin m, IsIdealBox a b (P x y)) :
    ∀ x y : Fin m, IsIdealBox a b ((invUnitri (1 - M) - S : Matrix (Fin m) (Fin m) R2) x y) := by
  have hdiff : invUnitri (1 - M) - S = invUnitri (1 - M) * P := by
    calc invUnitri (1 - M) - S
        = invUnitri (1 - M) * (1 - (1 - M) * S) := by
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, invUnitri_mul hM_unit,
            Matrix.one_mul]
      _ = invUnitri (1 - M) * P := by rw [h1, sub_sub_cancel]
  intro x y; rw [hdiff, Matrix.mul_apply]
  exact isIdealBox_sum _ _ fun c _ => isIdealBox_mul_left _ (hP c y)

private lemma mulVec_congrBox_of_mat {m a b : ℕ} {A B : Matrix (Fin m) (Fin m) R2}
    (hAB : ∀ x y : Fin m, IsIdealBox a b ((A - B) x y)) (f : Trunc m R2) :
    TruncCongrBox a b (A *ᵥ f) (B *ᵥ f) := fun r => by
  change IsIdealBox a b ((A *ᵥ f - B *ᵥ f) r)
  rw [← Matrix.sub_mulVec, Matrix.mulVec, dotProduct]
  exact isIdealBox_sum _ _ fun c _ => isIdealBox_mul_right _ (hAB r c)

lemma invUnitri_congrBox1 {m a b : ℕ} {M : Matrix (Fin m) (Fin m) R2}
    (hM_unit : IsUnitri (1 - M)) (hM_ord : ∀ x y : Fin m, ordGE2 1 (M x y)) (hab : a + b = 1) :
    ∀ x y : Fin m, IsIdealBox a b
      ((invUnitri (1 - M) - (1 + M) : Matrix (Fin m) (Fin m) R2) x y) :=
  invUnitri_congrBox_geom M (1 + M) (M * M) hM_unit (by noncomm_ring) fun x y =>
    isIdealBox_of_ordGE2 (by rw [hab]; exact mat_mul_ordGE2 hM_ord hM_ord x y)

lemma invUnitri_congrBox2 {m a b : ℕ} {M : Matrix (Fin m) (Fin m) R2}
    (hM_unit : IsUnitri (1 - M)) (hM_ord : ∀ x y : Fin m, ordGE2 1 (M x y)) (hab : a + b = 2) :
    ∀ x y : Fin m, IsIdealBox a b
      ((invUnitri (1 - M) - (1 + M + M * M) : Matrix (Fin m) (Fin m) R2) x y) :=
  invUnitri_congrBox_geom M (1 + M + M * M) (M * M * M) hM_unit (by noncomm_ring) fun x y =>
    isIdealBox_of_ordGE2 (by
      rw [hab]; exact mat_mul_ordGE2 (mat_mul_ordGE2 hM_ord hM_ord) hM_ord x y)

lemma invUnitri_congrBox3 {m a b : ℕ} {M : Matrix (Fin m) (Fin m) R2}
    (hM_unit : IsUnitri (1 - M)) (hM_ord : ∀ x y : Fin m, ordGE2 1 (M x y)) (hab : a + b = 3) :
    ∀ x y : Fin m, IsIdealBox a b
      ((invUnitri (1 - M) - (1 + M + M * M + M * M * M) : Matrix (Fin m) (Fin m) R2) x y) :=
  invUnitri_congrBox_geom M (1 + M + M * M + M * M * M) (M * M * M * M) hM_unit (by noncomm_ring)
    fun x y => isIdealBox_of_ordGE2 (by
      rw [hab]
      exact mat_mul_ordGE2 (mat_mul_ordGE2 (mat_mul_ordGE2 hM_ord hM_ord) hM_ord) hM_ord x y)

private lemma tInv_congrBox_geom {m a b : ℕ} {f g S : Trunc m R2}
    (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) (hfg : TruncCongrBox a b f (tOne + g))
    (hprod : TruncCongrBox a b (tMul (tOne + g) S) tOne) :
    TruncCongrBox a b (tInv f 1) S := by
  have hmul := TruncCongrBox.trans (TruncCongrBox.tMul hfg (TruncCongrBox.refl S)) hprod
  have hleft := TruncCongrBox.tMul (TruncCongrBox.refl (tInv f 1)) hmul
  rw [tMul_one, ← tMul_assoc, tInv_tMul f 1 (fun hm => by rw [hf0 hm, mul_one]), one_tMul] at hleft
  exact hleft.symm

lemma tInv_congrBox1 {m : ℕ} {f g : Trunc m R2}
    (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) (hg : ∀ r, ordGE2 1 (g r))
    (hfg : TruncCongrBox 1 0 f (tOne + g)) : TruncCongrBox 1 0 (tInv f 1) (tOne - g) :=
  tInv_congrBox_geom hf0 hfg fun r => by
    change IsIdealBox 1 0 ((tMul (tOne + g) (tOne - g) - tOne : Trunc m R2) r)
    rw [add_tMul, one_tMul, tMul_sub, tMul_one]
    have hid : tOne - g + (g - tMul g g) - tOne = -tMul g g := by
      funext q; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
    rw [hid, Pi.neg_apply]; exact isIdealBox_neg (isIdealBox_of_ordGE2 (tMul_ordGE2 hg hg r))

lemma tInv_congrBox2 {m : ℕ} {f g : Trunc m R2}
    (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) (hg : ∀ r, ordGE2 1 (g r))
    (hfg : TruncCongrBox 1 1 f (tOne + g)) :
    TruncCongrBox 1 1 (tInv f 1) (tOne - g + tMul g g) :=
  tInv_congrBox_geom hf0 hfg fun r => by
    change IsIdealBox 1 1 ((tMul (tOne + g) (tOne - g + tMul g g) - tOne : Trunc m R2) r)
    rw [add_tMul, one_tMul, tMul_add, tMul_sub, tMul_one]
    have hid : tOne - g + tMul g g + (g - tMul g g + tMul g (tMul g g)) - tOne =
        tMul g (tMul g g) := by funext q; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hid]; exact isIdealBox_of_ordGE2 (tMul_ordGE2 hg (tMul_ordGE2 hg hg) r)

lemma tInv_congrBox3 {m : ℕ} {f g : Trunc m R2}
    (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) (hg : ∀ r, ordGE2 1 (g r))
    (hfg : TruncCongrBox 2 1 f (tOne + g)) :
    TruncCongrBox 2 1 (tInv f 1) (tOne - g + tMul g g - tMul g (tMul g g)) :=
  tInv_congrBox_geom hf0 hfg fun r => by
    change IsIdealBox 2 1
      ((tMul (tOne + g) (tOne - g + tMul g g - tMul g (tMul g g)) - tOne : Trunc m R2) r)
    rw [add_tMul, one_tMul, tMul_sub, tMul_add, tMul_sub, tMul_one]
    have hid : tOne - g + tMul g g - tMul g (tMul g g) +
        (g - tMul g g + tMul g (tMul g g) - tMul g (tMul g (tMul g g))) - tOne =
        -tMul g (tMul g (tMul g g)) := by
      funext q; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
    rw [hid, Pi.neg_apply]
    exact isIdealBox_neg (isIdealBox_of_ordGE2
      (tMul_ordGE2 hg (tMul_ordGE2 hg (tMul_ordGE2 hg hg)) r))

/-! ### Basis vectors and `basis1`, `basis2`, `basis3` -/

private lemma basisVec_mk_ne {m r d : ℕ} {R : Type*} [CommRing R] (hr : r < m) (h : r ≠ d) :
    (basisVec m d : Trunc m R) ⟨r, hr⟩ = 0 := ite_eq_right h

private lemma basisVec_mk_self {m r : ℕ} {R : Type*} [CommRing R] (hr : r < m) :
    (basisVec m r : Trunc m R) ⟨r, hr⟩ = 1 := ite_eq_left rfl

lemma diagonal_mulVec_smul_basisVec {m a : ℕ} {R : Type*} [CommRing R]
    (D : Fin m → R) (c : R) (ha : a < m) :
    Matrix.diagonal D *ᵥ (c • (basisVec m a : Trunc m R)) = (c * D ⟨a, ha⟩) • basisVec m a := by
  ext r; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, basisVec]
  by_cases hr : r.val = a
  · have hreq : r = ⟨a, ha⟩ := Fin.ext hr; subst hreq; simp; ring
  · simp [hr]

/-- Two-term linear basis `f₀ + f_u u t^i` in `R2`. -/
noncomputable def basis1 (m i : ℕ) (f0 fu : ℚ) : Trunc m R2 :=
  (C f0 : R2) • basisVec m 0 + ((C fu : R2) * X 0) • basisVec m i

lemma basis1_tMul {m i : ℕ} (hi : i < m) (f0 fu g0 gu : ℚ) :
    TruncCongrBox 1 0 (tMul (basis1 m i f0 fu) (basis1 m i g0 gu))
      (basis1 m i (f0 * g0) (f0 * gu + fu * g0)) := by
  have h00 : tMul (basisVec m 0 : Trunc m R2) (basisVec m 0) = basisVec m 0 :=
    tMul_basisVec (by omega)
  have h0i : tMul (basisVec m 0 : Trunc m R2) (basisVec m i) = basisVec m i := by
    simpa using tMul_basisVec (a := 0) (b := i) (R := R2) (by omega)
  have hi0 : tMul (basisVec m i : Trunc m R2) (basisVec m 0) = basisVec m i :=
    tMul_basisVec (by omega)
  intro r
  change IsIdealBox 1 0 ((tMul (basis1 m i f0 fu) (basis1 m i g0 gu) -
    basis1 m i (f0 * g0) (f0 * gu + fu * g0)) r)
  have hr : tMul (basis1 m i f0 fu) (basis1 m i g0 gu) -
      basis1 m i (f0 * g0) (f0 * gu + fu * g0) =
      (((C fu : R2) * C gu) * X 0 ^ 2) • tMul (basisVec m i) (basisVec m i) := by
    unfold basis1
    simp only [add_tMul, tMul_add, smul_tMul, tMul_smul, h00, h0i, hi0]
    funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_add]
    ring
  rw [hr, Pi.smul_apply, smul_eq_mul]
  exact isIdealBox_mul_right _ (isIdealBox_mul_left _ (isIdealBox_X_pow 0 (by simp)))

lemma basis1_diagonal {m i : ℕ} (hi : i < m) (hi0 : 0 < i) (D : Fin m → ℤ) (f0 fu : ℚ) :
    Matrix.diagonal (fun r : Fin m => (C (D r : ℚ) : R2)) *ᵥ basis1 m i f0 fu =
      basis1 m i (D ⟨0, hi0.trans hi⟩ * f0) (D ⟨i, hi⟩ * fu) := by
  unfold basis1; simp only [Matrix.mulVec_add, diagonal_mulVec_smul_basisVec _ _ (hi0.trans hi),
    diagonal_mulVec_smul_basisVec _ _ hi]
  funext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]; ring

private lemma basis1_y_ord {m i : ℕ} : ∀ r : Fin m, ordGE2 1 (basis1 m i 0 1 r) := fun r => by
  simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add,
    map_one, one_mul]
  by_cases h1 : r.val = i <;> simp [basisVec, h1, ordGE2_X, ordGE2_zero]

lemma basis1_opX {m i : ℕ} (hi0 : 0 < i) (hi : i < m)
    {f : Trunc m R2} {f0 fu : ℚ} (hf : TruncCongrBox 1 0 f (basis1 m i f0 fu)) :
    TruncCongrBox 1 0 (opX (basis1 m i 0 1) *ᵥ f) (basis1 m i f0 (fu + f0)) := by
  set y := basis1 m i 0 1
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis1, basisVec, hi0.ne]
  have hX_vec : TruncCongrBox 1 0 (opX y *ᵥ f) (f + tMul y f) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox1 (isUnitri_one_sub_mulMat hy0)
      (mulMat_ordGE2_of (basis1_y_ord (m := m) (i := i))) (a := 1) (b := 0) rfl) f
    simpa [opX, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec] using hM
  have h1 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) hf)
    (basis1_tMul hi 0 1 f0 fu)
  refine TruncCongrBox.trans hX_vec (TruncCongrBox.trans (TruncCongrBox.add hf h1) fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one]; ring]; exact isIdealBox_zero 1 0

lemma basis1_opD {m i : ℕ} (hi0 : 0 < i) (hi : i < m) (D : Fin m → ℤ)
    {f : Trunc m R2} {f0 fu : ℚ} (hf : TruncCongrBox 1 0 f (basis1 m i f0 fu)) :
    let D0 : ℚ := D ⟨0, hi0.trans hi⟩; let Di : ℚ := D ⟨i, hi⟩
    TruncCongrBox 1 0 (opD (basis1 m i 0 1) (fun r => (C (D r : ℚ) : R2)) *ᵥ f)
      (basis1 m i (D0 * f0) (Di * (fu + D0 * f0))) := by
  set y := basis1 m i 0 1; set DC : Fin m → R2 := fun r => C (D r : ℚ)
  set Dmat := Matrix.diagonal DC
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis1, basisVec, hi0.ne]
  set g := Dmat *ᵥ f
  have hD_vec : TruncCongrBox 1 0 (opD y DC *ᵥ f) (g + Dmat *ᵥ tMul y g) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox1 (isUnitri_one_sub_diag_mulMat hy0 DC)
      (diag_mulMat_ordGE2_of D (basis1_y_ord (m := m) (i := i))) (a := 1) (b := 0) rfl) g
    simpa only [opD, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec,
      Dmat, g] using hM
  have hg : TruncCongrBox 1 0 g (basis1 m i (D ⟨0, hi0.trans hi⟩ * f0) (D ⟨i, hi⟩ * fu)) := by
    rw [← basis1_diagonal hi hi0 D f0 fu]; exact diag_congrBox D hf
  have h1 := TruncCongrBox.trans (diag_congrBox D (TruncCongrBox.tMul (TruncCongrBox.refl y) hg))
    (TruncCongrBox.trans (diag_congrBox D (basis1_tMul hi 0 1 _ _))
      (by rw [basis1_diagonal hi hi0]; exact TruncCongrBox.refl _))
  refine TruncCongrBox.trans hD_vec (TruncCongrBox.trans (TruncCongrBox.add hg h1) fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one]; ring]; exact isIdealBox_zero 1 0

lemma basis1_tInv {m i : ℕ} (_hi0 : 0 < i) (_hi : i < m)
    {f : Trunc m R2} (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1)
    {fu : ℚ} (hf : TruncCongrBox 1 0 f (basis1 m i 1 fu)) :
    TruncCongrBox 1 0 (tInv f 1) (basis1 m i 1 (-fu)) := by
  set g := basis1 m i 0 fu
  have hg_ord : ∀ r, ordGE2 1 (g r) := fun r => by
    simp only [g, basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add]
    by_cases h1 : r.val = i <;> simp [basisVec, h1, ordGE2_C_mul, ordGE2_X, ordGE2_zero]
  have hfg : TruncCongrBox 1 0 f (tOne + g) := by
    have h1 : tOne + g = basis1 m i 1 fu := by funext r; simp [g, basis1, basisVec, tOne]
    rwa [h1]
  have heq : tOne - g = basis1 m i 1 (-fu) := by
    funext r; simp [g, basis1, basisVec, tOne]; ring
  rw [← heq]; exact tInv_congrBox1 hf0 hg_ord hfg

lemma basis1_coeff_u {m i : ℕ} (hi0 : 0 < i) (hi : i < m) (f0 fu : ℚ) :
    (basis1 m i f0 fu ⟨i, hi⟩).coeff (Finsupp.single 0 1) = fu := by
  simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, hi0.ne', ite_false,
    ite_true, mul_zero, mul_one, zero_add, MvPolynomial.coeff_C_mul]
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]

private def boxIdeal (a b : ℕ) : Ideal R2 where
  carrier := {p | IsIdealBox a b p}
  zero_mem' := isIdealBox_zero a b
  add_mem' := isIdealBox_add
  smul_mem' := fun c _ h => isIdealBox_mul_left c h

private lemma truncCongrBox_of_quotient_eq {m a b : ℕ} {f g : Trunc m R2}
    (h : (fun r => Ideal.Quotient.mk (boxIdeal a b) (f r)) =
      (fun r => Ideal.Quotient.mk (boxIdeal a b) (g r))) : TruncCongrBox a b f g :=
  fun r => Ideal.Quotient.eq.mp (congrFun h r)

private lemma quotient_X_pow (a b : ℕ) (j : Fin 2) (e : ℕ) (he : (if j = 0 then a else b) < e) :
    Ideal.Quotient.mk (boxIdeal a b) (X j) ^ e = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (isIdealBox_X_pow j he)

private lemma map_smul_basisVec {m d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) : (fun r => φ ((c • (basisVec m d : Trunc m R)) r)) =
      φ c • (basisVec m d : Trunc m S) := by
  funext r; by_cases hr : r.val = d <;> simp [basisVec, hr, smul_eq_mul]

/-- Four-term basis `f₀ + f_u u t^i + f_v v t^j + f_{uv} u v t^k` in `R2`. -/
noncomputable def basis2 (m i j k : ℕ) (f0 fu fv fuv : ℚ) : Trunc m R2 :=
  (C f0 : R2) • basisVec m 0 + ((C fu : R2) * X 0) • basisVec m i +
    ((C fv : R2) * X 1) • basisVec m j + ((C fuv : R2) * X 0 * X 1) • basisVec m k

open BoxConvolution in
lemma basis2_tMul {m i j k : ℕ} (hk : k < m) (hk_eq : k = i + j)
    (f0 fu fv fuv g0 gu gv guv : ℚ) :
    TruncCongrBox 1 1 (tMul (basis2 m i j k f0 fu fv fuv) (basis2 m i j k g0 gu gv guv))
      (basis2 m i j k (f0 * g0) (f0 * gu + fu * g0) (f0 * gv + fv * g0)
        (f0 * guv + fuv * g0 + fu * gv + fv * gu)) := by
  let φ := Ideal.Quotient.mk (boxIdeal 1 1)
  have hx : φ (X 0) ^ 2 = 0 := quotient_X_pow 1 1 0 2 (by simp)
  have hy : φ (X 1) ^ 2 = 0 := quotient_X_pow 1 1 1 2 (by simp)
  apply truncCongrBox_of_quotient_eq
  rw [PrefixTransport.map_tMul]
  simpa only [basis2, PrefixTransport.map_trunc_add, map_smul_basisVec, map_mul, map_add, boxVec2,
    boxVec, pow_zero, pow_one, mul_one] using
    tMul_boxVec2 hk hk_eq hx hy (φ (C f0)) (φ (C fu)) (φ (C fv)) (φ (C fuv))
      (φ (C g0)) (φ (C gu)) (φ (C gv)) (φ (C guv))

lemma basis2_diagonal {m i j k : ℕ} (hk : k < m) (hk_eq : k = i + j)
    (D : Fin m → ℤ) (f0 fu fv fuv : ℚ) :
    Matrix.diagonal (fun r : Fin m => (C (D r : ℚ) : R2)) *ᵥ basis2 m i j k f0 fu fv fuv =
      basis2 m i j k (D ⟨0, by omega⟩ * f0) (D ⟨i, by omega⟩ * fu)
        (D ⟨j, by omega⟩ * fv) (D ⟨k, hk⟩ * fuv) := by
  unfold basis2; simp only [Matrix.mulVec_add, diagonal_mulVec_smul_basisVec _ _ (by omega : 0 < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : i < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : j < m), diagonal_mulVec_smul_basisVec _ _ hk]
  funext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]; ring

private lemma basis2_y_ord {m i j k : ℕ} :
    ∀ r : Fin m, ordGE2 1 (basis2 m i j k 0 1 1 0 r) := fun r => by
  simp only [basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add,
    add_zero, map_one, one_mul]
  refine ordGE2_add ?_ ?_
  · by_cases h1 : r.val = i <;> simp [basisVec, h1, ordGE2_X, ordGE2_zero]
  · by_cases h1 : r.val = j <;> simp [basisVec, h1, ordGE2_X, ordGE2_zero]

lemma basis2_opX {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m) (hk_eq : k = i + j)
    {f : Trunc m R2} {f0 fu fv fuv : ℚ}
    (hf : TruncCongrBox 1 1 f (basis2 m i j k f0 fu fv fuv)) :
    TruncCongrBox 1 1 (opX (basis2 m i j k 0 1 1 0) *ᵥ f)
      (basis2 m i j k f0 (fu + f0) (fv + f0) (fuv + fu + fv + 2 * f0)) := by
  set y := basis2 m i j k 0 1 1 0
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis2, basisVec, hi0.ne, hj0.ne]
  have hX_vec : TruncCongrBox 1 1 (opX y *ᵥ f) (f + tMul y f + tMul y (tMul y f)) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox2 (isUnitri_one_sub_mulMat hy0)
      (mulMat_ordGE2_of (basis2_y_ord (m := m) (i := i) (j := j) (k := k)))
      (a := 1) (b := 1) rfl) f
    simpa only [opX, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec]
      using hM
  have h1 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) hf)
    (basis2_tMul hk hk_eq 0 1 1 0 f0 fu fv fuv)
  have h2 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) h1)
    (basis2_tMul hk hk_eq 0 1 1 0 _ _ _ _)
  have hsum := TruncCongrBox.add (TruncCongrBox.add hf h1) h2
  refine TruncCongrBox.trans hX_vec (TruncCongrBox.trans hsum fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one, map_ofNat]; ring]; exact isIdealBox_zero 1 1

lemma basis2_opD {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m) (hk_eq : k = i + j)
    (D : Fin m → ℤ) {f : Trunc m R2} {f0 fu fv fuv : ℚ}
    (hf : TruncCongrBox 1 1 f (basis2 m i j k f0 fu fv fuv)) :
    let D0 : ℚ := D ⟨0, by omega⟩; let Di : ℚ := D ⟨i, by omega⟩
    let Dj : ℚ := D ⟨j, by omega⟩; let Dk : ℚ := D ⟨k, hk⟩
    TruncCongrBox 1 1 (opD (basis2 m i j k 0 1 1 0) (fun r => (C (D r : ℚ) : R2)) *ᵥ f)
      (basis2 m i j k (D0 * f0) (Di * (fu + D0 * f0)) (Dj * (fv + D0 * f0))
        (Dk * (fuv + Di * fu + Dj * fv + D0 * (Di + Dj) * f0))) := by
  set y := basis2 m i j k 0 1 1 0; set DC : Fin m → R2 := fun r => C (D r : ℚ)
  set Dmat := Matrix.diagonal DC
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis2, basisVec, hi0.ne, hj0.ne]
  set g := Dmat *ᵥ f
  have hD_vec : TruncCongrBox 1 1 (opD y DC *ᵥ f)
      (g + Dmat *ᵥ tMul y g + Dmat *ᵥ tMul y (Dmat *ᵥ tMul y g)) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox2 (isUnitri_one_sub_diag_mulMat hy0 DC)
      (diag_mulMat_ordGE2_of D (basis2_y_ord (m := m) (i := i) (j := j) (k := k)))
      (a := 1) (b := 1) rfl) g
    simpa only [opD, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec,
      Dmat, g] using hM
  have hg : TruncCongrBox 1 1 g (basis2 m i j k (D ⟨0, by omega⟩ * f0) (D ⟨i, by omega⟩ * fu)
      (D ⟨j, by omega⟩ * fv) (D ⟨k, hk⟩ * fuv)) := by
    rw [← basis2_diagonal hk hk_eq D f0 fu fv fuv]; exact diag_congrBox D hf
  have hstep : ∀ {u : Trunc m R2} {u0 uu uv uuv : ℚ},
      TruncCongrBox 1 1 u (basis2 m i j k u0 uu uv uuv) →
      TruncCongrBox 1 1 (Dmat *ᵥ tMul y u) (basis2 m i j k (D ⟨0, by omega⟩ * (0 * u0))
        (D ⟨i, by omega⟩ * (0 * uu + 1 * u0)) (D ⟨j, by omega⟩ * (0 * uv + 1 * u0))
        (D ⟨k, hk⟩ * (0 * uuv + 0 * u0 + 1 * uv + 1 * uu))) := fun hu =>
    TruncCongrBox.trans (diag_congrBox D (TruncCongrBox.tMul (TruncCongrBox.refl y) hu))
      (TruncCongrBox.trans (diag_congrBox D (basis2_tMul hk hk_eq 0 1 1 0 _ _ _ _))
        (by rw [basis2_diagonal hk hk_eq]; exact TruncCongrBox.refl _))
  have hsum := TruncCongrBox.add (TruncCongrBox.add hg (hstep hg)) (hstep (hstep hg))
  refine TruncCongrBox.trans hD_vec (TruncCongrBox.trans hsum fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one]; ring]; exact isIdealBox_zero 1 1

lemma basis2_tInv {m i j k : ℕ} (_hi0 : 0 < i) (_hj0 : 0 < j) (hk : k < m) (hk_eq : k = i + j)
    {f : Trunc m R2} (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1)
    {fu fv fuv : ℚ} (hf : TruncCongrBox 1 1 f (basis2 m i j k 1 fu fv fuv)) :
    TruncCongrBox 1 1 (tInv f 1) (basis2 m i j k 1 (-fu) (-fv) (-fuv + 2 * fu * fv)) := by
  set g := basis2 m i j k 0 fu fv fuv
  have hg_ord : ∀ r, ordGE2 1 (g r) := fun r => by
    simp only [g, basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add]
    refine ordGE2_add (ordGE2_add (by by_cases h1 : r.val = i <;>
      simp [basisVec, h1, ordGE2_C_mul, ordGE2_X, ordGE2_zero]) (by by_cases h1 : r.val = j <;>
      simp [basisVec, h1, ordGE2_C_mul, ordGE2_X, ordGE2_zero])) ?_
    by_cases h1 : r.val = k
    · simp only [basisVec, h1, ite_true, mul_one, mul_assoc]
      exact ordGE2_C_mul _ (ordGE2_mono (by omega : 1 ≤ 1 + 1)
        (ordGE2_mul (ordGE2_X 0) (ordGE2_X 1)))
    · simp [basisVec, h1, ordGE2_zero]
  have hfg : TruncCongrBox 1 1 f (tOne + g) := by
    have h1 : tOne + g = basis2 m i j k 1 fu fv fuv := by
      funext r; simp [g, basis2, basisVec, tOne]; split_ifs <;> simp [add_assoc]
    rwa [h1]
  have hsub := TruncCongrBox.add (TruncCongrBox.sub (TruncCongrBox.refl tOne)
    (TruncCongrBox.refl g)) (basis2_tMul hk hk_eq 0 fu fv fuv 0 fu fv fuv)
  refine TruncCongrBox.trans (tInv_congrBox2 hf0 hg_ord hfg) (TruncCongrBox.trans hsub fun r => ?_)
  rw [show (_ - _) = (0 : R2) by
    simp only [g, basis2, basisVec, tOne, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_zero, map_one, map_add, map_neg, map_mul, map_ofNat]; split_ifs <;> ring]
  exact isIdealBox_zero 1 1

lemma basis2_coeff_uv {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m) (hk_eq : k = i + j)
    (f0 fu fv fuv : ℚ) :
    (basis2 m i j k f0 fu fv fuv ⟨k, hk⟩).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      fuv := by
  have hk0 : k ≠ 0 := by omega
  have hki : k ≠ i := by omega
  have hkj : k ≠ j := by omega
  simp only [basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_mk_ne (R := R2) hk hk0,
    basisVec_mk_ne (R := R2) hk hki, basisVec_mk_ne (R := R2) hk hkj,
    basisVec_mk_self (R := R2) hk, mul_zero, mul_one, zero_add, MvPolynomial.C_mul_X_eq_monomial]
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Six-term basis `f₀ + fₓ x t^s + f_Y Y t^j + f_{x²} x² t^c + f_{xY} x Y t^k +`
`f_{x²Y} x² Y t^ℓ` in `R2`. -/
noncomputable def basis3 (m s j c k l : ℕ) (f0 fx fY fx2 fxY fx2Y : ℚ) : Trunc m R2 :=
  (C f0 : R2) • basisVec m 0 + ((C fx : R2) * X 0) • basisVec m s +
    ((C fY : R2) * X 1) • basisVec m j + ((C fx2 : R2) * X 0 ^ 2) • basisVec m c +
    ((C fxY : R2) * X 0 * X 1) • basisVec m k + ((C fx2Y : R2) * X 0 ^ 2 * X 1) • basisVec m l

open BoxConvolution in
lemma basis3_tMul {m s j c k l : ℕ} (_hs0 : 0 < s) (_hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (f0 fx fY fx2 fxY fx2Y g0 gx gY gx2 gxY gx2Y : ℚ) :
    TruncCongrBox 2 1
      (tMul (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y)
        (basis3 m s j c k l g0 gx gY gx2 gxY gx2Y))
      (basis3 m s j c k l (f0 * g0) (f0 * gx + fx * g0) (f0 * gY + fY * g0)
        (f0 * gx2 + fx2 * g0 + fx * gx) (f0 * gxY + fxY * g0 + fx * gY + fY * gx)
        (f0 * gx2Y + fx2Y * g0 + fx * gxY + fxY * gx + fY * gx2 + fx2 * gY)) := by
  let φ := Ideal.Quotient.mk (boxIdeal 2 1)
  have hx : φ (X 0) ^ 3 = 0 := quotient_X_pow 2 1 0 3 (by simp)
  have hy : φ (X 1) ^ 2 = 0 := quotient_X_pow 2 1 1 2 (by simp)
  apply truncCongrBox_of_quotient_eq
  rw [PrefixTransport.map_tMul]
  simpa only [basis3, PrefixTransport.map_trunc_add, map_smul_basisVec, map_mul, map_add, map_pow,
    boxVec3, boxVec, pow_zero, pow_one, mul_one] using
    tMul_boxVec3 hl hc_eq hk_eq hl_eq hx hy (φ (C f0)) (φ (C fx)) (φ (C fY))
      (φ (C fx2)) (φ (C fxY)) (φ (C fx2Y)) (φ (C g0)) (φ (C gx)) (φ (C gY))
      (φ (C gx2)) (φ (C gxY)) (φ (C gx2Y))

lemma basis3_diagonal {m s j c k l : ℕ} (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (D : Fin m → ℤ) (f0 fx fY fx2 fxY fx2Y : ℚ) :
    Matrix.diagonal (fun r : Fin m => (C (D r : ℚ) : R2)) *ᵥ
        basis3 m s j c k l f0 fx fY fx2 fxY fx2Y =
      basis3 m s j c k l (D ⟨0, by omega⟩ * f0) (D ⟨s, by omega⟩ * fx)
        (D ⟨j, by omega⟩ * fY) (D ⟨c, by omega⟩ * fx2) (D ⟨k, by omega⟩ * fxY)
        (D ⟨l, hl⟩ * fx2Y) := by
  unfold basis3; simp only [Matrix.mulVec_add, diagonal_mulVec_smul_basisVec _ _ (by omega : 0 < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : s < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : j < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : c < m),
    diagonal_mulVec_smul_basisVec _ _ (by omega : k < m), diagonal_mulVec_smul_basisVec _ _ hl]
  funext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]; ring

private lemma basis3_y_ord {m s j c k l : ℕ} :
    ∀ r : Fin m, ordGE2 1 (basis3 m s j c k l 0 1 1 0 0 0 r) := fun r => by
  simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add,
    add_zero, map_one, one_mul]
  refine ordGE2_add ?_ ?_
  · by_cases h1 : r.val = s <;> simp [basisVec, h1, ordGE2_X, ordGE2_zero]
  · by_cases h1 : r.val = j <;> simp [basisVec, h1, ordGE2_X, ordGE2_zero]

lemma basis3_opX {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    {f : Trunc m R2} {f0 fx fY fx2 fxY fx2Y : ℚ}
    (hf : TruncCongrBox 2 1 f (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y)) :
    TruncCongrBox 2 1 (opX (basis3 m s j c k l 0 1 1 0 0 0) *ᵥ f)
      (basis3 m s j c k l f0 (fx + f0) (fY + f0) (fx2 + fx + f0)
        (fxY + fx + fY + 2 * f0) (fx2Y + fxY + fx2 + 2 * fx + fY + 3 * f0)) := by
  set y := basis3 m s j c k l 0 1 1 0 0 0
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis3, basisVec, hs0.ne, hj0.ne]
  have hX_vec : TruncCongrBox 2 1 (opX y *ᵥ f)
      (f + tMul y f + tMul y (tMul y f) + tMul y (tMul y (tMul y f))) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox3 (isUnitri_one_sub_mulMat hy0)
      (mulMat_ordGE2_of (basis3_y_ord (m := m) (s := s) (j := j) (c := c) (k := k) (l := l)))
      (a := 2) (b := 1) rfl) f
    simpa only [opX, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec]
      using hM
  have h1 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) hf)
    (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 1 1 0 0 0 f0 fx fY fx2 fxY fx2Y)
  have h2 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) h1)
    (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 1 1 0 0 0 _ _ _ _ _ _)
  have h3 := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl y) h2)
    (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 1 1 0 0 0 _ _ _ _ _ _)
  have hsum := TruncCongrBox.add (TruncCongrBox.add (TruncCongrBox.add hf h1) h2) h3
  refine TruncCongrBox.trans hX_vec (TruncCongrBox.trans hsum fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one, map_ofNat]; ring]; exact isIdealBox_zero 2 1

lemma basis3_opD {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (D : Fin m → ℤ) {f : Trunc m R2} {f0 fx fY fx2 fxY fx2Y : ℚ}
    (hf : TruncCongrBox 2 1 f (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y)) :
    let D0 : ℚ := D ⟨0, by omega⟩; let Ds : ℚ := D ⟨s, by omega⟩
    let Dj : ℚ := D ⟨j, by omega⟩; let Dc : ℚ := D ⟨c, by omega⟩
    let Dk : ℚ := D ⟨k, by omega⟩; let Dl : ℚ := D ⟨l, hl⟩
    TruncCongrBox 2 1 (opD (basis3 m s j c k l 0 1 1 0 0 0) (fun r => (C (D r : ℚ) : R2)) *ᵥ f)
      (basis3 m s j c k l (D0 * f0) (Ds * (fx + D0 * f0)) (Dj * (fY + D0 * f0))
        (Dc * (fx2 + Ds * fx + D0 * Ds * f0))
        (Dk * (fxY + Ds * fx + Dj * fY + D0 * (Ds + Dj) * f0))
        (Dl * (fx2Y + Dc * (fx2 + Ds * fx + D0 * Ds * f0) +
          Dk * (fxY + Ds * fx + Dj * fY + D0 * (Ds + Dj) * f0)))) := by
  set y := basis3 m s j c k l 0 1 1 0 0 0; set DC : Fin m → R2 := fun r => C (D r : ℚ)
  set Dmat := Matrix.diagonal DC
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, basis3, basisVec, hs0.ne, hj0.ne]
  set g := Dmat *ᵥ f
  have hD_vec : TruncCongrBox 2 1 (opD y DC *ᵥ f)
      (g + Dmat *ᵥ tMul y g + Dmat *ᵥ tMul y (Dmat *ᵥ tMul y g) +
        Dmat *ᵥ tMul y (Dmat *ᵥ tMul y (Dmat *ᵥ tMul y g))) := by
    have hM := mulVec_congrBox_of_mat (invUnitri_congrBox3 (isUnitri_one_sub_diag_mulMat hy0 DC)
      (diag_mulMat_ordGE2_of D (basis3_y_ord (m := m) (s := s) (j := j) (c := c) (k := k) (l := l)))
      (a := 2) (b := 1) rfl) g
    simpa only [opD, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, mulMat_mulVec,
      Dmat, g] using hM
  have hg : TruncCongrBox 2 1 g (basis3 m s j c k l (D ⟨0, by omega⟩ * f0) (D ⟨s, by omega⟩ * fx)
      (D ⟨j, by omega⟩ * fY) (D ⟨c, by omega⟩ * fx2) (D ⟨k, by omega⟩ * fxY)
      (D ⟨l, hl⟩ * fx2Y)) := by
    rw [← basis3_diagonal hl hc_eq hk_eq hl_eq D f0 fx fY fx2 fxY fx2Y]; exact diag_congrBox D hf
  have hstep : ∀ {u : Trunc m R2} {u0 ux uY ux2 uxY ux2Y : ℚ},
      TruncCongrBox 2 1 u (basis3 m s j c k l u0 ux uY ux2 uxY ux2Y) →
      TruncCongrBox 2 1 (Dmat *ᵥ tMul y u) (basis3 m s j c k l
        (D ⟨0, by omega⟩ * (0 * u0)) (D ⟨s, by omega⟩ * (0 * ux + 1 * u0))
        (D ⟨j, by omega⟩ * (0 * uY + 1 * u0)) (D ⟨c, by omega⟩ * (0 * ux2 + 1 * ux))
        (D ⟨k, by omega⟩ * (0 * uxY + 1 * uY + 1 * ux))
        (D ⟨l, hl⟩ * (0 * ux2Y + 1 * uxY + 1 * ux2))) := fun hu =>
    TruncCongrBox.trans (diag_congrBox D (TruncCongrBox.tMul (TruncCongrBox.refl y) hu))
      (TruncCongrBox.trans (diag_congrBox D
        (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 1 1 0 0 0 _ _ _ _ _ _))
        (by rw [basis3_diagonal hl hc_eq hk_eq hl_eq]
            simp only [zero_mul, zero_add, add_zero]; exact TruncCongrBox.refl _))
  have hsum := TruncCongrBox.add (TruncCongrBox.add (TruncCongrBox.add hg (hstep hg))
    (hstep (hstep hg))) (hstep (hstep (hstep hg)))
  refine TruncCongrBox.trans hD_vec (TruncCongrBox.trans hsum fun r => ?_)
  rw [show (_ - _) = (0 : R2) by simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, map_zero, map_one]; ring]; exact isIdealBox_zero 2 1

lemma basis3_tInv {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    {f : Trunc m R2} (hf0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1)
    {fx fY fx2 fxY fx2Y : ℚ} (hf : TruncCongrBox 2 1 f (basis3 m s j c k l 1 fx fY fx2 fxY fx2Y)) :
    TruncCongrBox 2 1 (tInv f 1)
      (basis3 m s j c k l 1 (-fx) (-fY) (-fx2 + fx ^ 2) (-fxY + 2 * fx * fY)
        (-fx2Y + 2 * fx * fxY + 2 * fY * fx2 - 3 * fx ^ 2 * fY)) := by
  set g := basis3 m s j c k l 0 fx fY fx2 fxY fx2Y
  have hg_ord : ∀ r, ordGE2 1 (g r) := fun r => by
    simp only [g, basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, zero_mul, zero_add]
    refine ordGE2_add (ordGE2_add (ordGE2_add (ordGE2_add
      (by by_cases h1 : r.val = s <;> simp [basisVec, h1, ordGE2_C_mul, ordGE2_X, ordGE2_zero])
      (by by_cases h1 : r.val = j <;> simp [basisVec, h1, ordGE2_C_mul, ordGE2_X, ordGE2_zero]))
      (by by_cases h1 : r.val = c
          · simp only [basisVec, h1, ite_true, mul_one]
            exact ordGE2_C_mul _ (ordGE2_mono (by omega : 1 ≤ 2 * 1) (ordGE2_pow (ordGE2_X 0)))
          · simp [basisVec, h1, ordGE2_zero]))
      (by by_cases h1 : r.val = k
          · simp only [basisVec, h1, ite_true, mul_one, mul_assoc]
            exact ordGE2_C_mul _ (ordGE2_mono (by omega : 1 ≤ 1 + 1)
              (ordGE2_mul (ordGE2_X 0) (ordGE2_X 1)))
          · simp [basisVec, h1, ordGE2_zero])) ?_
    by_cases h1 : r.val = l
    · simp only [basisVec, h1, ite_true, mul_one, mul_assoc]
      exact ordGE2_C_mul _ (ordGE2_mono (by omega : 1 ≤ 2 * 1 + 1)
        (ordGE2_mul (ordGE2_pow (ordGE2_X 0)) (ordGE2_X 1)))
    · simp [basisVec, h1, ordGE2_zero]
  have hfg : TruncCongrBox 2 1 f (tOne + g) := by
    have h1 : tOne + g = basis3 m s j c k l 1 fx fY fx2 fxY fx2Y := by
      funext r; simp [g, basis3, basisVec, tOne]; split_ifs <;> simp [add_assoc]
    rwa [h1]
  have hgg := basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 fx fY fx2 fxY fx2Y 0 fx fY fx2 fxY fx2Y
  have hggg := TruncCongrBox.trans (TruncCongrBox.tMul (TruncCongrBox.refl g) hgg)
    (basis3_tMul hs0 hj0 hl hc_eq hk_eq hl_eq 0 fx fY fx2 fxY fx2Y _ _ _ _ _ _)
  have hsub := TruncCongrBox.sub (TruncCongrBox.add (TruncCongrBox.sub
    (TruncCongrBox.refl tOne) (TruncCongrBox.refl g)) hgg) hggg
  refine TruncCongrBox.trans (tInv_congrBox3 hf0 hg_ord hfg) (TruncCongrBox.trans hsub fun r => ?_)
  rw [show (_ - _) = (0 : R2) by
    simp only [g, basis3, basisVec, tOne, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_zero, map_one, map_add, map_neg, map_sub, map_mul, map_pow, map_ofNat]
    split_ifs <;> ring]; exact isIdealBox_zero 2 1

lemma basis3_coeff_x2Y {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (f0 fx fY fx2 fxY fx2Y : ℚ) :
    (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y ⟨l, hl⟩).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 1) = fx2Y := by
  have hl0 : l ≠ 0 := by omega
  have hls : l ≠ s := by omega
  have hlj : l ≠ j := by omega
  have hlc : l ≠ c := by omega
  have hlk : l ≠ k := by omega
  simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_mk_ne (R := R2) hl hl0,
    basisVec_mk_ne (R := R2) hl hls, basisVec_mk_ne (R := R2) hl hlj,
    basisVec_mk_ne (R := R2) hl hlc, basisVec_mk_ne (R := R2) hl hlk, basisVec_mk_self (R := R2) hl,
    mul_zero, mul_one, zero_add, MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

lemma basis3_coeff_0 {m s j c k l : ℕ} (_hs0 : 0 < s) (_hj0 : 0 < j) (_hl : l < m)
    (_hc_eq : c = 2 * s) (_hk_eq : k = j + s) (_hl_eq : l = j + 2 * s)
    (f0 fx fY fx2 fxY fx2Y : ℚ) (r : Fin m) :
    (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y r).coeff 0 = if r.val = 0 then f0 else 0 := by
  rw [← MvPolynomial.constantCoeff_eq]
  simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow,
    MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, mul_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  by_cases hr0 : r.val = 0 <;> simp [basisVec, hr0]

lemma basis3_coeff_Y {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (_hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (f0 fx fY fx2 fxY fx2Y : ℚ) :
    (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y ⟨j, by omega⟩).coeff (Finsupp.single 1 1) = fY := by
  have hj : j < m := by omega
  have hjk : j ≠ k := by omega
  have hjl : j ≠ l := by omega
  simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    basisVec_mk_ne (R := R2) hj hj0.ne', basisVec_mk_ne (R := R2) hj hjk,
    basisVec_mk_ne (R := R2) hj hjl, basisVec_mk_self (R := R2) hj, mul_zero, mul_one, zero_add,
    add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  let ν : Fin 2 →₀ ℕ := Finsupp.single 1 1
  change ((C fx : R2) * X 0 * (if j = s then 1 else 0)).coeff ν + ((C fY : R2) * X 1).coeff ν +
    ((C fx2 : R2) * X 0 ^ 2 * (if j = c then 1 else 0)).coeff ν = fY
  have hz_s : ((C fx * X 0) * (if j = s then (1 : R2) else 0)).coeff (Finsupp.single 1 1) = 0 := by
    split_ifs <;> [rw [mul_one, MvPolynomial.coeff_C_mul, MvPolynomial.X,
      MvPolynomial.coeff_monomial, ite_eq_right (fun h => by
        have := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h; simp at this), mul_zero]; simp]
  have hz_c : ((C fx2 * X 0 ^ 2) * (if j = c then (1 : R2) else 0)).coeff
      (Finsupp.single 1 1) = 0 := by
    split_ifs <;> [rw [mul_one, MvPolynomial.coeff_C_mul, pow_two, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h => by have := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h; simp at this),
      mul_zero]; simp]
  rw [hz_s, hz_c, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
    ite_eq_left rfl, mul_one, zero_add, add_zero]

lemma basis3_coeff_xY {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (_hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    (f0 fx fY fx2 fxY fx2Y : ℚ) :
    (basis3 m s j c k l f0 fx fY fx2 fxY fx2Y ⟨k, by omega⟩).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = fxY := by
  have hk : k < m := by omega
  have hk0 : k ≠ 0 := by omega
  have hks : k ≠ s := by omega
  have hkj : k ≠ j := by omega
  have hkl : k ≠ l := by omega
  simp only [basis3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_mk_ne (R := R2) hk hk0,
    basisVec_mk_ne (R := R2) hk hks, basisVec_mk_ne (R := R2) hk hkj,
    basisVec_mk_ne (R := R2) hk hkl, basisVec_mk_self (R := R2) hk, mul_zero, mul_one, zero_add,
    add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  let ν : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  change ((C fx2 : R2) * X 0 ^ 2 * (if k = c then 1 else 0)).coeff ν +
    ((C fxY : R2) * X 0 * X 1).coeff ν = fxY
  have hz_c : ((C fx2 * X 0 ^ 2) * (if k = c then (1 : R2) else 0)).coeff
      (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
    split_ifs <;> [rw [mul_one, MvPolynomial.coeff_C_mul, pow_two, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h => by have := congrArg (fun t : Fin 2 →₀ ℕ => t 1) h; simp at this),
      mul_zero]; simp]
  rw [hz_c, zero_add, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Select the variables at `i` and `j`; if the indices coincide, the selected variable becomes
the sum of the two markers. -/
noncomputable def eval2Hom (i j : ℕ) : GridRing →+* R2 :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* R2)
    (fun k => (if k = i then X 0 else 0) + (if k = j then X 1 else 0))

/-- Keep only the variable at `i`, renaming it to the first marker. -/
noncomputable def eval1Hom (i : ℕ) : GridRing →+* R2 :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* R2) (fun k => if k = i then X 0 else 0)

lemma eval1Hom_gridSeries {m i : ℕ} (hi0 : 0 < i) (_hi : i < m) :
    (fun r => eval1Hom i (gridSeries m r)) = basis1 m i 0 1 := by
  funext r
  by_cases hr0 : r.val = 0
  · simp [gridSeries, basis1, basisVec, hr0, hi0.ne]
  · rw [gridSeries, ite_eq_right hr0, eval1Hom, MvPolynomial.eval₂Hom_X']
    by_cases hri : r.val = i <;> simp [basis1, basisVec, hri]

lemma eval2Hom_gridSeries {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (_hk : k < m)
    (_hk_eq : k = i + j) :
    (fun r => eval2Hom i j (gridSeries m r)) = basis2 m i j k 0 1 1 0 := by
  funext r
  by_cases hr0 : r.val = 0
  · simp [gridSeries, basis2, basisVec, hr0, hi0.ne, hj0.ne]
  · rw [gridSeries, ite_eq_right hr0, eval2Hom, MvPolynomial.eval₂Hom_X']
    by_cases hri : r.val = i <;> by_cases hrj : r.val = j <;> simp [basis2, basisVec, hri, hrj]

lemma eval2Hom_gridSeries_basis3 {m s j c k l : ℕ} (hs0 : 0 < s) (hj0 : 0 < j) (hl : l < m)
    (_hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s) :
    (fun r => eval2Hom s j (gridSeries m r)) = basis3 m s j c k l 0 1 1 0 0 0 := by
  rw [eval2Hom_gridSeries (k := k) hs0 hj0 (by omega) (by omega)]
  simp [basis2, basis3]

private lemma eval_prefixDiff_vanish_box {m a b : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hab : a + b ≤ 3) (f : ℕ → R2)
    (hf : ∀ t, ordGE2 1 (f t))
    (hdeg3 : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 3 → 3 ≤ a + b →
      (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
        (intMask Qb) (intMask A) (intMask B) r).coeff μ = 0 ∨
      ∃ t ∈ μ.support, f t = 0)
    (r : Fin m) {ν : Fin 2 →₀ ℕ} (hν0 : ν ≠ 0) (hνa : ν 0 ≤ a) (hνb : ν 1 ≤ b) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* R2) f
      (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
        (intMask Qb) (intMask A) (intMask B) r)).coeff ν = 0 := by
  set p := prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
    (intMask Qb) (intMask A) (intMask B) r
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  by_cases hdeg0 : μ.degree = 0
  · have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp hdeg0; subst hμ0
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one, coeff_C]
    exact ite_eq_right (fun h => hν0 (Eq.symm h))
  · by_cases hdeg1 : μ.degree = 1
    · rw [H.h_deg1 r μ hdeg1, map_zero, zero_mul]; simp
    · by_cases hdeg2 : μ.degree = 2
      · rw [H.h_deg2 r μ hdeg2, map_zero, zero_mul]; simp
      · by_cases hbox : a + b + 1 ≤ μ.degree
        · have hord : ordGE2 (∑ t ∈ μ.support, μ t) (∏ t ∈ μ.support, (f t) ^ μ t) :=
            ordGE2_prod _ _ _ fun t _ => by simpa using ordGE2_pow (e := μ t) (hf t)
          rw [← Finsupp.degree_apply] at hord
          exact isIdealBox_mul_left _ (isIdealBox_of_ordGE2 (ordGE2_mono hbox hord)) ν hνa hνb
        · have hdeg3_eq : μ.degree = 3 := by omega
          rcases hdeg3 r μ hdeg3_eq (by omega) with hc0 | ⟨t, ht_mem, hft⟩
          · rw [hc0, map_zero, zero_mul]; simp
          · rw [Finset.prod_eq_zero ht_mem (by rw [hft, zero_pow (Finsupp.mem_support_iff.mp
              ht_mem)]), mul_zero]; simp

lemma eval2Hom_prefixDiff_vanish {m i j : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (r : Fin m)
    {ν : Fin 2 →₀ ℕ} (hν0 : ν ≠ 0) (hν_le0 : ν 0 ≤ 1) (hν_le1 : ν 1 ≤ 1) :
    (eval2Hom i j (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
      (intMask Qb) (intMask A) (intMask B) r)).coeff ν = 0 :=
  eval_prefixDiff_vanish_box H (by omega)
    (fun k => (if k = i then X 0 else 0) + (if k = j then X 1 else 0))
    (fun t => ordGE2_add (by split_ifs <;> [exact ordGE2_X 0; exact ordGE2_zero 1])
      (by split_ifs <;> [exact ordGE2_X 1; exact ordGE2_zero 1]))
    (fun _ _ _ h => absurd h (by omega)) r hν0 hν_le0 hν_le1

lemma eval3_prefixDiff_vanish {m s j : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (hns : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ s)
    (hnj : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q →
      (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      (∀ i : Fin m, A ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = A i) →
      (∀ i : Fin m, B ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = B i) → ¬ h ∣ j)
    (r : Fin m) {ν : Fin 2 →₀ ℕ} (hν0 : ν ≠ 0) (hν_le0 : ν 0 ≤ 2) (hν_le1 : ν 1 ≤ 1) :
    (eval2Hom s j (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
      (intMask Qb) (intMask A) (intMask B) r)).coeff ν = 0 := by
  refine eval_prefixDiff_vanish_box H (by omega) _ (fun t => ordGE2_add
      (by split_ifs <;> [exact ordGE2_X 0; exact ordGE2_zero 1])
      (by split_ifs <;> [exact ordGE2_X 1; exact ordGE2_zero 1]))
    (fun r' μ hdeg3 _ => ?_) r hν0 hν_le0 hν_le1
  rcases H.mode with ⟨_, _, _, _, hdeg3_full⟩ |
      ⟨h, hh0, hhd, hPbe, hQbe, hgrid, _, hAper, hBper, hdeg3_res⟩
  · exact Or.inl (hdeg3_full r' μ hdeg3)
  · by_cases hall : ∀ t ∈ μ.support, ¬ h ∣ t
    · exact Or.inl (hdeg3_res r' μ hdeg3 hall)
    · push Not at hall
      obtain ⟨t, ht_mem, ht_dvd⟩ := hall
      have hts : t ≠ s := fun heq => hns h hh0 hhd hgrid (heq ▸ ht_dvd)
      have htj : t ≠ j := fun heq =>
        hnj h hh0 hhd hPbe hQbe hgrid (hAper H.hm) (hBper H.hm) (heq ▸ ht_dvd)
      exact Or.inr ⟨t, ht_mem, by simp [hts, htj]⟩

end PolyEval

end SkewRibbonTensor.FirstColumn
