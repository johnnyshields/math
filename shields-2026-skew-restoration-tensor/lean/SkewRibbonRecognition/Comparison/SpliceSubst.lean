-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SpliceSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SpliceSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SpliceSubst.lean (dependency closure of the cell admission)
import Mathlib.Algebra.Polynomial.Basic
import SkewRibbonRecognition.Comparison.SpliceFlags

/-!
# The substitution `h_i ↦ h_i + z h_{i-r}` on the splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`), the substitution assertions.

`shiftSub r` is the algebra map `Λ → Λ[z]` with `h_i ↦ h_i + z h_{i-r}`.  If every row label
`ξ_i` of a profile satisfies `ξ_i - r < 0` or `ξ_i - r` is again a row label, then the substituted
Jacobi--Trudi matrix is `(1 + z N) A`, with `N` the strictly triangular shift of labels by `r`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix Polynomial MvPolynomial

/-- The algebra map `Λ → Λ[z]`, `h_i ↦ h_i + z h_{i-r}`. -/
noncomputable def shiftSub (r : ℕ) : Lambda →ₐ[ℚ] Polynomial Lambda :=
  MvPolynomial.aeval fun k : ℕ+ => Polynomial.C (X k : Lambda) +
    Polynomial.X * Polynomial.C (hh ((k : ℤ) - r))

theorem shiftSub_hh {r : ℕ} (hr : 0 < r) (m : ℤ) :
    shiftSub r (hh m) = Polynomial.C (hh m) + Polynomial.X * Polynomial.C (hh (m - r)) := by
  unfold shiftSub
  by_cases hm : m < 0
  · rw [hh_of_neg hm, hh_of_neg (by omega)]; simp
  · by_cases h0 : m = 0
    · subst h0
      rw [hh_zero, hh_of_neg (by omega : (0 : ℤ) - r < 0)]
      simp
    · obtain ⟨k, hk⟩ : ∃ k : ℕ+, (k : ℤ) = m :=
        ⟨Nat.toPNat' m.toNat, by
          have := Nat.toPNat'_coe m.toNat
          have hp : 0 < m.toNat := by omega
          simp only [hp, ite_true] at this
          have h3 : (((Nat.toPNat' m.toNat : ℕ+) : ℕ) : ℤ) = ((m.toNat : ℕ) : ℤ) := by
            exact_mod_cast this
          omega⟩
      subst hk
      rw [hh_pnat, MvPolynomial.aeval_X]

variable {n : ℕ}

/-- The shift of row labels by `r`: `N_{i,i'} = 1` exactly when `ξ_i - r = ξ_{i'}`. -/
noncomputable def shiftN (P : Profile n) (r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  Matrix.of fun i i' => if P.xi i - r = P.xi i' then 1 else 0

/-- The closure hypothesis of `ph:rectangular-splice`: subtracting `r` from a row label gives a
negative number or again a row label (so no row label is a multiple of `r` that reaches `0`). -/
def ShiftClosed (P : Profile n) (r : ℕ) : Prop :=
  ∀ i, P.xi i - r < 0 ∨ ∃ i', P.xi i - r = P.xi i'

theorem shiftN_mul_jt (P : Profile n) (r : ℕ) (hcl : ShiftClosed P r) (i j : Fin (n + 1)) :
    (∑ i', shiftN P r i i' * jtMatrix P 0 i' j) = hh (P.xi i - r - P.zeta j) := by
  have hz : 0 ≤ P.zeta j := by
    rw [← P.zeta_last]; exact P.zeta_strictAnti.antitone (Fin.le_last j)
  unfold shiftN jtMatrix
  simp only [of_apply, zero_add]
  rcases hcl i with h | ⟨i0, hi0⟩
  · rw [hh_of_neg (by omega)]
    refine Finset.sum_eq_zero fun i' _ => ?_
    have : P.xi i - r ≠ P.xi i' := by
      have := P.xi_pos i'; omega
    simp [this]
  · rw [Finset.sum_eq_single i0]
    · simp [hi0]
    · intro i' _ hne
      have : P.xi i - r ≠ P.xi i' := by
        rw [hi0]; exact fun h => hne (P.xi_strictAnti.injective h).symm
      simp [this]
    · simp

/-- The unipotent factor `U = 1 + z N` over `Λ[z]`. -/
noncomputable def shiftU (P : Profile n) (r : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial Lambda) :=
  Matrix.of fun i i' => (if i = i' then 1 else 0) +
    (Polynomial.X : Polynomial Lambda) * Polynomial.C (shiftN P r i i')

/-- The substituted Jacobi--Trudi matrix is `(1 + z N) A`. -/
theorem jt_shiftSub (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) :
    (jtMatrix P 0).map (shiftSub r) = shiftU P r * (jtMatrix P 0).map Polynomial.C := by
  refine Matrix.ext fun i j => ?_
  have hsub := shiftSub_hh hr ((0 : ℤ) + P.xi i - P.zeta j)
  have key := shiftN_mul_jt P r hcl i j
  have e1 : (shiftU P r * (jtMatrix P 0).map Polynomial.C) i j
      = Polynomial.C (jtMatrix P 0 i j)
        + Polynomial.X * ∑ i', Polynomial.C (shiftN P r i i' * jtMatrix P 0 i' j) := by
    simp only [Matrix.mul_apply, shiftU, of_apply, Matrix.map_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum,
      map_mul, mul_assoc]
  rw [e1, ← map_sum, key, Matrix.map_apply]
  simp only [jtMatrix, of_apply, zero_add] at hsub ⊢
  rw [hsub, show P.xi i - P.zeta j - (r : ℤ) = P.xi i - r - P.zeta j by ring]

theorem shiftN_pow (P : Profile n) {r : ℕ} (hcl : ShiftClosed P r) (k : ℕ) (i i'' : Fin (n + 1)) :
    (shiftN P r ^ k) i i'' = if P.xi i - k * r = P.xi i'' then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul, sub_zero]
    by_cases h : i = i''
    · simp [h]
    · have : P.xi i ≠ P.xi i'' := fun h' => h (P.xi_strictAnti.injective h')
      simp [h, this]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hN : ∀ a b, shiftN P r a b = if P.xi a - r = P.xi b then 1 else 0 := fun a b => rfl
    simp only [hN]
    rcases hcl i with h | ⟨i0, hi0⟩
    · have h0 : P.xi i - ((k + 1 : ℕ) : ℤ) * r ≠ P.xi i'' := by
        have := P.xi_pos i''
        have : (0 : ℤ) ≤ k * r := by positivity
        push_cast; nlinarith
      rw [if_neg h0]
      refine Finset.sum_eq_zero fun i' _ => ?_
      have : P.xi i - r ≠ P.xi i' := by have := P.xi_pos i'; omega
      simp [this]
    · rw [Finset.sum_eq_single i0]
      · rw [if_pos hi0, one_mul, ih]
        have : P.xi i - ((k + 1 : ℕ) : ℤ) * r = P.xi i0 - k * r := by rw [← hi0]; push_cast; ring
        rw [this]
      · intro i' _ hne
        have : P.xi i - r ≠ P.xi i' := by
          rw [hi0]; exact fun h => hne (P.xi_strictAnti.injective h).symm
        simp [this]
      · simp

/-- The matrix `N` over `Λ[z]`. -/
noncomputable def shiftNm (P : Profile n) (r : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial Lambda) :=
  (Polynomial.C : Lambda →+* Polynomial Lambda).mapMatrix (shiftN P r)

theorem shiftU_eq (P : Profile n) (r : ℕ) :
    shiftU P r = 1 + (Polynomial.X : Polynomial Lambda) • shiftNm P r := by
  refine Matrix.ext fun i i' => ?_
  simp [shiftU, shiftNm, Matrix.one_apply]

/-- The number of terms of the Neumann series. -/
def shiftBound (P : Profile n) : ℕ := (P.xi 0).toNat + 1

theorem shiftN_pow_bound (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) :
    shiftN P r ^ shiftBound P = 0 := by
  refine Matrix.ext fun i i'' => ?_
  rw [shiftN_pow P hcl]
  have h1 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := P.xi_pos i''
  have h3 : ((shiftBound P : ℕ) : ℤ) = (P.xi 0).toNat + 1 := by simp [shiftBound]
  have h4 : ((shiftBound P : ℕ) : ℤ) * r ≥ (P.xi 0).toNat + 1 := by
    rw [h3]; nlinarith
  have : P.xi i - ((shiftBound P : ℕ) : ℤ) * r ≠ P.xi i'' := by omega
  simp [this]

/-- The Neumann series `W = ∑_{j < B} (-z)^j N^j`, the inverse of `1 + z N`. -/
noncomputable def shiftW (P : Profile n) (r : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial Lambda) :=
  ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j • shiftNm P r ^ j

/-- Neumann series over an abstract commutative ring. -/
theorem one_add_smul_mul_geom {R' ι : Type*} [CommRing R'] [Fintype ι] [DecidableEq ι] (t : R')
    (N : Matrix ι ι R') (B : ℕ) (h : N ^ B = 0) :
    (1 + t • N) * ∑ j ∈ Finset.range B, (-t) ^ j • N ^ j = 1 := by
  have hx : ∀ j, (-(t • N)) ^ j = (-t) ^ j • N ^ j := by
    intro j
    rw [show -(t • N) = (-t) • N from (neg_smul _ _).symm, smul_pow]
  have e : (1 + t • N) = 1 - (-(t • N)) := by abel
  rw [e]
  have := mul_neg_geom_sum (-(t • N)) B
  simp only [hx] at this
  rw [this, h, smul_zero]
  simp

theorem shiftU_mul_shiftW (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) :
    shiftU P r * shiftW P r = 1 := by
  have hpow : shiftNm P r ^ shiftBound P = 0 := by
    unfold shiftNm
    rw [← map_pow, shiftN_pow_bound P hr hcl, map_zero]
  rw [shiftU_eq]
  exact one_add_smul_mul_geom _ _ _ hpow

theorem shiftN_eq_zero_of_le (P : Profile n) {r : ℕ} (hr : 0 < r) {i i' : Fin (n + 1)}
    (h : i' ≤ i) : shiftN P r i i' = 0 := by
  have hx : P.xi i ≤ P.xi i' := P.xi_strictAnti.antitone h
  have : P.xi i - r ≠ P.xi i' := by omega
  simp [shiftN, this]

theorem det_shiftU (P : Profile n) {r : ℕ} (hr : 0 < r) : (shiftU P r).det = 1 := by
  have htri : (shiftU P r).BlockTriangular id := by
    intro i j hji
    have hN := shiftN_eq_zero_of_le P hr (le_of_lt (show j < i from hji))
    have hne : i ≠ j := fun h => absurd hji (by simp [h])
    simp [shiftU, hN, hne]
  rw [Matrix.det_of_upperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  have hN := shiftN_eq_zero_of_le P hr (le_refl i)
  simp [shiftU, hN]

theorem adjugate_shiftU (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) :
    adjugate (shiftU P r) = shiftW P r := by
  have h1 := Matrix.adjugate_mul (shiftU P r)
  rw [det_shiftU P hr] at h1
  calc adjugate (shiftU P r) = adjugate (shiftU P r) * (shiftU P r * shiftW P r) := by
        rw [shiftU_mul_shiftW P hr hcl, Matrix.mul_one]
    _ = (adjugate (shiftU P r) * shiftU P r) * shiftW P r := by rw [Matrix.mul_assoc]
    _ = shiftW P r := by rw [h1]; simp

/-- The adjugate of the substituted matrix: `adj (σ A) = (adj A) * W`. -/
theorem adjugate_map_shiftSub (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) :
    (adjugate (jtMatrix P 0)).map (shiftSub r)
      = (adjugate (jtMatrix P 0)).map Polynomial.C * shiftW P r := by
  have h1 : (adjugate (jtMatrix P 0)).map (shiftSub r)
      = adjugate ((jtMatrix P 0).map (shiftSub r)) :=
    ((shiftSub r).toRingHom.map_adjugate (jtMatrix P 0)).symm ▸ rfl
  have h2 : (adjugate (jtMatrix P 0)).map Polynomial.C
      = adjugate ((jtMatrix P 0).map Polynomial.C) :=
    (Polynomial.C : Lambda →+* Polynomial Lambda).map_adjugate (jtMatrix P 0) ▸ rfl
  rw [h1, jt_shiftSub P hr hcl, Matrix.adjugate_mul_distrib, adjugate_shiftU P hr hcl, ← h2]

theorem shiftW_apply (P : Profile n) {r : ℕ} (hcl : ShiftClosed P r) (a b : Fin (n + 1)) :
    shiftW P r a b = ∑ j ∈ Finset.range (shiftBound P),
      (-(Polynomial.X : Polynomial Lambda)) ^ j *
        (if P.xi a - j * r = P.xi b then (1 : Polynomial Lambda) else 0) := by
  unfold shiftW
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (shiftNm P r ^ j) a b = if P.xi a - j * r = P.xi b then (1 : Polynomial Lambda) else 0 := by
    unfold shiftNm
    rw [← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply, shiftN_pow P hcl]
    split_ifs <;> simp
  rw [Matrix.smul_apply, this, smul_eq_mul]

theorem shiftW_col_zero (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (a : Fin (n + 1)) :
    shiftW P r a 0 = if a = 0 then 1 else 0 := by
  rw [shiftW_apply P hcl, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul]
    by_cases h : a = 0
    · simp [h]
    · have : P.xi a ≠ P.xi 0 := fun h' => h (P.xi_strictAnti.injective h')
      simp [h, this]
  · intro j _ hj
    have h1 : P.xi a ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le a)
    have h2 : (0 : ℤ) < j * r := by
      have : (0 : ℤ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      positivity
    have : P.xi a - j * r ≠ P.xi 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (by simp [shiftBound])) h

/-- The column `R_y = cof_{S,y}` is fixed by the substitution. -/
theorem shiftSub_adjugate_col (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (y : Fin (n + 1)) :
    shiftSub r (adjugate (jtMatrix P 0) y 0) = Polynomial.C (adjugate (jtMatrix P 0) y 0) := by
  have h := congrFun (congrFun (adjugate_map_shiftSub P hr hcl) y) 0
  rw [Matrix.map_apply, Matrix.mul_apply] at h
  rw [h]
  simp only [shiftW_col_zero P hr hcl, Matrix.map_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The row label cofactor `ℓ_m = (adj A)_{ζ=0, m}` at an integer label `m`, zero at an absent
label. -/
noncomputable def ellAt (P : Profile n) (m : ℤ) : Lambda :=
  ∑ i', if P.xi i' = m then adjugate (jtMatrix P 0) (Fin.last n) i' else 0

/-- The row `ℓ_x` under the substitution: `ℓ_x ↦ ∑_{j ≥ 0} (-z)^j ℓ_{x + j r}`. -/
theorem shiftSub_adjugate_row (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (i : Fin (n + 1)) :
    shiftSub r (adjugate (jtMatrix P 0) (Fin.last n) i)
      = ∑ j ∈ Finset.range (shiftBound P),
          (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (ellAt P (P.xi i + j * r)) := by
  have h := congrFun (congrFun (adjugate_map_shiftSub P hr hcl) (Fin.last n)) i
  rw [Matrix.map_apply, Matrix.mul_apply] at h
  rw [h]
  simp only [Matrix.map_apply, shiftW_apply P hcl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ellAt
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have : (P.xi i' - j * r = P.xi i) ↔ (P.xi i' = P.xi i + j * r) := by omega
  by_cases hc : P.xi i' = P.xi i + j * r
  · simp [hc, mul_comm, mul_left_comm]
  · have : ¬ (P.xi i' - j * r = P.xi i) := by omega
    simp [hc, this]

theorem ellAt_eq_zero_of_gt (P : Profile n) {m : ℤ} (hm : P.xi 0 < m) : ellAt P m = 0 := by
  unfold ellAt
  refine Finset.sum_eq_zero fun i' _ => ?_
  have : P.xi i' ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i')
  have : P.xi i' ≠ m := by omega
  simp [this]

/-- The coefficient weights `a_j = ∑ ℓ_{ξ_i + j r} h_{Q+ξ_i-ζ_y} R_y`. -/
noncomputable def spliceA (P : Profile n) (r : ℕ) (Q : ℤ) (j : ℕ) : Lambda :=
  ∑ i, ∑ y, ellAt P (P.xi i + j * r) * jtMatrix P Q i y * adjugate (jtMatrix P 0) y 0

/-- The shifted weights `b_j = ∑ ℓ_{ξ_i + j r} h_{Q+ξ_i-r-ζ_y} R_y`. -/
noncomputable def spliceB (P : Profile n) (r : ℕ) (Q : ℤ) (j : ℕ) : Lambda :=
  ∑ i, ∑ y, ellAt P (P.xi i + j * r) * hh (Q + P.xi i - r - P.zeta y)
    * adjugate (jtMatrix P 0) y 0

/-- The substituted global scalar: `σ(𝒢_Q) = ∑_j (-z)^j a_j + z ∑_j (-z)^j b_j`. -/
theorem shiftSub_globalScalar (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (Q : ℤ) :
    shiftSub r (globalScalar P Q)
      = ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (spliceA P r Q j)
        + Polynomial.X * ∑ j ∈ Finset.range (shiftBound P),
          (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (spliceB P r Q j) := by
  have hK : ∀ i y, shiftSub r (jtMatrix P Q i y)
      = Polynomial.C (jtMatrix P Q i y)
        + Polynomial.X * Polynomial.C (hh (Q + P.xi i - r - P.zeta y)) := by
    intro i y
    have := shiftSub_hh hr (Q + P.xi i - P.zeta y)
    simp only [jtMatrix, of_apply]
    rw [this, show Q + P.xi i - P.zeta y - (r : ℤ) = Q + P.xi i - r - P.zeta y by ring]
  have term : ∀ i y, shiftSub r (adjugate (jtMatrix P 0) (Fin.last n) i * jtMatrix P Q i y
        * adjugate (jtMatrix P 0) y 0)
      = ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (ellAt P (P.xi i + j * r) * jtMatrix P Q i y
            * adjugate (jtMatrix P 0) y 0)
        + Polynomial.X * ∑ j ∈ Finset.range (shiftBound P),
          (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (ellAt P (P.xi i + j * r)
            * hh (Q + P.xi i - r - P.zeta y) * adjugate (jtMatrix P 0) y 0) := by
    intro i y
    rw [map_mul, map_mul, shiftSub_adjugate_row P hr hcl, shiftSub_adjugate_col P hr hcl, hK,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  have swap3 : ∀ (F : Fin (n + 1) → Fin (n + 1) → ℕ → Polynomial Lambda),
      ∑ i, ∑ y, ∑ j ∈ Finset.range (shiftBound P), F i y j
        = ∑ j ∈ Finset.range (shiftBound P), ∑ i, ∑ y, F i y j := by
    intro F
    calc ∑ i, ∑ y, ∑ j ∈ Finset.range (shiftBound P), F i y j
        = ∑ i, ∑ j ∈ Finset.range (shiftBound P), ∑ y, F i y j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (shiftBound P), ∑ i, ∑ y, F i y j := Finset.sum_comm
  have e1 : ∑ i, ∑ y, ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (ellAt P (P.xi i + j * r) * jtMatrix P Q i y
            * adjugate (jtMatrix P 0) y 0)
      = ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (spliceA P r Q j) := by
    rw [swap3]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold spliceA
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
  have e2 : ∑ i, ∑ y, ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (ellAt P (P.xi i + j * r) * hh (Q + P.xi i - r - P.zeta y)
            * adjugate (jtMatrix P 0) y 0)
      = ∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (spliceB P r Q j) := by
    rw [swap3]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold spliceB
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
  rw [globalScalar_eq_sum, map_sum]
  calc ∑ i, shiftSub r (∑ y, adjugate (jtMatrix P 0) (Fin.last n) i * jtMatrix P Q i y
          * adjugate (jtMatrix P 0) y 0)
      = ∑ i, ∑ y, shiftSub r (adjugate (jtMatrix P 0) (Fin.last n) i * jtMatrix P Q i y
          * adjugate (jtMatrix P 0) y 0) := Finset.sum_congr rfl fun i _ => map_sum _ _ _
    _ = ∑ i, ∑ y, ((∑ j ∈ Finset.range (shiftBound P), (-(Polynomial.X : Polynomial Lambda)) ^ j *
          Polynomial.C (ellAt P (P.xi i + j * r) * jtMatrix P Q i y
            * adjugate (jtMatrix P 0) y 0))
        + Polynomial.X * ∑ j ∈ Finset.range (shiftBound P),
          (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (ellAt P (P.xi i + j * r)
            * hh (Q + P.xi i - r - P.zeta y) * adjugate (jtMatrix P 0) y 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => term i y
    _ = _ := by
      rw [← e1, ← e2]
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem label_sub_pow (P : Profile n) {r : ℕ} (hcl : ShiftClosed P r) (k : ℕ) (m : ℤ)
    (hm : ∃ i, P.xi i = m) : m - k * r < 0 ∨ ∃ i, P.xi i = m - k * r := by
  induction k with
  | zero => right; simpa using hm
  | succ k ih =>
    rcases ih with h | ⟨i, hi⟩
    · left; push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) r]
    · rcases hcl i with h | ⟨i', hi'⟩
      · left; push_cast; rw [hi] at h; linarith
      · right; push_cast; exact ⟨i', by rw [← hi', hi]; ring⟩

/-- **Closure telescope.**  If `G` vanishes except on negative integers and row labels, then
`∑_x G(x) - ∑_x G(x + r) = ∑_{b=1}^r G(b)`, sums over the row labels `x`. -/
theorem closure_telescope (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (G : ℤ → Lambda) (hG : ∀ v, G v ≠ 0 → v < 0 ∨ ∃ i, P.xi i = v) :
    (∑ i, G (P.xi i)) - ∑ i, G (P.xi i + r) = ∑ b ∈ Finset.Icc (1 : ℤ) r, G b := by
  have hS := fun i => P.xi_strictAnti.antitone (Fin.zero_le i)
  have hpos := P.xi_pos
  set S := P.xi 0 with hSdef
  have hGpos : ∀ v, 0 < v → G v ≠ 0 → ∃ i, P.xi i = v := fun v hv h => by
    rcases hG v h with h1 | h1
    · omega
    · exact h1
  have hGS : ∀ v, S < v → G v = 0 := fun v hv => by
    by_contra h
    obtain ⟨i, hi⟩ := hGpos v (by have := hpos 0; omega) h
    have := hS i; omega
  have hGr : ∀ v : ℤ, (r : ℤ) < v → G v ≠ 0 → ∃ i, P.xi i + r = v := fun v hv h => by
    obtain ⟨i, hi⟩ := hGpos v (by omega) h
    rcases hcl i with h1 | ⟨i', hi'⟩
    · omega
    · exact ⟨i', by omega⟩
  -- first sum over the integer window
  have h1 : ∑ i, G (P.xi i) = ∑ v ∈ Finset.Icc (1 : ℤ) (S + r), G v := by
    rw [← Finset.sum_image (f := G) (g := P.xi) (fun a _ b _ h => P.xi_strictAnti.injective h)]
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have := hS i; have := hpos i
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v hv hnot
      by_contra hne
      by_cases hvS : S < v
      · exact hne (hGS v hvS)
      · obtain ⟨i, hi⟩ := hGpos v (by have := Finset.mem_Icc.mp hv; omega) hne
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have h2 : ∑ i, G (P.xi i + r) = ∑ v ∈ Finset.Icc ((r : ℤ) + 1) (S + r), G v := by
    rw [← Finset.sum_image (f := G) (g := fun i => P.xi i + r)
      (fun a _ b _ h => P.xi_strictAnti.injective (by simpa using h))]
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have := hS i; have := hpos i
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v hv hnot
      by_contra hne
      have hv' := Finset.mem_Icc.mp hv
      obtain ⟨i, hi⟩ := hGr v (by omega) hne
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  rw [h1, h2]
  have hsplit : Finset.Icc (1 : ℤ) (S + r)
      = Finset.Icc (1 : ℤ) r ∪ Finset.Icc ((r : ℤ) + 1) (S + r) := by
    ext v; simp only [Finset.mem_union, Finset.mem_Icc]
    have := hpos 0
    omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro v hv hv'
    have := Finset.mem_Icc.mp hv; have := Finset.mem_Icc.mp hv'; omega)]
  ring

theorem coeff_sum_negX_pow (c : ℕ → Lambda) (B : ℕ) (hc : ∀ j, B ≤ j → c j = 0) (L : ℕ) :
    (∑ j ∈ Finset.range B, (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (c j)).coeff L
      = (-1) ^ L * c L := by
  have key : ∀ j, (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (c j)
      = Polynomial.C ((-1) ^ j * c j) * Polynomial.X ^ j := by
    intro j
    have h : (-(Polynomial.X : Polynomial Lambda)) ^ j
        = Polynomial.C ((-1 : Lambda) ^ j) * Polynomial.X ^ j := by
      have : Polynomial.C ((-1 : Lambda) ^ j) = (-1 : Polynomial Lambda) ^ j := by simp
      rw [this, ← mul_pow]; congr 1; ring
    rw [h, Polynomial.C_mul]
    ring
  simp only [key, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hL : L < B
  · rw [Finset.sum_eq_single L]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr hL) h
  · rw [hc L (by omega)]
    simp only [mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : L ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [this]

theorem spliceA_eq_zero (P : Profile n) {r : ℕ} (hr : 0 < r) (Q : ℤ) (j : ℕ)
    (hj : shiftBound P ≤ j) : spliceA P r Q j = 0 := by
  unfold spliceA
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => ?_
  have : ellAt P (P.xi i + j * r) = 0 := by
    apply ellAt_eq_zero_of_gt
    have h1 : (shiftBound P : ℤ) ≤ j := by exact_mod_cast hj
    have h2 : (j : ℤ) ≤ j * r := by nlinarith [Nat.cast_nonneg (α := ℤ) j]
    have h3 : ((shiftBound P : ℕ) : ℤ) = (P.xi 0).toNat + 1 := by simp [shiftBound]
    have := P.xi_pos i
    have := P.xi_pos 0
    omega
  simp [this]

theorem spliceB_eq_zero (P : Profile n) {r : ℕ} (hr : 0 < r) (Q : ℤ) (j : ℕ)
    (hj : shiftBound P ≤ j) : spliceB P r Q j = 0 := by
  unfold spliceB
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => ?_
  have : ellAt P (P.xi i + j * r) = 0 := by
    apply ellAt_eq_zero_of_gt
    have h1 : (shiftBound P : ℤ) ≤ j := by exact_mod_cast hj
    have h2 : (j : ℤ) ≤ j * r := by nlinarith [Nat.cast_nonneg (α := ℤ) j]
    have h3 : ((shiftBound P : ℕ) : ℤ) = (P.xi 0).toNat + 1 := by simp [shiftBound]
    have := P.xi_pos i
    have := P.xi_pos 0
    omega
  simp [this]

/-- The coefficient of `z^{L+1}` in the substituted global scalar. -/
theorem coeff_shiftSub_globalScalar (P : Profile n) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r)
    (Q : ℤ) (L : ℕ) :
    (shiftSub r (globalScalar P Q)).coeff (L + 1)
      = (-1) ^ (L + 1) * spliceA P r Q (L + 1) + (-1) ^ L * spliceB P r Q L := by
  rw [shiftSub_globalScalar P hr hcl, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    coeff_sum_negX_pow _ _ (fun j hj => spliceA_eq_zero P hr Q j hj),
    coeff_sum_negX_pow _ _ (fun j hj => spliceB_eq_zero P hr Q j hj)]

theorem ellAt_ne_zero_label (P : Profile n) {m : ℤ} (h : ellAt P m ≠ 0) : ∃ i, P.xi i = m := by
  by_contra hno
  push_neg at hno
  apply h
  unfold ellAt
  exact Finset.sum_eq_zero fun i _ => by simp [hno i]

/-- **`ph:rectangular-splice`, the substitution formula.**  Under the closure hypothesis, for every
`L`, the coefficient of `z^{L+1}` in `s_F(h_i + z h_{i-r})` is
`(-1)^L ∑_{b=1}^r ℓ_{b + L r} ∑_y R_y h_{Q + b - r - ζ_y}`, where `ℓ_m` is the cofactor at row
label `m` (zero at an absent label) and `R_y` the cofactor of the entry `(S, y)`. -/
theorem coeff_shiftSub_globalScalar_closed (P : Profile n) {r : ℕ} (hr : 0 < r)
    (hcl : ShiftClosed P r) (Q : ℤ) (L : ℕ) :
    (shiftSub r (globalScalar P Q)).coeff (L + 1)
      = (-1) ^ L * ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) *
          ∑ y, hh (Q + b - r - P.zeta y) * adjugate (jtMatrix P 0) y 0 := by
  rw [coeff_shiftSub_globalScalar P hr hcl]
  have hmain : spliceB P r Q L - spliceA P r Q (L + 1)
      = ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) *
          ∑ y, hh (Q + b - r - P.zeta y) * adjugate (jtMatrix P 0) y 0 := by
    have hy : ∀ y : Fin (n + 1),
        (∑ i, (ellAt P (P.xi i + L * r) * hh (Q + P.xi i - r - P.zeta y)))
          - ∑ i, (ellAt P (P.xi i + (L + 1 : ℕ) * r) * hh (Q + P.xi i - P.zeta y))
        = ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) * hh (Q + b - r - P.zeta y) := by
      intro y
      have := closure_telescope P hr hcl
        (fun v => ellAt P (v + L * r) * hh (Q + v - r - P.zeta y)) (by
          intro v hv
          have hne : ellAt P (v + L * r) ≠ 0 := fun h => hv (by simp [h])
          have hl := ellAt_ne_zero_label P hne
          rcases label_sub_pow P hcl L (v + L * r) hl with h | h
          · left; omega
          · right; simpa using h)
      rw [← this]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : P.xi i + (r : ℤ) + L * r = P.xi i + ((L : ℤ) + 1) * r := by ring
      have e2 : Q + (P.xi i + r) - r - P.zeta y = Q + P.xi i - P.zeta y := by ring
      rw [e1, e2]; push_cast; rfl
    unfold spliceA spliceB
    calc ∑ i, ∑ y, ellAt P (P.xi i + L * r) * hh (Q + P.xi i - r - P.zeta y)
            * adjugate (jtMatrix P 0) y 0
          - ∑ i, ∑ y, ellAt P (P.xi i + (L + 1 : ℕ) * r) * jtMatrix P Q i y
            * adjugate (jtMatrix P 0) y 0
        = ∑ y, adjugate (jtMatrix P 0) y 0 *
            ((∑ i, (ellAt P (P.xi i + L * r) * hh (Q + P.xi i - r - P.zeta y)))
              - ∑ i, (ellAt P (P.xi i + (L + 1 : ℕ) * r) * hh (Q + P.xi i - P.zeta y))) := by
          rw [Finset.sum_comm (f := fun i y => ellAt P (P.xi i + L * r)
              * hh (Q + P.xi i - r - P.zeta y) * adjugate (jtMatrix P 0) y 0),
            Finset.sum_comm (f := fun i y => ellAt P (P.xi i + (L + 1 : ℕ) * r)
              * jtMatrix P Q i y * adjugate (jtMatrix P 0) y 0),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [jtMatrix, of_apply]
            ring
      _ = ∑ y, adjugate (jtMatrix P 0) y 0 *
            ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) * hh (Q + b - r - P.zeta y) := by
          exact Finset.sum_congr rfl fun y _ => by rw [hy y]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
  rw [← hmain]
  ring

end SkewRibbonRecognition.Comparison
