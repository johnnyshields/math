/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Polarized.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.MatrixRibbon

/-!
# Polarization and reflection

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"Polarization and reflection" (`eq:class-sum`, `lem:polarized-readings`, `eq:ayb`,
`eq:inclusive`).

For cut lists `UF, UH` of weight `N` over `Λ_ℤ` (`h_j = hgen j`) with equal products
`W = R_F L_F = R_H L_H` (`Wvec`, `eq:product`): `eq:class-sum` is
`Q_F + Q_{F*} = Q_H + Q_{H*}` (`class_sum`).  The reflection `†` gives
`Q_{U*} = H_W⁻¹ Q_Uᵗ H_W` (`Qmat_rev_eq`).  With `D_a = Q_H - Q_F`, `D_b = Q_{H*} - Q_F`,
`X = D_a H_W⁻¹`, `Y = D_b H_W⁻¹`, the matrices `X, Y` are skew-symmetric with zero row and
column zero (`Xmat_skew`, `Ymat_skew`, `polarized_readings`), `B_t(D_a, D_b) = 0` for
`0 ≤ t ≤ N` and `2 ∂_t D = B_t(Σ, D)` (`inclusive_B`, `inclusive_deriv_a`, `inclusive_deriv_b`),
and `X, Y` satisfy the polarized associative Yang–Baxter identity `eq:ayb`.  The identity is
stated three ways, proved equivalent: as the vanishing, for all `0 ≤ i, j, k ≤ N`, of the
coefficient of `u^i v^j w^k` in `∑_cyc X(u,v)(Y(v,w) + Y(w,u))` (`AybPolarized`); as the
vanishing of those coefficients of the generating function (`AybGenFun`, `aybSeries`); and as
membership of `aybSeries` in `(u^{N+1}, v^{N+1}, w^{N+1})` (`AybIdeal`,
`polarized_readings_ideal`).  The tensor reading evaluates `B_p(D_a, D_b) H_W⁻¹ = 0` at
`H_W p = e_k` (`tensor_zero`, `tensor_entry`).

**Differs from the paper's route.**  The paper halves `Q_F + Q_{F*} = 2S`; the polynomial ring
`Λ_ℤ` has no `1/2`, so `eq:inclusive` is stated for `Σ = Q_F + Q_{F*}` as
`2 ∂_t D = B_t(Σ, D)`, equivalent to `∂_t D = B_t(S, D)` with `S = Σ/2`.  Correspondingly the
polarization algebra (`polar_claim`, `polar_deriv_a`, `polar_deriv_b`, `polar_zero`) proves
`2 B_t(D_a, D_b) = Φ_F - Φ_H` with `Φ_U = B_t(Q_U, Q_U) + B_t(Q_{U*}, Q_{U*})` and then cancels
the factor `2` (`lam_double_cancel`), instead of passing through `Γ_U = (Q_{U*} - Q_U)/2`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset SkewRibbonCoarsenings

section Defs

variable {K : Type*} [CommRing K] {N : ℕ}

/-- `H_W = J M_W`, a symmetric matrix. -/
def HW (W : Fin (N + 1) → K) : Mat N K := Jm * mulMat W

/-- `H_W⁻¹ = M_W⁻¹ J`, for `W₀ = 1`. -/
def HWinv (W : Fin (N + 1) → K) : Mat N K := mulMat (recipVec W) * Jm

/-- The polarized Riccati form `B_p(A₁, A₂) = A₁ M_p A₂ + A₂ M_p A₁ + [A₁, M_{A₂ p}] +
[A₂, M_{A₁ p}]`; `B_t = B_{e_t}` of `eq:inclusive`. -/
def Bmat (p : Fin (N + 1) → K) (A₁ A₂ : Mat N K) : Mat N K :=
  A₁ * mulMat p * A₂ + A₂ * mulMat p * A₁ + (A₁ * mulMat (A₂ *ᵥ p) - mulMat (A₂ *ᵥ p) * A₁) +
    (A₂ * mulMat (A₁ *ᵥ p) - mulMat (A₁ *ᵥ p) * A₂)

/-- Matrix entry with out-of-range indices read as zero. -/
def matExt (X : Mat N K) (i j : ℕ) : K :=
  if h : i < N + 1 ∧ j < N + 1 then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The coefficient of `u^i v^j w^k` in `X(u,v) Y(v,w)`. -/
def aybPC (X Y : Mat N K) (i j k : ℕ) : K :=
  ∑ b ∈ range (j + 1), matExt X i b * matExt Y (j - b) k

/-- The coefficient of `u^i v^j w^k` in `X(u,v) Y(w,u)`. -/
def aybPD (X Y : Mat N K) (i j k : ℕ) : K :=
  ∑ a ∈ range (i + 1), matExt X a j * matExt Y k (i - a)

/-- The coefficient of `u^i v^j w^k` in `∑_{cyc(u,v,w)} X(u,v) (Y(v,w) + Y(w,u))`. -/
def aybSum (X Y : Mat N K) (i j k : ℕ) : K :=
  aybPC X Y i j k + aybPC X Y j k i + aybPC X Y k i j +
    (aybPD X Y i j k + aybPD X Y j k i + aybPD X Y k i j)

/-- `eq:ayb`: the polarized associative Yang–Baxter identity modulo `(u^{N+1}, v^{N+1},
w^{N+1})`, as the vanishing of every coefficient with exponents at most `N`. -/
def AybPolarized (X Y : Mat N K) : Prop :=
  ∀ i j k : ℕ, i ≤ N → j ≤ N → k ≤ N → aybSum X Y i j k = 0

end Defs

section BAlgebra

variable {K : Type*} [CommRing K] {N : ℕ}

theorem vec_eq_sum_unitVec (x : Fin (N + 1) → K) :
    x = ∑ i, x i • (unitVec i : Fin (N + 1) → K) := by
  ext k
  simp [unitVec, Pi.single_apply, Finset.sum_apply]


theorem Bmat_comm (p : Fin (N + 1) → K) (A₁ A₂ : Mat N K) : Bmat p A₁ A₂ = Bmat p A₂ A₁ := by
  unfold Bmat; abel

theorem Bmat_add_left (p : Fin (N + 1) → K) (A A' B : Mat N K) :
    Bmat p (A + A') B = Bmat p A B + Bmat p A' B := by
  unfold Bmat
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec, mulMat_add]
  abel

theorem Bmat_sub_left (p : Fin (N + 1) → K) (A A' B : Mat N K) :
    Bmat p (A - A') B = Bmat p A B - Bmat p A' B := by
  unfold Bmat
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mulVec, mulMat_sub]
  abel

theorem Bmat_add_right (p : Fin (N + 1) → K) (A B B' : Mat N K) :
    Bmat p A (B + B') = Bmat p A B + Bmat p A B' := by
  rw [Bmat_comm, Bmat_add_left, Bmat_comm p B A, Bmat_comm p B' A]

theorem Bmat_sub_right (p : Fin (N + 1) → K) (A B B' : Mat N K) :
    Bmat p A (B - B') = Bmat p A B - Bmat p A B' := by
  rw [Bmat_comm, Bmat_sub_left, Bmat_comm p B A, Bmat_comm p B' A]

theorem Bmat_self (p : Fin (N + 1) → K) (A : Mat N K) :
    Bmat p A A = (A * mulMat p * A + (A * mulMat (A *ᵥ p) - mulMat (A *ᵥ p) * A)) +
      (A * mulMat p * A + (A * mulMat (A *ᵥ p) - mulMat (A *ᵥ p) * A)) := by
  unfold Bmat; abel

theorem Bmat_add_p (p q : Fin (N + 1) → K) (A₁ A₂ : Mat N K) :
    Bmat (p + q) A₁ A₂ = Bmat p A₁ A₂ + Bmat q A₁ A₂ := by
  unfold Bmat
  simp only [mulMat_add, Matrix.mulVec_add, Matrix.add_mul, Matrix.mul_add]
  abel

theorem Bmat_smul_p (c : K) (p : Fin (N + 1) → K) (A₁ A₂ : Mat N K) :
    Bmat (c • p) A₁ A₂ = c • Bmat p A₁ A₂ := by
  unfold Bmat
  simp only [mulMat_smul, Matrix.mulVec_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_sub]

/-- `B_p` is linear in `p`, so it is determined by the `B_{e_t}`. -/
theorem Bmat_eq_sum (p : Fin (N + 1) → K) (A₁ A₂ : Mat N K) :
    Bmat p A₁ A₂ = ∑ t : Fin (N + 1), p t • Bmat (unitVec t) A₁ A₂ := by
  let L : (Fin (N + 1) → K) →ₗ[K] Mat N K :=
    { toFun := fun q => Bmat q A₁ A₂
      map_add' := fun q q' => Bmat_add_p q q' A₁ A₂
      map_smul' := fun c q => Bmat_smul_p c q A₁ A₂ }
  have h : L p = ∑ t : Fin (N + 1), p t • L (unitVec t) := by
    conv_lhs => rw [vec_eq_sum_unitVec p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => map_smul L (p t) (unitVec t)
  exact h

/-- `2 (∂_t Q' - ∂_t Q) = B_p(Q + Q', Q' - Q)` from the two Riccati equations
`B_p(Q, Q) = D Q + D Q`, `D` additive. -/
theorem polar_claim (p : Fin (N + 1) → K) (Dv : Mat N K →+ Mat N K) {a a' : Mat N K}
    (ha : Bmat p a a = Dv a + Dv a) (ha' : Bmat p a' a' = Dv a' + Dv a') :
    Dv (a' - a) + Dv (a' - a) = Bmat p (a + a') (a' - a) := by
  rw [Bmat_sub_right, Bmat_add_left, Bmat_add_left, Bmat_comm p a' a, ha, ha', map_sub]
  abel

variable (p : Fin (N + 1) → K) (Dv : Mat N K →+ Mat N K) {a a' b b' : Mat N K}

theorem polar_deriv_a (hS : a + a' = b + b') (h2 : ∀ M M' : Mat N K, M + M = M' + M' → M = M')
    (ha : Bmat p a a = Dv a + Dv a) (ha' : Bmat p a' a' = Dv a' + Dv a')
    (hb : Bmat p b b = Dv b + Dv b) (hb' : Bmat p b' b' = Dv b' + Dv b') :
    Dv (b - a) + Dv (b - a) = Bmat p (a + a') (b - a) := by
  apply h2
  have e1 := polar_claim p Dv ha ha'
  have e2 : Dv (b' - b) + Dv (b' - b) = Bmat p (a + a') (b' - b) := by
    rw [hS]; exact polar_claim p Dv hb hb'
  have ha'e : a' = b + b' - a := by rw [← hS]; abel
  have hD : (b - a) + (b - a) = (a' - a) - (b' - b) := by rw [ha'e]; abel
  calc (Dv (b - a) + Dv (b - a)) + (Dv (b - a) + Dv (b - a))
      = Dv ((b - a) + (b - a)) + Dv ((b - a) + (b - a)) := by rw [map_add]
    _ = Dv ((a' - a) - (b' - b)) + Dv ((a' - a) - (b' - b)) := by rw [hD]
    _ = (Dv (a' - a) + Dv (a' - a)) - (Dv (b' - b) + Dv (b' - b)) := by rw [map_sub]; abel
    _ = Bmat p (a + a') (a' - a) - Bmat p (a + a') (b' - b) := by rw [e1, e2]
    _ = Bmat p (a + a') ((a' - a) - (b' - b)) := (Bmat_sub_right _ _ _ _).symm
    _ = Bmat p (a + a') ((b - a) + (b - a)) := by rw [hD]
    _ = _ := Bmat_add_right _ _ _ _

theorem polar_deriv_b (hS : a + a' = b + b') (h2 : ∀ M M' : Mat N K, M + M = M' + M' → M = M')
    (ha : Bmat p a a = Dv a + Dv a) (ha' : Bmat p a' a' = Dv a' + Dv a')
    (hb : Bmat p b b = Dv b + Dv b) (hb' : Bmat p b' b' = Dv b' + Dv b') :
    Dv (b' - a) + Dv (b' - a) = Bmat p (a + a') (b' - a) := by
  apply h2
  have e1 := polar_claim p Dv ha ha'
  have e2 : Dv (b' - b) + Dv (b' - b) = Bmat p (a + a') (b' - b) := by
    rw [hS]; exact polar_claim p Dv hb hb'
  have ha'e : a' = b + b' - a := by rw [← hS]; abel
  have hD : (b' - a) + (b' - a) = (a' - a) + (b' - b) := by rw [ha'e]; abel
  calc (Dv (b' - a) + Dv (b' - a)) + (Dv (b' - a) + Dv (b' - a))
      = Dv ((b' - a) + (b' - a)) + Dv ((b' - a) + (b' - a)) := by rw [map_add]
    _ = Dv ((a' - a) + (b' - b)) + Dv ((a' - a) + (b' - b)) := by rw [hD]
    _ = (Dv (a' - a) + Dv (a' - a)) + (Dv (b' - b) + Dv (b' - b)) := by rw [map_add]; abel
    _ = Bmat p (a + a') (a' - a) + Bmat p (a + a') (b' - b) := by rw [e1, e2]
    _ = Bmat p (a + a') ((a' - a) + (b' - b)) := (Bmat_add_right _ _ _ _).symm
    _ = Bmat p (a + a') ((b' - a) + (b' - a)) := by rw [hD]
    _ = _ := Bmat_add_right _ _ _ _

theorem polar_zero (hS : a + a' = b + b') (h2 : ∀ M M' : Mat N K, M + M = M' + M' → M = M')
    (ha : Bmat p a a = Dv a + Dv a) (ha' : Bmat p a' a' = Dv a' + Dv a')
    (hb : Bmat p b b = Dv b + Dv b) (hb' : Bmat p b' b' = Dv b' + Dv b') :
    Bmat p (b - a) (b' - a) = 0 := by
  have key : Bmat p (b - a) (b' - a) + Bmat p (b - a) (b' - a) =
      (Bmat p a a + Bmat p a' a') - (Bmat p b b + Bmat p b' b') := by
    have hb'e : b' = a + a' - b := by rw [hS]; abel
    subst hb'e
    simp only [Bmat_sub_left, Bmat_sub_right, Bmat_add_left, Bmat_add_right, Bmat_comm p a' a,
      Bmat_comm p b a, Bmat_comm p b a']
    abel
  have hD : Dv a + Dv a' = Dv b + Dv b' := by rw [← map_add, ← map_add, hS]
  apply h2
  rw [key, ha, ha', hb, hb', add_zero]
  calc Dv a + Dv a + (Dv a' + Dv a') - (Dv b + Dv b + (Dv b' + Dv b'))
      = (Dv a + Dv a') + (Dv a + Dv a') - ((Dv b + Dv b') + (Dv b + Dv b')) := by abel
    _ = 0 := by rw [hD]; abel

end BAlgebra

section Tensor

variable {K : Type*} [CommRing K] {N : ℕ}

theorem matExt_fin (X : Mat N K) (i j : Fin (N + 1)) : matExt X i j = X i j := by
  simp [matExt, i.isLt, j.isLt]

theorem matExt_skew {X : Mat N K} (hX : Xᵀ = -X) (i j : ℕ) : matExt X j i = - matExt X i j := by
  unfold matExt
  by_cases h : i < N + 1 ∧ j < N + 1
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]
    have := congrFun (congrFun hX ⟨i, h.1⟩) ⟨j, h.2⟩
    simpa using this
  · rw [dite_eq_right h, dite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), neg_zero]

theorem sum_fin_range_le (F : ℕ → K) {m n : ℕ} (hm : m ≤ n) (h0 : ∀ r, m < r → F r = 0) :
    ∑ r : Fin (n + 1), F r = ∑ r ∈ range (m + 1), F r := by
  rw [Fin.sum_univ_eq_sum_range (fun r => F r) (n + 1)]
  exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    (fun r hr hr' => h0 r (by simp at hr hr'; omega))).symm

/-- Hankel matrix `(q_{r+s})_{r,s}` of a coefficient column; out-of-range entries are zero. -/
def hankMat (q : Fin (N + 1) → K) : Mat N K := Matrix.of fun r s => serExt q (r + s)

theorem mul_mulMat_transpose_apply (A : Mat N K) (v : Fin (N + 1) → K) (i j : Fin (N + 1)) :
    (A * (mulMat v)ᵀ) i j = ∑ r ∈ range ((j : ℕ) + 1), matExt A i r * serExt v (j - r) := by
  rw [Matrix.mul_apply]
  let F : ℕ → K := fun r => matExt A i r * (if r ≤ (j : ℕ) then serExt v (j - r) else 0)
  have h1 : ∀ r : Fin (N + 1), A i r * (mulMat v)ᵀ r j = F r := by
    intro r
    simp only [F, Matrix.transpose_apply, mulMat_apply, matExt_fin]
    by_cases h : (r : ℕ) ≤ j
    · rw [ite_eq_left h, ite_eq_left h, serExt_of_lt v (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [Finset.sum_congr rfl (fun r _ => h1 r), sum_fin_range_le F (m := j) (n := N)
    (by have := j.isLt; omega) (fun r hr => by
      simp only [F]; rw [ite_eq_right (by omega), mul_zero])]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [F]
  rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hr)]

theorem mulMat_mul_apply (v : Fin (N + 1) → K) (A : Mat N K) (i j : Fin (N + 1)) :
    (mulMat v * A) i j = ∑ a ∈ range ((i : ℕ) + 1), serExt v (i - a) * matExt A a j := by
  rw [Matrix.mul_apply]
  let F : ℕ → K := fun a => (if a ≤ (i : ℕ) then serExt v (i - a) else 0) * matExt A a j
  have h1 : ∀ a : Fin (N + 1), mulMat v i a * A a j = F a := by
    intro a
    simp only [F, mulMat_apply, matExt_fin]
    by_cases h : (a : ℕ) ≤ i
    · rw [ite_eq_left h, ite_eq_left h, serExt_of_lt v (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), sum_fin_range_le F (m := i) (n := N)
    (by have := i.isLt; omega) (fun r hr => by
      simp only [F]; rw [ite_eq_right (by omega), zero_mul])]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [F]
  rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using ha)]

theorem serExt_unitVec (k : Fin (N + 1)) (m : ℕ) :
    serExt (unitVec k : Fin (N + 1) → K) m = if m = k then 1 else 0 := by
  unfold serExt
  by_cases h : m < N + 1
  · rw [dite_eq_left h]
    simp only [unitVec, Pi.single_apply]
    by_cases hm : m = k
    · rw [ite_eq_left hm, ite_eq_left]; exact Fin.ext hm
    · rw [ite_eq_right hm, ite_eq_right]; intro h'; exact hm (by simpa using congrArg Fin.val h')
  · rw [dite_eq_right h, ite_eq_right]; have := k.isLt; omega

theorem mul_hank_mul_apply (A B : Mat N K) (k i j : Fin (N + 1)) :
    (A * hankMat (unitVec k : Fin (N + 1) → K) * B) i j =
      ∑ a ∈ range ((k : ℕ) + 1), matExt A i a * matExt B (k - a) j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h0 : ∀ r : Fin (N + 1), (hankMat (unitVec k : Fin (N + 1) → K) * B) r j =
      if (r : ℕ) ≤ k then matExt B (k - r) j else 0 := by
    intro r
    rw [Matrix.mul_apply]
    by_cases h : (r : ℕ) ≤ k
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨(k : ℕ) - r, by omega⟩ : Fin (N + 1))]
      · simp only [hankMat, Matrix.of_apply, serExt_unitVec]
        rw [ite_eq_left (by show (r : ℕ) + ((k : ℕ) - r) = k; omega), one_mul]
        unfold matExt
        rw [dite_eq_left ⟨by omega, j.isLt⟩]
      · intro s _ hs
        simp only [hankMat, Matrix.of_apply, serExt_unitVec]
        rw [ite_eq_right, zero_mul]
        intro h'; apply hs; ext; simp; omega
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro s _
      simp only [hankMat, Matrix.of_apply, serExt_unitVec]
      rw [ite_eq_right (by omega), zero_mul]
  let F : ℕ → K := fun r => matExt A i r * (if r ≤ (k : ℕ) then matExt B (k - r) j else 0)
  have h1 : ∀ r : Fin (N + 1), A i r * (hankMat (unitVec k : Fin (N + 1) → K) * B) r j = F r := by
    intro r
    simp only [F, h0, matExt_fin]
  rw [Finset.sum_congr rfl (fun r _ => h1 r), sum_fin_range_le F (m := k) (n := N)
    (by have := k.isLt; omega) (fun r hr => by
      simp only [F]; rw [ite_eq_right (by omega), mul_zero])]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [F]
  rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hr)]

theorem serExt_mulVec_unitVec (Y : Mat N K) (k : Fin (N + 1)) (m : ℕ) :
    serExt (Y *ᵥ unitVec k) m = matExt Y m k := by
  unfold serExt matExt
  by_cases h : m < N + 1
  · rw [dite_eq_left h, dite_eq_left ⟨h, k.isLt⟩, unitVec, Matrix.mulVec_single_one]; rfl
  · rw [dite_eq_right h, dite_eq_right (fun h' => h h'.1)]

theorem sum_range_succ_reflect (f : ℕ → K) (m : ℕ) :
    ∑ a ∈ range (m + 1), f (m - a) = ∑ a ∈ range (m + 1), f a := by
  have := Finset.sum_range_reflect f (m + 1)
  simpa using this

/-- The `(i, j)` entry of the tensor expression of `eq:inclusive` at `q = e_k` is the
coefficient of `u^i v^j w^k` in the cyclic sum of `eq:ayb`, for skew-symmetric `X, Y`. -/
theorem tensor_entry (X Y : Mat N K) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (i j k : Fin (N + 1)) :
    (X * hankMat (unitVec k : Fin (N + 1) → K) * Y + Y * hankMat (unitVec k : Fin (N + 1) → K) * X +
      (X * (mulMat (Y *ᵥ unitVec k))ᵀ - mulMat (Y *ᵥ unitVec k) * X) +
      (Y * (mulMat (X *ᵥ unitVec k))ᵀ - mulMat (X *ᵥ unitVec k) * Y)) i j =
      aybSum X Y i j k := by
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [mul_hank_mul_apply, mul_hank_mul_apply, mul_mulMat_transpose_apply, mulMat_mul_apply,
    mul_mulMat_transpose_apply, mulMat_mul_apply]
  simp only [serExt_mulVec_unitVec]
  have sk := fun (Z : Mat N K) (hZ : Zᵀ = -Z) (a b : ℕ) => matExt_skew hZ a b
  have s1 : ∑ a ∈ range ((k : ℕ) + 1), matExt X i a * matExt Y (k - a) j = aybPD X Y k i j := by
    unfold aybPD
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sk X hX i a, sk Y hY (k - a) j]; ring
  have s2 : ∑ a ∈ range ((k : ℕ) + 1), matExt Y i a * matExt X (k - a) j = aybPC X Y j k i := by
    unfold aybPC
    rw [← sum_range_succ_reflect (fun a => matExt Y i a * matExt X (k - a) j) k]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbk : b ≤ k := by simpa [Nat.lt_succ_iff] using hb
    have e : (k : ℕ) - ((k : ℕ) - b) = b := by omega
    rw [e, sk Y hY (k - b) i, sk X hX j b]; ring
  have s3 : ∑ r ∈ range ((j : ℕ) + 1), matExt X i r * matExt Y (j - r) k = aybPC X Y i j k := by
    unfold aybPC; rfl
  have s4 : ∑ a ∈ range ((i : ℕ) + 1), matExt Y (i - a) k * matExt X a j = -aybPD X Y i j k := by
    unfold aybPD
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sk Y hY (i - a) k]; ring
  have s5 : ∑ r ∈ range ((j : ℕ) + 1), matExt Y i r * matExt X (j - r) k = aybPD X Y j k i := by
    unfold aybPD
    rw [← sum_range_succ_reflect (fun r => matExt Y i r * matExt X (j - r) k) j]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haj : a ≤ j := by simpa [Nat.lt_succ_iff] using ha
    have e : (j : ℕ) - ((j : ℕ) - a) = a := by omega
    rw [e]; ring
  have s6 : ∑ a ∈ range ((i : ℕ) + 1), matExt X (i - a) k * matExt Y a j = -aybPC X Y k i j := by
    unfold aybPC
    rw [← sum_range_succ_reflect (fun a => matExt X (i - a) k * matExt Y a j) i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbi : b ≤ i := by simpa [Nat.lt_succ_iff] using hb
    have e : (i : ℕ) - ((i : ℕ) - b) = b := by omega
    rw [e, sk X hX k b]; ring
  rw [s1, s2, s3, s4, s5, s6]
  unfold aybSum
  abel

theorem HW_mul_mulMat (W p : Fin (N + 1) → K) : HW W * mulMat p = hankMat (HW W *ᵥ p) := by
  have hq : HW W *ᵥ p = fun m => serMul W p m.rev := by
    unfold HW
    rw [← Matrix.mulVec_mulVec, Jm_mulVec]
    rfl
  ext i j
  unfold HW
  rw [Matrix.mul_assoc, mulMat_mul, Jm_mul_apply]
  change _ = serExt (HW W *ᵥ p) (i + j)
  rw [hq]
  unfold serExt
  by_cases h : (i : ℕ) + j < N + 1
  · rw [dite_eq_left h, mulMat_apply, ite_eq_left (by simp; omega)]
    congr 1
    ext; simp; omega
  · rw [dite_eq_right h, mulMat_apply, ite_eq_right (by simp; omega)]

theorem HW_mulMat_HWinv {W : Fin (N + 1) → K} (hW : W 0 = 1) (f : Fin (N + 1) → K) :
    HW W * mulMat f * HWinv W = (mulMat f)ᵀ := by
  unfold HW HWinv
  rw [mulMat_transpose]
  calc (Jm : Mat N K) * mulMat W * mulMat f * (mulMat (recipVec W) * Jm)
      = Jm * mulMat f * (mulMat W * mulMat (recipVec W)) * Jm := by
        rw [Matrix.mul_assoc Jm (mulMat W) (mulMat f), mulMat_comm W f]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mulMat_recipVec hW, Matrix.mul_one]

theorem Bmat_conj {H Hi : Mat N K} (h : H * Hi = 1) (p : Fin (N + 1) → K) (X Y : Mat N K) :
    Bmat p (X * H) (Y * H) * Hi =
      X * (H * mulMat p) * Y + Y * (H * mulMat p) * X +
        (X * (H * mulMat (Y *ᵥ (H *ᵥ p)) * Hi) - mulMat (Y *ᵥ (H *ᵥ p)) * X) +
        (Y * (H * mulMat (X *ᵥ (H *ᵥ p)) * Hi) - mulMat (X *ᵥ (H *ᵥ p)) * Y) := by
  unfold Bmat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.mul_one]

end Tensor

section GenFun

open MvPolynomial

variable {K : Type*} [CommRing K] {N : ℕ}

/-- The generating function `X(a, b) = ∑_{i,j=0}^N X_{ij} a^i b^j` in the variables
`u = x₀`, `v = x₁`, `w = x₂` of `MvPolynomial (Fin 3) K`. -/
noncomputable def genFun (X : Mat N K) (a b : Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
    monomial (Finsupp.single a i + Finsupp.single b j) (matExt X i j)

/-- The left side of `eq:ayb`: `∑_{cyc(u,v,w)} X(u,v) (Y(v,w) + Y(w,u))`. -/
noncomputable def aybSeries (X Y : Mat N K) : MvPolynomial (Fin 3) K :=
  genFun X 0 1 * (genFun Y 1 2 + genFun Y 2 0) + genFun X 1 2 * (genFun Y 2 0 + genFun Y 0 1) +
    genFun X 2 0 * (genFun Y 0 1 + genFun Y 1 2)

/-- `eq:ayb` as a statement about generating functions: the series `aybSeries X Y` lies in the
ideal generated by `u^{N+1}, v^{N+1}, w^{N+1}`. -/
def AybIdeal (X Y : Mat N K) : Prop :=
  aybSeries X Y ∈
    Ideal.span (Set.range fun c : Fin 3 => (MvPolynomial.X c : MvPolynomial (Fin 3) K) ^ (N + 1))

theorem coeff_genFun_mul (X Y : Mat N K) (a b c d : Fin 3) (m : Fin 3 →₀ ℕ) :
    (genFun X a b * genFun Y c d).coeff m =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        if (Finsupp.single a i + Finsupp.single b j) + (Finsupp.single c k + Finsupp.single d l) = m
        then matExt X i j * matExt Y k l else 0 := by
  unfold genFun
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]

theorem fin3_cover (a b c x : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  revert a b c x; decide

theorem cond_PC (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (m : Fin 3 →₀ ℕ)
    (i j k l : ℕ) :
    (Finsupp.single a i + Finsupp.single b j) + (Finsupp.single b k + Finsupp.single c l) = m ↔
      i = m a ∧ j + k = m b ∧ l = m c := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    have hc := DFunLike.congr_fun h c
    simp only [Finsupp.add_apply, Finsupp.single_apply] at ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using ha
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using hb
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using hc
  · rintro ⟨h1, h2, h3⟩
    ext x
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    rcases fin3_cover a b c x hab hbc hac with rfl | rfl | rfl
    · simp [hab.symm, hac.symm, h1]
    · simp [hab, hbc.symm]; omega
    · simp [hbc, hac, h3]

theorem cond_PD (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (m : Fin 3 →₀ ℕ)
    (i j k l : ℕ) :
    (Finsupp.single a i + Finsupp.single b j) + (Finsupp.single c k + Finsupp.single a l) = m ↔
      i + l = m a ∧ j = m b ∧ k = m c := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    have hc := DFunLike.congr_fun h c
    simp only [Finsupp.add_apply, Finsupp.single_apply] at ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using ha
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using hb
    · simpa [hab, hab.symm, hbc, hbc.symm, hac, hac.symm] using hc
  · rintro ⟨h1, h2, h3⟩
    ext x
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    rcases fin3_cover a b c x hab hbc hac with rfl | rfl | rfl
    · simp [hab.symm, hac.symm]; omega
    · simp [hab, hbc.symm, h2]
    · simp [hbc, hac, h3]

theorem sum_range_ite_le (g : ℕ → K) {B n : ℕ} (hB : B ≤ n) :
    ∑ j ∈ range (n + 1), (if j ≤ B then g j else 0) = ∑ j ∈ range (B + 1), g j := by
  have h := Finset.sum_subset (s₁ := range (B + 1)) (s₂ := range (n + 1))
    (Finset.range_subset_range.2 (by omega)) (f := fun j => if j ≤ B then g j else 0)
    (fun j _ hj => by simp at hj; rw [ite_eq_right (by omega)])
  rw [← h]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)

theorem sum4_PC (X Y : Mat N K) {A B C : ℕ} (hA : A ≤ N) (hB : B ≤ N) (hC : C ≤ N) :
    ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if i = A ∧ j + k = B ∧ l = C then matExt X i j * matExt Y k l else 0) =
      aybPC X Y A B C := by
  have hAr : A ∈ range (N + 1) := Finset.mem_range.2 (by omega)
  have hCr : C ∈ range (N + 1) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_eq_single A]
  · have h1 : ∀ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        (if A = A ∧ j + k = B ∧ l = C then matExt X A j * matExt Y k l else 0) =
        if j ≤ B then matExt X A j * matExt Y (B - j) C else 0 := by
      intro j _
      have e1 : ∀ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
          (if A = A ∧ j + k = B ∧ l = C then matExt X A j * matExt Y k l else 0) =
          if j + k = B then matExt X A j * matExt Y k C else 0 := by
        intro k _
        rw [Finset.sum_eq_single C]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd hCr h
      rw [Finset.sum_congr rfl e1]
      by_cases hjB : j ≤ B
      · rw [Finset.sum_eq_single (B - j)]
        · rw [ite_eq_left (by omega), ite_eq_left hjB]
        · intro k _ hk; rw [ite_eq_right (by omega)]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · rw [ite_eq_right hjB]
        exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl h1, sum_range_ite_le (fun j => matExt X A j * matExt Y (B - j) C) hB]
    rfl
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (fun h => hi h.1)]
  · intro h; exact absurd hAr h

theorem sum4_PD (X Y : Mat N K) {A B C : ℕ} (hA : A ≤ N) (hB : B ≤ N) (hC : C ≤ N) :
    ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if i + l = A ∧ j = B ∧ k = C then matExt X i j * matExt Y k l else 0) =
      aybPD X Y A B C := by
  have hBr : B ∈ range (N + 1) := Finset.mem_range.2 (by omega)
  have hCr : C ∈ range (N + 1) := Finset.mem_range.2 (by omega)
  have h1 : ∀ i ∈ range (N + 1), ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if i + l = A ∧ j = B ∧ k = C then matExt X i j * matExt Y k l else 0) =
      if i ≤ A then matExt X i B * matExt Y C (A - i) else 0 := by
    intro i _
    rw [Finset.sum_eq_single B]
    · rw [Finset.sum_eq_single C]
      · by_cases hiA : i ≤ A
        · rw [Finset.sum_eq_single (A - i)]
          · rw [ite_eq_left (by omega), ite_eq_left hiA]
          · intro l _ hl; rw [ite_eq_right (by omega)]
          · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
        · rw [ite_eq_right hiA]
          exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega)]
      · intro k _ hk
        exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (fun h => hk h.2.2)]
      · intro h; exact absurd hCr h
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        rw [ite_eq_right (fun h => hj h.2.1)]
    · intro h; exact absurd hBr h
  rw [Finset.sum_congr rfl h1, sum_range_ite_le (fun i => matExt X i B * matExt Y C (A - i)) hA]
  rfl

theorem coeff_prod_PC (X Y : Mat N K) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (m : Fin 3 →₀ ℕ) (hm : ∀ x, m x ≤ N) :
    (genFun X a b * genFun Y b c).coeff m = aybPC X Y (m a) (m b) (m c) := by
  rw [coeff_genFun_mul]
  simp only [cond_PC a b c hab hbc hac m]
  exact sum4_PC X Y (hm a) (hm b) (hm c)

theorem coeff_prod_PD (X Y : Mat N K) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (m : Fin 3 →₀ ℕ) (hm : ∀ x, m x ≤ N) :
    (genFun X a b * genFun Y c a).coeff m = aybPD X Y (m a) (m b) (m c) := by
  rw [coeff_genFun_mul]
  simp only [cond_PD a b c hab hbc hac m]
  exact sum4_PD X Y (hm a) (hm b) (hm c)

/-- The coefficient of `u^i v^j w^k` (`i, j, k ≤ N`) in the left side of `eq:ayb` is `aybSum`. -/
theorem coeff_aybSeries (X Y : Mat N K) (m : Fin 3 →₀ ℕ) (hm : ∀ x, m x ≤ N) :
    (aybSeries X Y).coeff m = aybSum X Y (m 0) (m 1) (m 2) := by
  unfold aybSeries
  simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_prod_PC X Y (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) m hm,
    coeff_prod_PD X Y (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) m hm,
    coeff_prod_PC X Y (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) m hm,
    coeff_prod_PD X Y (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) m hm,
    coeff_prod_PC X Y (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide) m hm,
    coeff_prod_PD X Y (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide) m hm]
  unfold aybSum
  abel

/-- `eq:ayb` read coefficientwise on monomials `u^i v^j w^k` with `i, j, k ≤ N`. -/
def AybGenFun (X Y : Mat N K) : Prop :=
  ∀ m : Fin 3 →₀ ℕ, (∀ x, m x ≤ N) → (aybSeries X Y).coeff m = 0

/-- Bridge: the coefficient sums `AybPolarized` are the generating-function identity. -/
theorem aybPolarized_iff_genFun (X Y : Mat N K) : AybPolarized X Y ↔ AybGenFun X Y := by
  constructor
  · intro h m hm
    rw [coeff_aybSeries X Y m hm]
    exact h (m 0) (m 1) (m 2) (hm 0) (hm 1) (hm 2)
  · intro h i j k hi hj hk
    have hm : ∀ x : Fin 3, ((Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k :
        Fin 3 →₀ ℕ) x) ≤ N := by
      intro x
      fin_cases x <;> simp <;> omega
    have := h _ hm
    rw [coeff_aybSeries X Y _ hm] at this
    simpa [Finsupp.single_apply] using this

/-- Bridge: the generating-function identity is membership in `(u^{N+1}, v^{N+1}, w^{N+1})`. -/
theorem aybGenFun_iff_ideal (X Y : Mat N K) : AybGenFun X Y ↔ AybIdeal X Y := by
  have hI : Ideal.span (Set.range fun c : Fin 3 => (MvPolynomial.X c : MvPolynomial (Fin 3) K) ^
      (N + 1)) = Ideal.span ((fun s => monomial s (1 : K)) ''
        Set.range fun c : Fin 3 => Finsupp.single c (N + 1)) := by
    rw [← Set.range_comp]
    simp [Function.comp_def, X_pow_eq_monomial]
  unfold AybIdeal
  rw [hI, mem_ideal_span_monomial_image]
  constructor
  · intro h xi hxi
    by_contra hno
    push Not at hno
    have hle : ∀ c, xi c ≤ N := by
      intro c
      by_contra hc
      exact hno (Finsupp.single c (N + 1)) ⟨c, rfl⟩ (Finsupp.single_le_iff.2 (by omega))
    exact (MvPolynomial.mem_support_iff.1 hxi) (h xi hle)
  · intro h m hm
    by_contra hne
    obtain ⟨si, ⟨c, rfl⟩, hle⟩ := h m (MvPolynomial.mem_support_iff.2 hne)
    have := Finsupp.single_le_iff.1 hle
    have := hm c
    omega

end GenFun

section Setting

variable {N : ℕ}

/-- `W = R_U L_U`, the product of `eq:product`. -/
noncomputable def Wvec (U : CutList N) : Fin (N + 1) → Lam :=
  serMul (Rvec hgen U) (Lvec hgen U)

/-- `D_a = Q_H - Q_F`. -/
noncomputable def Dmat (UF UH : CutList N) : Mat N Lam := Qmat hgen UH - Qmat hgen UF

/-- `D_b = Q_{H*} - Q_F`. -/
noncomputable def Dmatb (UF UH : CutList N) : Mat N Lam := Qmat hgen UH.rev - Qmat hgen UF

/-- `X = D_a H_W⁻¹`. -/
noncomputable def Xmat (UF UH : CutList N) : Mat N Lam := Dmat UF UH * HWinv (Wvec UF)

/-- `Y = D_b H_W⁻¹`. -/
noncomputable def Ymat (UF UH : CutList N) : Mat N Lam := Dmatb UF UH * HWinv (Wvec UF)

variable (UF UH : CutList N)

theorem serMul_four {K : Type*} [CommRing K] (a b c d : Fin (N + 1) → K) :
    serMul (serMul a b) (serMul c d) = serMul (serMul a c) (serMul b d) := by
  rw [serMul_assoc, ← serMul_assoc b c d, serMul_comm b c, serMul_assoc c b d,
    ← serMul_assoc a c]

theorem recipVec_serMul {K : Type*} [CommRing K] {u v : Fin (N + 1) → K} (hu : u 0 = 1)
    (hv : v 0 = 1) : recipVec (serMul u v) = serMul (recipVec u) (recipVec v) := by
  have hw : serMul u v 0 = 1 := by rw [serMul_zero_coeff, hu, hv, one_mul]
  apply serMul_cancel_left hw
  rw [serMul_recipVec hw, serMul_four, serMul_recipVec hu, serMul_recipVec hv,
    serMul_unitVec_zero_left]

/-- The reflection formula `Q_{U*} = H_W⁻¹ Q_Uᵗ H_W`, `W = R_U L_U` (proof of
`lem:polarized-readings`). -/
theorem Qmat_rev_eq {K : Type*} [CommRing K] {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    Qmat h U.rev =
      HWinv (serMul (Rvec h U) (Lvec h U)) * (Qmat h U)ᵀ * HW (serMul (Rvec h U) (Lvec h U)) := by
  have hR := Rvec_zero h U
  have hR' := Rvec_zero h U.rev
  have hRL : (Lvec h U) = Rvec h U.rev := rfl
  have hJ : Jm * (Qmat h U)ᵀ * Jm = dag (Qmat h U) := (dag_eq _).symm
  have hdag : dag (Qmat h U) =
      mulMat (Rvec h U) * Pmat h U.rev * mulMat (recipVec (Rvec h U)) := by
    unfold Qmat
    rw [dag_mul, dag_mul, dag_mulMat, dag_mulMat, Pmat_rev h h0, Matrix.mul_assoc]
  have e1 : HWinv (serMul (Rvec h U) (Lvec h U)) * (Qmat h U)ᵀ * HW (serMul (Rvec h U) (Lvec h U))
      = mulMat (recipVec (serMul (Rvec h U) (Lvec h U))) * (Jm * (Qmat h U)ᵀ * Jm) *
        mulMat (serMul (Rvec h U) (Lvec h U)) := by
    unfold HWinv HW
    simp only [Matrix.mul_assoc]
  rw [e1, hJ, hdag, hRL, recipVec_serMul hR hR', mulMat_serMul, mulMat_serMul,
    mulMat_comm (recipVec (Rvec h U)) (recipVec (Rvec h U.rev))]
  have hA : mulMat (recipVec (Rvec h U)) * mulMat (Rvec h U) = (1 : Mat N K) :=
    gauge_inv_mul_mulMat (Rvec h U) hR
  calc Qmat h U.rev
      = mulMat (recipVec (Rvec h U.rev)) * Pmat h U.rev * mulMat (Rvec h U.rev) := rfl
    _ = mulMat (recipVec (Rvec h U.rev)) *
        (mulMat (recipVec (Rvec h U)) * mulMat (Rvec h U)) * Pmat h U.rev *
        (mulMat (recipVec (Rvec h U)) * mulMat (Rvec h U)) * mulMat (Rvec h U.rev) := by
        rw [hA]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem serMul_logder {K : Type*} [CommRing K] (R R' q q' : Fin (N + 1) → K) :
    serMul (serMul R q) R' + serMul R (serMul R' q') = serMul (serMul R R') (q + q') := by
  rw [serMul_add_right, serMul_assoc, serMul_comm q R', ← serMul_assoc, ← serMul_assoc R R' q']

/-- Logarithmic derivative of `W = R_U L_U`: `∂_t W = W (Q_U + Q_{U*}) e_t`, `1 ≤ t < N`
(`eq:riccati` and `eq:product`). -/
theorem vecDerivative_Wvec (U : CutList N) {t : ℕ} (ht0 : 0 < t) (htN : t < N) :
    vecDerivative (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam) (Wvec U) =
      serMul (Wvec U) ((Qmat hgen U + Qmat hgen U.rev) *ᵥ unitVec ⟨t, by omega⟩) := by
  have hd : CoordDeriv (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam) hgen N t :=
    (coordDerivFull_hgen ht0 N).coord
  have h1 := vecDerivative_serMul (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam)
    (Rvec hgen U) (Rvec hgen U.rev)
  rw [deriv_Rvec_eq_serMul hgen_zero U htN hd, deriv_Rvec_eq_serMul hgen_zero U.rev htN hd] at h1
  change vecDerivative _ (serMul (Rvec hgen U) (Rvec hgen U.rev)) = serMul (serMul _ _) _
  rw [h1, Matrix.add_mulVec, serMul_logder]
  rfl

/-- Columns `1, …, N - 1` of `eq:class-sum`. -/
theorem class_sum_col (hW : Wvec UF = Wvec UH) {t : ℕ} (ht0 : 0 < t) (htN : t < N) :
    (Qmat hgen UF + Qmat hgen UF.rev) *ᵥ unitVec ⟨t, by omega⟩ =
      (Qmat hgen UH + Qmat hgen UH.rev) *ᵥ unitVec ⟨t, by omega⟩ := by
  have h0 : Wvec UF 0 = 1 := by
    unfold Wvec Lvec
    rw [serMul_zero_coeff, Rvec_zero, Rvec_zero, one_mul]
  apply serMul_cancel_left h0
  rw [← vecDerivative_Wvec UF ht0 htN, hW]
  exact vecDerivative_Wvec UH ht0 htN

/-- `eq:class-sum`: `Q_F + Q_{F*} = Q_H + Q_{H*}` for equal products `W`.  Columns
`1, …, N - 1` follow from the logarithmic derivative of `W`, column `N` vanishes, and column `0`
is determined by `Q h = 0`. -/
theorem class_sum (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    Qmat hgen UF + Qmat hgen UF.rev = Qmat hgen UH + Qmat hgen UH.rev := by
  have hker : ∀ U : CutList N, (Qmat hgen U + Qmat hgen U.rev) *ᵥ hVec hgen = 0 := by
    intro U
    rw [Matrix.add_mulVec, Qmat_mulVec_hVec hgen_zero, Qmat_mulVec_hVec hgen_zero, add_zero]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  change _ *ᵥ unitVec j = _ *ᵥ unitVec j
  by_cases hjN : j = Fin.last N
  · subst hjN
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last,
      Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last]
  by_cases hj0 : (j : ℕ) = 0
  · set Z : Mat N Lam := (Qmat hgen UF + Qmat hgen UF.rev) - (Qmat hgen UH + Qmat hgen UH.rev)
      with hZ
    have hZcol : ∀ k : Fin (N + 1), k ≠ 0 → Z *ᵥ unitVec k = 0 := by
      intro k hk
      have hk0 : 0 < (k : ℕ) := by
        rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
        · exact absurd (Fin.ext (by simpa using h)) hk
        · exact h
      by_cases hkN : k = Fin.last N
      · subst hkN
        rw [hZ, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
          Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last,
          Qmat_mulVec_unitVec_last]
        simp
      · have hkN' : (k : ℕ) < N := Fin.val_lt_last hkN
        have := class_sum_col UF UH hW hk0 hkN'
        rw [hZ, Matrix.sub_mulVec]
        simp only [Fin.eta] at this
        rw [this, sub_self]
    have hZh : Z *ᵥ hVec hgen = 0 := by
      rw [hZ, Matrix.sub_mulVec, hker, hker, sub_self]
    have hsum : Z *ᵥ hVec hgen = Z *ᵥ unitVec 0 := by
      conv_lhs => rw [vec_eq_sum_unitVec (hVec hgen : Fin (N + 1) → Lam)]
      rw [Matrix.mulVec_sum, Finset.sum_eq_single (0 : Fin (N + 1))]
      · rw [Matrix.mulVec_smul, hVec_zero hgen hn, hgen_zero, one_smul]
      · intro k _ hk
        rw [Matrix.mulVec_smul, hZcol k hk, smul_zero]
      · simp
    have hj : j = 0 := Fin.ext (by simpa using hj0)
    subst hj
    have : Z *ᵥ unitVec 0 = 0 := hsum ▸ hZh
    rw [hZ, Matrix.sub_mulVec] at this
    exact sub_eq_zero.mp this
  · have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
    have hjN' : (j : ℕ) < N := Fin.val_lt_last hjN
    have := class_sum_col UF UH hW hj0' hjN'
    simpa using this

theorem HW_symm {K : Type*} [CommRing K] (W : Fin (N + 1) → K) : (HW W)ᵀ = HW W := by
  unfold HW
  rw [Matrix.transpose_mul, Jm_transpose, mulMat_transpose]
  simp only [Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one]

theorem HWinv_symm {K : Type*} [CommRing K] (W : Fin (N + 1) → K) : (HWinv W)ᵀ = HWinv W := by
  unfold HWinv
  rw [Matrix.transpose_mul, Jm_transpose, mulMat_transpose]
  calc (Jm : Mat N K) * (Jm * mulMat (recipVec W) * Jm) =
      (Jm * Jm) * mulMat (recipVec W) * Jm := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Jm_mul_Jm, Matrix.one_mul]

theorem HW_mul_HWinv {K : Type*} [CommRing K] {W : Fin (N + 1) → K} (hW : W 0 = 1) :
    HW W * HWinv W = 1 := by
  unfold HW HWinv
  calc (Jm : Mat N K) * mulMat W * (mulMat (recipVec W) * Jm) =
      Jm * (mulMat W * mulMat (recipVec W)) * Jm := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mulMat_recipVec hW, Matrix.mul_one, Jm_mul_Jm]

theorem HWinv_mul_HW {K : Type*} [CommRing K] {W : Fin (N + 1) → K} (hW : W 0 = 1) :
    HWinv W * HW W = 1 := by
  unfold HW HWinv
  calc mulMat (recipVec W) * Jm * ((Jm : Mat N K) * mulMat W) =
      mulMat (recipVec W) * (Jm * Jm) * mulMat W := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Jm_mul_Jm, Matrix.mul_one]; exact gauge_inv_mul_mulMat W hW

theorem Wvec_zero (U : CutList N) : Wvec U 0 = 1 := by
  unfold Wvec Lvec
  rw [serMul_zero_coeff, Rvec_zero, Rvec_zero, one_mul]

/-- The reflection formula read backwards: `H_W⁻¹ (Q_{U*})ᵗ H_W = Q_U`. -/
theorem refl_back (U : CutList N) :
    HWinv (Wvec U) * (Qmat hgen U.rev)ᵀ * HW (Wvec U) = Qmat hgen U := by
  have h := Qmat_rev_eq hgen_zero U
  have hq : Qmat hgen U.rev = HWinv (Wvec U) * (Qmat hgen U)ᵀ * HW (Wvec U) := h
  rw [hq, Matrix.transpose_mul, Matrix.transpose_mul, HW_symm, HWinv_symm]
  calc HWinv (Wvec U) * (HW (Wvec U) * (Qmat hgen U * HWinv (Wvec U))) * HW (Wvec U)
      = (HWinv (Wvec U) * HW (Wvec U)) * Qmat hgen U * (HWinv (Wvec U) * HW (Wvec U)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [HWinv_mul_HW (Wvec_zero U), Matrix.one_mul, Matrix.mul_one]

theorem skew_of_conj {K : Type*} [CommRing K] {Hm Hi : Mat N K} (hHi : Hiᵀ = Hi)
    (h1 : Hm * Hi = 1) (D : Mat N K) (h : Hi * Dᵀ * Hm = -D) : (D * Hi)ᵀ = -(D * Hi) := by
  rw [Matrix.transpose_mul, hHi]
  calc Hi * Dᵀ = Hi * Dᵀ * (Hm * Hi) := by rw [h1, Matrix.mul_one]
    _ = (Hi * Dᵀ * Hm) * Hi := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.neg_mul]

/-- `Q_{H*} - Q_{F*} = -D_a`, the sum rule `eq:class-sum` rearranged. -/
theorem rev_sub_eq (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    Qmat hgen UH.rev - Qmat hgen UF.rev = -Dmat UF UH := by
  have cs := class_sum UF UH hn hW
  apply eq_neg_of_add_eq_zero_left
  unfold Dmat
  calc Qmat hgen UH.rev - Qmat hgen UF.rev + (Qmat hgen UH - Qmat hgen UF)
      = (Qmat hgen UH + Qmat hgen UH.rev) - (Qmat hgen UF + Qmat hgen UF.rev) := by abel
    _ = 0 := by rw [← cs, sub_self]

theorem Xmat_refl (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    HWinv (Wvec UF) * (Dmat UF UH)ᵀ * HW (Wvec UF) = -Dmat UF UH := by
  have hH : HWinv (Wvec UF) * (Qmat hgen UH.rev)ᵀ * HW (Wvec UF) = Qmat hgen UH := by
    rw [hW]; exact refl_back UH
  have hF := refl_back UF
  have hq : Qmat hgen UH.rev = HWinv (Wvec UF) * (Qmat hgen UH)ᵀ * HW (Wvec UF) := by
    rw [hW]; exact Qmat_rev_eq hgen_zero UH
  have hq' : Qmat hgen UF.rev = HWinv (Wvec UF) * (Qmat hgen UF)ᵀ * HW (Wvec UF) :=
    Qmat_rev_eq hgen_zero UF
  rw [← rev_sub_eq UF UH hn hW, hq, hq']
  unfold Dmat
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- `lem:polarized-readings`, skew symmetry of `X`. -/
theorem Xmat_skew (hn : 0 < N) (hW : Wvec UF = Wvec UH) : (Xmat UF UH)ᵀ = -Xmat UF UH := by
  exact skew_of_conj (HWinv_symm _) (HW_mul_HWinv (Wvec_zero UF)) _ (Xmat_refl UF UH hn hW)

theorem Ymat_refl (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    HWinv (Wvec UF) * (Dmatb UF UH)ᵀ * HW (Wvec UF) = -Dmatb UF UH := by
  have hH : HWinv (Wvec UF) * (Qmat hgen UH.rev)ᵀ * HW (Wvec UF) = Qmat hgen UH := by
    rw [hW]; exact refl_back UH
  have hF : HWinv (Wvec UF) * (Qmat hgen UF)ᵀ * HW (Wvec UF) = Qmat hgen UF.rev :=
    (Qmat_rev_eq hgen_zero UF).symm
  have cs := class_sum UF UH hn hW
  unfold Dmatb
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, hH, hF]
  apply eq_neg_of_add_eq_zero_left
  calc Qmat hgen UH - Qmat hgen UF.rev + (Qmat hgen UH.rev - Qmat hgen UF)
      = (Qmat hgen UH + Qmat hgen UH.rev) - (Qmat hgen UF + Qmat hgen UF.rev) := by abel
    _ = 0 := by rw [← cs, sub_self]

/-- `lem:polarized-readings`, skew symmetry of `Y`. -/
theorem Ymat_skew (hn : 0 < N) (hW : Wvec UF = Wvec UH) : (Ymat UF UH)ᵀ = -Ymat UF UH := by
  exact skew_of_conj (HWinv_symm _) (HW_mul_HWinv (Wvec_zero UF)) _ (Ymat_refl UF UH hn hW)

/-- Entrywise derivative as an additive map. -/
noncomputable def matDerivHom (d : Derivation ℤ Lam Lam) : Mat N Lam →+ Mat N Lam where
  toFun := matrixDerivative d
  map_zero' := by ext; simp [matrixDerivative]
  map_add' := by intro A B; ext i j; simp [matrixDerivative]

/-- The negation as an additive map; `B_h(Q, Q) = -Q - Q` is its Riccati form. -/
noncomputable def matNegHom : Mat N Lam →+ Mat N Lam := -AddMonoidHom.id _

theorem lam_double_cancel (M M' : Mat N Lam) (h : M + M = M' + M') : M = M' := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.add_apply] at this
  have h2 : (2 : Lam) * M i j = 2 * M' i j := by rw [two_mul, two_mul]; exact this
  exact mul_left_cancel₀ two_ne_zero h2

/-- `B_t(Q_U, Q_U) = 2 ∂_t Q_U` for `1 ≤ t < N`: the Riccati equation of `eq:riccati`. -/
theorem Bmat_riccati (U : CutList N) {t : ℕ} (ht0 : 0 < t) (htN : t < N) :
    Bmat (unitVec ⟨t, by omega⟩) (Qmat hgen U) (Qmat hgen U) =
      matDerivHom (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam) (Qmat hgen U) +
        matDerivHom (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam) (Qmat hgen U) := by
  have hd := (coordDerivFull_hgen ht0 N).coord
  have h := deriv_Qmat hgen_zero U htN hd
  rw [Bmat_self]
  change _ = matrixDerivative _ _ + matrixDerivative _ _
  rw [h]
  rfl

/-- `B_h(Q_U, Q_U) = -2 Q_U` from `Q_U M_h Q_U = -Q_U` and `Q_U h = 0`. -/
theorem Bmat_hVec (U : CutList N) :
    Bmat (hVec hgen) (Qmat hgen U) (Qmat hgen U) =
      (matNegHom : Mat N Lam →+ Mat N Lam) (Qmat hgen U) +
        (matNegHom : Mat N Lam →+ Mat N Lam) (Qmat hgen U) := by
  rw [Bmat_self, Qmat_mulVec_hVec hgen_zero, mulMat_zero]
  have hc : Qmat hgen U * mulMat (hVec hgen) * Qmat hgen U = -Qmat hgen U :=
    Qmat_contract hgen_zero U
  rw [hc]
  simp [matNegHom]

theorem mulMat_last_mul_eq_zero {K : Type*} [CommRing K] (A : Mat N K) (hA : ∀ j, A 0 j = 0) :
    mulMat (unitVec (Fin.last N)) * A = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = 0
  · subst hk; rw [hA, mul_zero]
  · have : (mulMat (unitVec (Fin.last N)) : Mat N K) i k = 0 := by
      have h := shiftMat_apply (K := K) (Fin.last N) i k
      have hk' : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h => hk (Fin.ext (by simpa using h)))
      have hi := i.isLt
      rw [show (mulMat (unitVec (Fin.last N)) : Mat N K) = shiftMat (Fin.last N) from rfl, h]
      rw [ite_eq_right]
      simp only [Fin.val_last]
      omega
    rw [this, zero_mul]

theorem Dmat_row_zero (j : Fin (N + 1)) : Dmat UF UH 0 j = 0 := by
  unfold Dmat
  simp [Qmat_row_zero (h := hgen)]

theorem Dmatb_row_zero (j : Fin (N + 1)) : Dmatb UF UH 0 j = 0 := by
  unfold Dmatb
  simp [Qmat_row_zero (h := hgen)]

theorem Dmat_col_last : Dmat UF UH *ᵥ unitVec (Fin.last N) = 0 := by
  unfold Dmat
  rw [Matrix.sub_mulVec, Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last, sub_self]

theorem Dmatb_col_last : Dmatb UF UH *ᵥ unitVec (Fin.last N) = 0 := by
  unfold Dmatb
  rw [Matrix.sub_mulVec, Qmat_mulVec_unitVec_last, Qmat_mulVec_unitVec_last, sub_self]

theorem inclusive_B_last :
    Bmat (unitVec (Fin.last N)) (Dmat UF UH) (Dmatb UF UH) = 0 := by
  have h1 := mulMat_last_mul_eq_zero (Dmat UF UH) (Dmat_row_zero UF UH)
  have h2 := mulMat_last_mul_eq_zero (Dmatb UF UH) (Dmatb_row_zero UF UH)
  unfold Bmat
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, h2, Dmat_col_last, Dmatb_col_last, mulMat_zero]
  simp

theorem inclusive_B_mid (hn : 0 < N) (hW : Wvec UF = Wvec UH) {t : ℕ} (ht0 : 0 < t)
    (htN : t < N) :
    Bmat (unitVec ⟨t, by omega⟩) (Dmat UF UH) (Dmatb UF UH) = 0 :=
  polar_zero _ (matDerivHom _) (class_sum UF UH hn hW) lam_double_cancel
    (Bmat_riccati UF ht0 htN) (Bmat_riccati UF.rev ht0 htN) (Bmat_riccati UH ht0 htN)
    (Bmat_riccati UH.rev ht0 htN)

theorem inclusive_B_hVec (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    Bmat (hVec hgen) (Dmat UF UH) (Dmatb UF UH) = 0 :=
  polar_zero _ matNegHom (class_sum UF UH hn hW) lam_double_cancel (Bmat_hVec UF)
    (Bmat_hVec UF.rev) (Bmat_hVec UH) (Bmat_hVec UH.rev)

theorem inclusive_B_zero (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    Bmat (unitVec 0) (Dmat UF UH) (Dmatb UF UH) = 0 := by
  have hsum := Bmat_eq_sum (hVec hgen) (Dmat UF UH) (Dmatb UF UH)
  rw [inclusive_B_hVec UF UH hn hW] at hsum
  rw [Finset.sum_eq_single (0 : Fin (N + 1))] at hsum
  · rw [hVec_zero hgen hn, hgen_zero, one_smul] at hsum
    exact hsum.symm
  · intro t _ ht
    by_cases htN : t = Fin.last N
    · subst htN
      simp [hVec]
    · have ht0 : 0 < (t : ℕ) := Nat.pos_of_ne_zero (fun h => ht (Fin.ext (by simpa using h)))
      have htN' : (t : ℕ) < N := Fin.val_lt_last htN
      have := inclusive_B_mid UF UH hn hW ht0 htN'
      simp only [Fin.eta] at this
      rw [this, smul_zero]
  · simp

/-- `eq:inclusive`, first equation: `B_t(D_a, D_b) = 0` for `0 ≤ t ≤ N`.  The endpoint `t = N`
uses `D e_N = 0` and `T^N D = 0`; `t = 0` is the polarization of `Q M_h Q = -Q` combined with
the linearity of `B_p` in `p`. -/
theorem inclusive_B (hn : 0 < N) (hW : Wvec UF = Wvec UH) (t : Fin (N + 1)) :
    Bmat (unitVec t) (Dmat UF UH) (Dmatb UF UH) = 0 := by
  by_cases htN : t = Fin.last N
  · subst htN; exact inclusive_B_last UF UH
  by_cases ht0 : (t : ℕ) = 0
  · have : t = 0 := Fin.ext (by simpa using ht0)
    subst this; exact inclusive_B_zero UF UH hn hW
  · have ht0' : 0 < (t : ℕ) := Nat.pos_of_ne_zero ht0
    have htN' : (t : ℕ) < N := Fin.val_lt_last htN
    have := inclusive_B_mid UF UH hn hW ht0' htN'
    simpa using this

/-- `B_p(D_a, D_b) = 0` for every `p`, by linearity in `p`. -/
theorem inclusive_B_all (hn : 0 < N) (hW : Wvec UF = Wvec UH) (p : Fin (N + 1) → Lam) :
    Bmat p (Dmat UF UH) (Dmatb UF UH) = 0 := by
  rw [Bmat_eq_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [inclusive_B UF UH hn hW t, smul_zero]

/-- `eq:inclusive`, second equation, for `D = D_a`: `2 ∂_t D_a = B_t(Σ, D_a)` with
`Σ = Q_F + Q_{F*}`. -/
theorem inclusive_deriv_a (hn : 0 < N) (hW : Wvec UF = Wvec UH) {t : ℕ} (ht0 : 0 < t)
    (htN : t < N) :
    (2 : Lam) • matrixDerivative (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam)
        (Dmat UF UH) =
      Bmat (unitVec ⟨t, by omega⟩) (Qmat hgen UF + Qmat hgen UF.rev) (Dmat UF UH) := by
  rw [two_smul]
  exact polar_deriv_a _ (matDerivHom _) (class_sum UF UH hn hW) lam_double_cancel
    (Bmat_riccati UF ht0 htN) (Bmat_riccati UF.rev ht0 htN) (Bmat_riccati UH ht0 htN)
    (Bmat_riccati UH.rev ht0 htN)

/-- `eq:inclusive`, second equation, for `D = D_b`. -/
theorem inclusive_deriv_b (hn : 0 < N) (hW : Wvec UF = Wvec UH) {t : ℕ} (ht0 : 0 < t)
    (htN : t < N) :
    (2 : Lam) • matrixDerivative (MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+) : Derivation ℤ Lam Lam)
        (Dmatb UF UH) =
      Bmat (unitVec ⟨t, by omega⟩) (Qmat hgen UF + Qmat hgen UF.rev) (Dmatb UF UH) := by
  rw [two_smul]
  exact polar_deriv_b _ (matDerivHom _) (class_sum UF UH hn hW) lam_double_cancel
    (Bmat_riccati UF ht0 htN) (Bmat_riccati UF.rev ht0 htN) (Bmat_riccati UH ht0 htN)
    (Bmat_riccati UH.rev ht0 htN)

/-- The tensor reading of `eq:inclusive`: `B_p(D_a, D_b) = 0` for all `p`, multiplied by
`H_W⁻¹` and evaluated at `q = H_W p = e_k`. -/
theorem tensor_zero (hn : 0 < N) (hW : Wvec UF = Wvec UH) (k : Fin (N + 1)) :
    Xmat UF UH * hankMat (unitVec k : Fin (N + 1) → Lam) * Ymat UF UH +
      Ymat UF UH * hankMat (unitVec k : Fin (N + 1) → Lam) * Xmat UF UH +
      (Xmat UF UH * (mulMat (Ymat UF UH *ᵥ unitVec k))ᵀ -
        mulMat (Ymat UF UH *ᵥ unitVec k) * Xmat UF UH) +
      (Ymat UF UH * (mulMat (Xmat UF UH *ᵥ unitVec k))ᵀ -
        mulMat (Xmat UF UH *ᵥ unitVec k) * Ymat UF UH) = 0 := by
  have hW0 := Wvec_zero UF
  have hHHi : HW (Wvec UF) * HWinv (Wvec UF) = 1 := HW_mul_HWinv hW0
  have hHiH : HWinv (Wvec UF) * HW (Wvec UF) = 1 := HWinv_mul_HW hW0
  have hDa : Dmat UF UH = Xmat UF UH * HW (Wvec UF) := by
    unfold Xmat; rw [Matrix.mul_assoc, hHiH, Matrix.mul_one]
  have hDb : Dmatb UF UH = Ymat UF UH * HW (Wvec UF) := by
    unfold Ymat; rw [Matrix.mul_assoc, hHiH, Matrix.mul_one]
  set p : Fin (N + 1) → Lam := HWinv (Wvec UF) *ᵥ unitVec k with hp
  have hHp : HW (Wvec UF) *ᵥ p = unitVec k := by
    rw [hp, Matrix.mulVec_mulVec, hHHi, Matrix.one_mulVec]
  have key := inclusive_B_all UF UH hn hW p
  have e := Bmat_conj hHHi p (Xmat UF UH) (Ymat UF UH)
  rw [← hDa, ← hDb, key, Matrix.zero_mul, hHp, HW_mul_mulMat, hHp, HW_mulMat_HWinv hW0,
    HW_mulMat_HWinv hW0] at e
  exact e.symm

theorem Xmat_row_zero (j : Fin (N + 1)) : Xmat UF UH 0 j = 0 := by
  unfold Xmat
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [Dmat_row_zero, zero_mul]

theorem Ymat_row_zero (j : Fin (N + 1)) : Ymat UF UH 0 j = 0 := by
  unfold Ymat
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [Dmatb_row_zero, zero_mul]

/-- `lem:polarized-readings`: `X, Y` are skew-symmetric with zero row and column zero, and
satisfy the polarized associative Yang–Baxter identity `eq:ayb`. -/
theorem polarized_readings (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    (Xmat UF UH)ᵀ = -Xmat UF UH ∧ (Ymat UF UH)ᵀ = -Ymat UF UH ∧
    (∀ j, Xmat UF UH 0 j = 0) ∧ (∀ i, Xmat UF UH i 0 = 0) ∧
    (∀ j, Ymat UF UH 0 j = 0) ∧ (∀ i, Ymat UF UH i 0 = 0) ∧
    AybPolarized (Xmat UF UH) (Ymat UF UH) := by
  have hX := Xmat_skew UF UH hn hW
  have hY := Ymat_skew UF UH hn hW
  refine ⟨hX, hY, Xmat_row_zero UF UH, ?_, Ymat_row_zero UF UH, ?_, ?_⟩
  · intro i
    have := congrFun (congrFun hX 0) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this, Xmat_row_zero, neg_zero]
  · intro i
    have := congrFun (congrFun hY 0) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this, Ymat_row_zero, neg_zero]
  · intro i j k hi hj hk
    have h := congrFun (congrFun (tensor_zero UF UH hn hW ⟨k, by omega⟩) ⟨i, by omega⟩)
      ⟨j, by omega⟩
    rw [tensor_entry _ _ hX hY] at h
    exact h

/-- `lem:polarized-readings`, `eq:ayb` as written in the paper: the generating function
`∑_{cyc(u,v,w)} X(u,v) (Y(v,w) + Y(w,u))` lies in the ideal `(u^{N+1}, v^{N+1}, w^{N+1})`. -/
theorem polarized_readings_ideal (hn : 0 < N) (hW : Wvec UF = Wvec UH) :
    AybIdeal (Xmat UF UH) (Ymat UF UH) :=
  (aybGenFun_iff_ideal _ _).1
    ((aybPolarized_iff_genFun _ _).1 (polarized_readings UF UH hn hW).2.2.2.2.2.2)

end Setting

end SkewRibbonAYB
