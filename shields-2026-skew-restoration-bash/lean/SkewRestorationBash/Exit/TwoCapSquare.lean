/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoCapBoundaryTrace
import SkewRestorationBash.PathEnergy

/-!
# The trace form of the two-cap square calculation (`rs:two-cap-energy`)

The form `𝔅(A, C) = tr(T A T C)` of the tangent `T = M_t`, `t = e_v - ρ_v e_w`, is symmetric, and on
rank-one matrices it factors as `(v · T x)(y · T u)`.  Since `ρ t = 0`, the three terms
`𝔅(U_p, U_p)`, `𝔅(A_σ, U_p)` and `𝔅(C_σ, U_p)` of the square calculation vanish, with
`U_p = e₀ ρ`, `A = e₀ r`, `C = b ρ`.
-/

open Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- The trace form of the tangent `T`. -/
def capForm (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : K :=
  Matrix.trace (T * A * T * C)

/-- The trace form is the path energy's `tracePair T T`. -/
theorem capForm_eq_tracePair (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T A C = tracePair T T A C := rfl

theorem capForm_comm (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T A C = capForm T C A := by
  unfold capForm
  calc Matrix.trace (T * A * T * C) = Matrix.trace (C * (T * A * T)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((C * T * A) * T) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (T * (C * T * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (T * C * T * A) := by simp only [Matrix.mul_assoc]

/-- The trace form on rank-one matrices. -/
theorem capForm_rank_one (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (u v x y : Fin (w + 1) → K) :
    capForm T (Matrix.vecMulVec u v) (Matrix.vecMulVec x y) =
      (v ⬝ᵥ (T *ᵥ x)) * (y ⬝ᵥ (T *ᵥ u)) := by
  unfold capForm
  have h1 : T * Matrix.vecMulVec u v * T * Matrix.vecMulVec x y =
      T * Matrix.vecMulVec u v * (T * Matrix.vecMulVec x y) := by
    rw [Matrix.mul_assoc _ T]
  rw [h1, trace_cap_form T (T * Matrix.vecMulVec x y) u v]
  have h2 : (T * Matrix.vecMulVec x y * T) *ᵥ u = (y ⬝ᵥ (T *ᵥ u)) • (T *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.mulVec_smul, op_smul_eq_smul]
  rw [h2, dotProduct_smul, smul_eq_mul, mul_comm]

/-- **The three vanishing terms of the square calculation.**  If `ρ · T e₀ = 0` then
`𝔅(U, U) = 𝔅(A, U) = 𝔅(C, U) = 0` for `U = e₀ ρ`, `A = e₀ r`, `C = b ρ`. -/
theorem capForm_cap_vanish (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (e0 ρ r b : Fin (w + 1) → K) (h : ρ ⬝ᵥ (T *ᵥ e0) = 0) :
    capForm T (Matrix.vecMulVec e0 ρ) (Matrix.vecMulVec e0 ρ) = 0 ∧
    capForm T (Matrix.vecMulVec e0 r) (Matrix.vecMulVec e0 ρ) = 0 ∧
    capForm T (Matrix.vecMulVec b ρ) (Matrix.vecMulVec e0 ρ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [capForm_rank_one]
  · rw [h]; ring
  · rw [h]; ring
  · rw [h]; ring

/-- `ρ t = 0` for `t = e_v - ρ_v e_w` when the last entry of `ρ` is one. -/
theorem rho_tangent_zero (v : Fin (w + 1)) (ρ : Fin (w + 1) → K) (hρ : ρ (Fin.last w) = 1) :
    ρ ⬝ᵥ (capToeplitz w (fun n => (if n = (v : ℕ) then 1 else 0) -
      ρ v * (if n = w then 1 else 0)) *ᵥ (Pi.single 0 1 : Fin (w + 1) → K)) = 0 := by
  rw [capToeplitz_mulVec_e0]
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ i : Fin (w + 1), ρ i * (if (i : ℕ) = (v : ℕ) then 1 else 0) = ρ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ (v : ℕ) := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  have e2 : ∑ i : Fin (w + 1), ρ i * (ρ v * (if (i : ℕ) = w then 1 else 0)) = ρ v := by
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp [hρ]
    · intro b _ hb
      have : (b : ℕ) ≠ w := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  rw [e1, e2, sub_self]

theorem capForm_add_left (T A A' C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T (A + A') C = capForm T A C + capForm T A' C := by
  unfold capForm
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]

theorem capForm_smul_left (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K) :
    capForm T (c • A) C = c * capForm T A C := by
  unfold capForm
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem capForm_neg_left (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T (-A) C = -capForm T A C := by
  have := capForm_smul_left T A C (-1)
  simpa using this

theorem capForm_add_right (T A C C' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T A (C + C') = capForm T A C + capForm T A C' := by
  rw [capForm_comm, capForm_add_left, capForm_comm T C, capForm_comm T C']

theorem capForm_smul_right (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K) :
    capForm T A (c • C) = c * capForm T A C := by
  rw [capForm_comm, capForm_smul_left, capForm_comm]

theorem capForm_neg_right (T A C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T A (-C) = -capForm T A C := by
  rw [capForm_comm, capForm_neg_left, capForm_comm]

/-- **The interior cross terms cancel.**  For the two readings `X_j^+ = -X_j^-` with the same
live increment `c U` and `𝔅(U, U) = 0`, the increments' squares sum to twice the square of `X`. -/
theorem capForm_pair_cancel (T X U : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K)
    (hUU : capForm T U U = 0) :
    capForm T (X - c • U) (X - c • U) + capForm T (-X - c • U) (-X - c • U) =
      2 * capForm T X X := by
  simp only [sub_eq_add_neg, capForm_add_left, capForm_add_right, capForm_neg_left,
    capForm_neg_right, capForm_smul_left, capForm_smul_right, hUU]
  rw [capForm_comm T U X]
  ring

section Energy

variable (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)

/-- The square of a pair of increments `D - cU + a₁` and `-D - cU + a₂`, when `U` is isotropic and
orthogonal to both `a₁` and `a₂`. -/
theorem capForm_pair_cross (D U a₁ a₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K)
    (hUU : capForm T U U = 0) (h₁ : capForm T U a₁ = 0) (h₂ : capForm T U a₂ = 0) :
    capForm T (D - c • U + a₁) (D - c • U + a₁) + capForm T (-D - c • U + a₂) (-D - c • U + a₂) =
      2 * capForm T D D + 2 * capForm T D (a₁ - a₂) + capForm T a₁ a₁ + capForm T a₂ a₂ := by
  have c₁ : capForm T a₁ U = 0 := by rw [capForm_comm]; exact h₁
  have c₂ : capForm T a₂ U = 0 := by rw [capForm_comm]; exact h₂
  have d₁ : capForm T a₁ D = capForm T D a₁ := capForm_comm T _ _
  have d₂ : capForm T a₂ D = capForm T D a₂ := capForm_comm T _ _
  have d₃ : capForm T U D = capForm T D U := capForm_comm T _ _
  simp only [sub_eq_add_neg, capForm_add_left, capForm_add_right, capForm_neg_left,
    capForm_neg_right, capForm_smul_left, capForm_smul_right, hUU, h₁, h₂, c₁, c₂, d₁, d₂, d₃]
  ring

end Energy

section Family

variable (M : ℕ) (Z : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  (X : Bool → ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ε : ℕ → K)
  (U : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  (A C : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)

/-- The two-cap family: the end caps `Z - A` and `Z - C`, and `Z + X_j - ε_j U` between. -/
def capB (σ : Bool) (j : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  if j = 0 then Z σ - A σ else if j = M then Z σ - C σ else Z σ + X σ j - ε j • U

/-- The increment of the family at the edge `j → j + 1`. -/
theorem capB_increment (hM : 2 ≤ M) (hX0 : ∀ σ, X σ 0 = 0) (hXM : ∀ σ, X σ M = 0)
    (hε0 : ε 0 = 0) (hεM : ε M = 0) (σ : Bool) {j : ℕ} (hj : j < M) :
    capB M Z X ε U A C σ (j + 1) - capB M Z X ε U A C σ j =
      (X σ (j + 1) - X σ j) - (ε (j + 1) - ε j) • U +
        ((if j = 0 then A σ else 0) - (if j + 1 = M then C σ else 0)) := by
  unfold capB
  by_cases h0 : j = 0
  · subst h0
    have h1 : (0 + 1 : ℕ) ≠ 0 := by omega
    have h2 : (0 + 1 : ℕ) ≠ M := by omega
    have h3 : ¬ (0 + 1 = M) := by omega
    simp only [if_true, h1, h2, h3, if_false, hX0, hε0, zero_add, sub_zero, smul_zero, add_zero]
    abel
  · by_cases h1 : j + 1 = M
    · have hMj : M = j + 1 := h1.symm
      subst hMj
      have h2 : j ≠ j + 1 := by omega
      have h3 : j + 1 ≠ 0 := by omega
      simp only [h0, h2, h3, if_true, if_false, hXM, hεM, sub_zero, zero_sub]
      module
    · have h2 : j ≠ M := by omega
      have h3 : j + 1 ≠ 0 := by omega
      simp only [h0, h1, h2, h3, if_false, sub_zero, add_zero]
      rw [sub_smul]
      abel

end Family

section Value

variable (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (M : ℕ)
  (Z : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  (X : Bool → ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ε : ℕ → K)
  (U : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  (A C : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)

theorem capForm_zero_right (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : capForm T A 0 = 0 := by
  unfold capForm; simp

theorem capForm_zero_left (C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : capForm T 0 C = 0 := by
  rw [capForm_comm, capForm_zero_right]

theorem capForm_sub_left (A A' C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T (A - A') C = capForm T A C - capForm T A' C := by
  rw [sub_eq_add_neg, capForm_add_left, capForm_neg_left, ← sub_eq_add_neg]

theorem capForm_sub_right (A C C' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    capForm T A (C - C') = capForm T A C - capForm T A C' := by
  rw [sub_eq_add_neg, capForm_add_right, capForm_neg_right, ← sub_eq_add_neg]

/-- **The value of the two-cap energy sum.**  The squares of the increments of the family, summed
over the edges `0 → 1, …, M-1 → M` and both readings, equal twice the squares of the interior
increments `D_j` of `X⁻`, plus the squares of the two end caps and their cross terms with the first
and last `X`. -/
theorem capEnergy_value (hM : 2 ≤ M) (hX0 : ∀ σ, X σ 0 = 0) (hXM : ∀ σ, X σ M = 0)
    (hε0 : ε 0 = 0) (hεM : ε M = 0) (hX : ∀ j, X true j = -X false j)
    (hUU : capForm T U U = 0) (hAU : ∀ σ, capForm T U (A σ) = 0)
    (hCU : ∀ σ, capForm T U (C σ) = 0) :
    ∑ j ∈ Finset.range M, ∑ σ : Bool,
        capForm T (capB M Z X ε U A C σ (j + 1) - capB M Z X ε U A C σ j)
          (capB M Z X ε U A C σ (j + 1) - capB M Z X ε U A C σ j) =
      2 * ∑ j ∈ Finset.range M, capForm T (X false (j + 1) - X false j) (X false (j + 1) - X false j) +
      2 * capForm T (X false 1) (A false - A true) +
      2 * capForm T (X false (M - 1)) (C false - C true) +
      ∑ σ : Bool, (capForm T (A σ) (A σ) + capForm T (C σ) (C σ)) := by
  set a : Bool → ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K := fun σ j =>
    (if j = 0 then A σ else 0) - (if j + 1 = M then C σ else 0) with ha
  have hper : ∀ j, j < M → ∑ σ : Bool,
      capForm T (capB M Z X ε U A C σ (j + 1) - capB M Z X ε U A C σ j)
        (capB M Z X ε U A C σ (j + 1) - capB M Z X ε U A C σ j) =
      2 * capForm T (X false (j + 1) - X false j) (X false (j + 1) - X false j) +
        (2 * capForm T (X false (j + 1) - X false j) (a false j - a true j) +
          capForm T (a false j) (a false j) + capForm T (a true j) (a true j)) := by
    intro j hj
    have key : ∀ (b : Prop) [Decidable b] (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K),
        capForm T U Y = 0 → capForm T U (if b then Y else 0) = 0 := by
      intro b _ Y hY
      split_ifs <;> simp [capForm_zero_right, hY]
    have hUa : ∀ σ, capForm T U (a σ j) = 0 := by
      intro σ
      simp only [ha]
      rw [capForm_sub_right, key _ _ (hAU σ), key _ _ (hCU σ)]
      simp
    rw [Fintype.sum_bool, add_comm, capB_increment M Z X ε U A C hM hX0 hXM hε0 hεM false hj,
      capB_increment M Z X ε U A C hM hX0 hXM hε0 hεM true hj]
    have e1 : X true (j + 1) - X true j = -(X false (j + 1) - X false j) := by
      rw [hX, hX]; abel
    rw [e1]
    have := capForm_pair_cross T (X false (j + 1) - X false j) U (a false j) (a true j)
      (ε (j + 1) - ε j) hUU (hUa false) (hUa true)
    simp only [ha] at this ⊢
    linear_combination this
  rw [Finset.sum_congr rfl (fun j hj => hper j (Finset.mem_range.mp hj)), Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have h0M : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hM1 : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ M - 1 := by omega
  rw [Finset.sum_eq_add_of_mem (f := fun x : ℕ =>
      2 * capForm T (X false (x + 1) - X false x) (a false x - a true x) +
        capForm T (a false x) (a false x) + capForm T (a true x) (a true x))
    0 (M - 1) h0M hM1 hne]
  · have hA0 : a false 0 = A false := by
      simp only [ha]; have : ¬ (0 + 1 = M) := by omega
      simp [this]
    have hA1 : a true 0 = A true := by
      simp only [ha]; have : ¬ (0 + 1 = M) := by omega
      simp [this]
    have hC0 : a false (M - 1) = - C false := by
      simp only [ha]; have h1 : M - 1 + 1 = M := by omega
      have h2 : M - 1 ≠ 0 := by omega
      simp [h1, h2]
    have hC1 : a true (M - 1) = - C true := by
      simp only [ha]; have h1 : M - 1 + 1 = M := by omega
      have h2 : M - 1 ≠ 0 := by omega
      simp [h1, h2]
    have hD0 : X false (0 + 1) - X false 0 = X false 1 := by simp [hX0]
    have hDM : X false (M - 1 + 1) - X false (M - 1) = -X false (M - 1) := by
      have : M - 1 + 1 = M := by omega
      rw [this, hXM]; simp
    rw [hA0, hA1, hC0, hC1, hD0, hDM]
    simp only [Fintype.sum_bool, capForm_neg_left, capForm_neg_right, neg_neg, capForm_sub_right,
      capForm_sub_left]
    ring
  · intro j hj hjn
    have h0 : j ≠ 0 := hjn.1
    have h1 : j + 1 ≠ M := by
      intro h; apply hjn.2; omega
    simp [ha, h0, h1, capForm_zero_left, capForm_zero_right]

end Value

section XPart

/-- **The `X` part of the boundary term.**  The moving first head `X` with `x = X t` contributes
`tr(T (A - C) M_x) = 2 𝔅(X, A)`, for `A = e₀ r`, `C = b ρ` and the exact cap relation
`r = -ρ M_b`. -/
theorem capForm_x_part (t b xf : ℕ → K) (ρ r : Fin (w + 1) → K)
    (Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hr : r = -(ρ ᵥ* capToeplitz w b))
    (hx : (fun i : Fin (w + 1) => xf (i : ℕ)) = Xm *ᵥ (fun i : Fin (w + 1) => t (i : ℕ))) :
    Matrix.trace (capToeplitz w t *
        (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K) r -
          Matrix.vecMulVec (fun i : Fin (w + 1) => b (i : ℕ)) ρ) * capToeplitz w xf) =
      2 * capForm (capToeplitz w t) Xm (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K) r) := by
  rw [two_cap_boundary_trace t xf b ρ r hr]
  congr 1
  unfold capForm
  have h3 : (capToeplitz w t * Xm * capToeplitz w t) *ᵥ (Pi.single 0 1 : Fin (w + 1) → K) =
      capToeplitz w t *ᵥ (fun i : Fin (w + 1) => xf (i : ℕ)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, capToeplitz_mulVec_e0, ← hx]
  rw [trace_mul_vecMulVec, h3]

end XPart

section Diagonal

/-- **The combined tangent gives the squares of the largest changed diagonal.**  If `T_v D` is lower
triangular and `T_w D` is strictly lower triangular, the form of the combined tangent
`T = T_v - ρ T_w` is the sum of squares of the diagonal of `T_v D`, including `v = 0`. -/
theorem capForm_combined_eq_sum_squares (Tv Tw D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ρ : K)
    (hv : ∀ i j, i < j → (Tv * D) i j = 0) (hw : ∀ i j, i ≤ j → (Tw * D) i j = 0) :
    capForm (Tv - ρ • Tw) D D = ∑ i, ((Tv * D) i i) ^ 2 := by
  have hT : ∀ i j, i < j → ((Tv - ρ • Tw) * D) i j = 0 := by
    intro i j hij
    simp [Matrix.sub_mul, Matrix.smul_mul, hv i j hij, hw i j hij.le]
  rw [capForm_eq_tracePair, tracePair_self_eq_sum_squares _ _ hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.sub_mul, Matrix.smul_mul, hw i i le_rfl]

end Diagonal

end SkewRestorationBash
