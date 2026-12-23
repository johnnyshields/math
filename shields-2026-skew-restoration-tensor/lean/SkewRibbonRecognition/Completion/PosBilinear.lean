-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosBilinear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosBilinear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosBilinear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BorderedAdjugate
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels

/-!
# The sandwich of the adjugate of a bordered matrix between two native flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for the bordered matrix `𝐌 = [[N, Q₀], [P, H]]` with `det N` a unit, `Z` the
Schur complement of the native block and `E_N = diag (N⁻¹, 0)`, the adjugate is
`adj 𝐌 = (det N det Z) E_N + det N · U₀ adj Z V₀`, so the sandwich `adj 𝐌 · K · adj 𝐌` at two
native flags is the sum of four channels: the native square `E_N K E_N`, the two native/port
channels, and the port channel `U₀ adj Z (V₀ K U₀) adj Z V₀` (`adj_sandwich_expand`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

section bilinear

variable {n m F : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Field F]

/-- A sandwich of two matrices is the entry of the product. -/
theorem sum_sandwich {ι : Type*} [Fintype ι] (A K B : Matrix ι ι F) (i j : ι) :
    ∑ a, ∑ b, A i a * K a b * B b j = (A * K * B) i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The four channels of the adjugate sandwich.** -/
theorem adj_sandwich_expand (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (H : Matrix m m F) (hN : IsUnit N.det) (K : Matrix (n ⊕ m) (n ⊕ m) F) (i j : n ⊕ m) :
    ∑ a, ∑ b, adjugate (fromBlocks N Q0 P H) i a * K a b * adjugate (fromBlocks N Q0 P H) b j =
      (N.det * (schurZ N Q0 P H).det) ^ 2 * (borderE N m * K * borderE N m) i j +
      (N.det * (schurZ N Q0 P H).det) * N.det *
        ((borderE N m * K * (borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P)) i j +
          ((borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P) * K * borderE N m) i j) +
      N.det ^ 2 * ((borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P) * K *
        (borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P)) i j := by
  rw [sum_sandwich, adjugate_fromBlocks_bordered N Q0 P H hN]
  set E := borderE N m
  set W := borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The native square `(E_N K E_N)(p, q) = ∑ N⁻¹(p, a) K_{ab} N⁻¹(b, q)`. -/
theorem EE_entry (N : Matrix n n F) (K : Matrix (n ⊕ m) (n ⊕ m) F) (p q : n) :
    (borderE N m * K * borderE N m) (Sum.inl p) (Sum.inl q) =
      ∑ a, ∑ b, N⁻¹ p a * K (Sum.inl a) (Sum.inl b) * N⁻¹ b q := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, borderE, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- The restoration kernel of the bordered matrix itself is its Schur complement. -/
theorem restoreKernel_fromBlocks (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (H : Matrix m m F) (hN : IsUnit N.det) :
    restoreKernel N Q0 P (fromBlocks N Q0 P H) = schurZ N Q0 P H := by
  unfold restoreKernel rowsV0 colsU0 schurZ
  have hNi : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hN
  have hNi' : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hN
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.one_mul, hNi, Matrix.mul_one, neg_add_cancel,
    Matrix.mul_neg, Matrix.neg_mul, zero_add]
  simp only [Matrix.zero_mul, smul_zero, zero_add]
  abel

/-- **The native/port channel from a solution of the native system.**  If `N z = e_q` and
`ℓ N = P x`, the entry `(V₀ K E_N)(x, q)` is `K_{x, ·} z - ℓ K z`. -/
theorem crossL_entry (N : Matrix n n F) (P : Matrix m n F) (hN : IsUnit N.det)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) (x : m) (q : n) (z ℓ : n → F)
    (hz : N *ᵥ z = Pi.single q 1) (hℓ : ℓ ᵥ* N = fun b => P x b) :
    (borderV N P * K * borderE N m) x (Sum.inl q) =
      ∑ b, K (Sum.inr x) (Sum.inl b) * z b - ∑ a, ℓ a * ∑ b, K (Sum.inl a) (Sum.inl b) * z b := by
  have hz' : N⁻¹ *ᵥ (Pi.single q 1) = z := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  have hℓ' : (fun b => P x b) ᵥ* N⁻¹ = ℓ := by
    rw [← hℓ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  have hzq : ∀ b, N⁻¹ b q = z b := by
    intro b
    have := congrFun hz' b
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hℓa : ∀ a, (P * N⁻¹) x a = ℓ a := by
    intro a
    have := congrFun hℓ' a
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, borderV, borderE, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.neg_apply, hℓa, Matrix.one_apply, mul_zero, Finset.sum_const_zero, add_zero, hzq]
  simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_zero, add_zero]
  rw [Finset.sum_comm (f := fun x_1 y => ℓ y * (K (Sum.inl y) (Sum.inl x_1) * z x_1))]
  ring

/-- **The native/port channel on the other side.**  If `λ N = e_p` and `N u = Q₀(·, y)`, the entry
`(E_N K U₀)(p, y)` is `λ K_{·, y} - λ K u`. -/
theorem crossR_entry (N : Matrix n n F) (Q0 : Matrix n m F) (hN : IsUnit N.det)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) (p : n) (y : m) (lv u : n → F)
    (hlv : lv ᵥ* N = Pi.single p 1) (hu : N *ᵥ u = fun a => Q0 a y) :
    (borderE N m * K * borderU N Q0) (Sum.inl p) y =
      ∑ a, lv a * K (Sum.inl a) (Sum.inr y) - ∑ a, lv a * ∑ b, K (Sum.inl a) (Sum.inl b) * u b := by
  have hlv' : (Pi.single p 1 : n → F) ᵥ* N⁻¹ = lv := by
    rw [← hlv, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  have hu' : N⁻¹ *ᵥ (fun a => Q0 a y) = u := by
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  have hpa : ∀ a, N⁻¹ p a = lv a := by
    intro a
    have := congrFun hlv' a
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this
  have hby : ∀ b, (N⁻¹ * Q0) b y = u b := by
    intro b
    have := congrFun hu' b
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, borderU, borderE, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.neg_apply, hby, hpa, Matrix.one_apply, Matrix.zero_apply]
  simp only [add_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_zero, Finset.sum_const_zero, zero_mul, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_zero, add_zero, zero_add, ite_mul, one_mul]
  rw [Finset.sum_ite_eq' (Finset.univ) y, if_pos (Finset.mem_univ y), Finset.sum_comm (f := fun x x_1 => lv x_1 * (K (Sum.inl x_1) (Sum.inl x) * u x))]
  ring

/-- **The adjugate sandwich at two native flags**, in terms of the port vectors
`μ_y = (N⁻¹ Q₀)(p, y)`, `ν_x = (P N⁻¹)(x, q)`, the native square, the two native/port channels and
the restoration kernel. -/
theorem adj_sandwich_flags (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (H : Matrix m m F) (hN : IsUnit N.det) (K : Matrix (n ⊕ m) (n ⊕ m) F) (p q : n)
    (μ ν : m → F) (hμ : ∀ y, (N⁻¹ * Q0) p y = μ y) (hν : ∀ x, (P * N⁻¹) x q = ν x) :
    ∑ a, ∑ b, adjugate (fromBlocks N Q0 P H) (Sum.inl p) a * K a b *
        adjugate (fromBlocks N Q0 P H) b (Sum.inl q) =
      (N.det * (schurZ N Q0 P H).det) ^ 2 * (borderE N m * K * borderE N m) (Sum.inl p) (Sum.inl q) -
      N.det ^ 2 * (schurZ N Q0 P H).det *
        (∑ y, (borderE N m * K * borderU N Q0) (Sum.inl p) y *
            ∑ x, adjugate (schurZ N Q0 P H) y x * ν x +
          ∑ x, (∑ y, μ y * adjugate (schurZ N Q0 P H) y x) *
            (borderV N P * K * borderE N m) x (Sum.inl q)) +
      N.det ^ 2 * ∑ y, ∑ x, ∑ y', ∑ x', μ y * adjugate (schurZ N Q0 P H) y x *
        restoreKernel N Q0 P K x y' * adjugate (schurZ N Q0 P H) y' x' * ν x' := by
  rw [adj_sandwich_expand N Q0 P H hN K]
  set A := adjugate (schurZ N Q0 P H) with hA
  have hU : ∀ y, borderU N Q0 (Sum.inl p) y = -μ y := by
    intro y; simp [borderU, hμ]
  have hV : ∀ x, borderV N P x (Sum.inl q) = -ν x := by
    intro x; simp [borderV, hν]
  have e2 : (borderE N m * K * (borderU N Q0 * A * borderV N P)) (Sum.inl p) (Sum.inl q) =
      -∑ y, (borderE N m * K * borderU N Q0) (Sum.inl p) y * ∑ x, A y x * ν x := by
    have : borderE N m * K * (borderU N Q0 * A * borderV N P) =
        (borderE N m * K * borderU N Q0) * A * borderV N P := by simp only [Matrix.mul_assoc]
    rw [this]
    generalize borderE N m * K * borderU N Q0 = C
    simp only [Matrix.mul_apply, hV, mul_neg, Finset.sum_neg_distrib, Finset.sum_mul,
      Finset.mul_sum]
    refine congrArg Neg.neg ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have e3 : (borderU N Q0 * A * borderV N P * K * borderE N m) (Sum.inl p) (Sum.inl q) =
      -∑ x, (∑ y, μ y * A y x) * (borderV N P * K * borderE N m) x (Sum.inl q) := by
    have : borderU N Q0 * A * borderV N P * K * borderE N m =
        borderU N Q0 * (A * (borderV N P * K * borderE N m)) := by simp only [Matrix.mul_assoc]
    rw [this]
    generalize borderV N P * K * borderE N m = D'
    simp only [Matrix.mul_apply, hU, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
      Finset.mul_sum]
    refine congrArg Neg.neg ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have e4 : (borderU N Q0 * A * borderV N P * K * (borderU N Q0 * A * borderV N P))
      (Sum.inl p) (Sum.inl q) =
      ∑ y, ∑ x, ∑ y', ∑ x', μ y * A y x * restoreKernel N Q0 P K x y' * A y' x' * ν x' := by
    have : borderU N Q0 * A * borderV N P * K * (borderU N Q0 * A * borderV N P) =
        borderU N Q0 * (A * (borderV N P * K * borderU N Q0) * A * borderV N P) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    have hR : borderV N P * K * borderU N Q0 = restoreKernel N Q0 P K := rfl
    rw [hR]
    generalize restoreKernel N Q0 P K = R'
    simp only [Matrix.mul_apply, hU, hV, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x2 _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x1 _ => ?_
    ring
  rw [e2, e3, e4]
  ring

theorem borderE_inr_mul (N : Matrix n n F) (X : Matrix (n ⊕ m) (n ⊕ m) F) (y : m) (j : n ⊕ m) :
    (borderE N m * X) (Sum.inr y) j = 0 := by
  simp [Matrix.mul_apply, borderE, Fintype.sum_sum_type]

theorem mul_borderE_inr (N : Matrix n n F) (X : Matrix (n ⊕ m) (n ⊕ m) F) (i : n ⊕ m) (x : m) :
    (X * borderE N m) i (Sum.inr x) = 0 := by
  simp [Matrix.mul_apply, borderE, Fintype.sum_sum_type]

/-- **The adjugate sandwich at two port flags** is the port channel alone. -/
theorem adj_sandwich_ports (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (H : Matrix m m F) (hN : IsUnit N.det) (K : Matrix (n ⊕ m) (n ⊕ m) F) (y0 x0 : m) :
    ∑ a, ∑ b, adjugate (fromBlocks N Q0 P H) (Sum.inr y0) a * K a b *
        adjugate (fromBlocks N Q0 P H) b (Sum.inr x0) =
      N.det ^ 2 * ∑ x, ∑ y, adjugate (schurZ N Q0 P H) y0 x * restoreKernel N Q0 P K x y *
        adjugate (schurZ N Q0 P H) y x0 := by
  rw [adj_sandwich_expand N Q0 P H hN K]
  set A := adjugate (schurZ N Q0 P H) with hA
  have h1 : (borderE N m * K * borderE N m) (Sum.inr y0) (Sum.inr x0) = 0 := by
    rw [Matrix.mul_assoc]; exact borderE_inr_mul _ _ _ _
  have h2 : (borderE N m * K * (borderU N Q0 * A * borderV N P)) (Sum.inr y0) (Sum.inr x0) = 0 :=
    by rw [Matrix.mul_assoc]; exact borderE_inr_mul _ _ _ _
  have h3 : ((borderU N Q0 * A * borderV N P) * K * borderE N m) (Sum.inr y0) (Sum.inr x0) = 0 :=
    mul_borderE_inr _ _ _ _
  rw [h1, h2, h3]
  have hW : (borderU N Q0 * A * borderV N P * K * (borderU N Q0 * A * borderV N P))
      (Sum.inr y0) (Sum.inr x0) =
      ∑ x, ∑ y, A y0 x * restoreKernel N Q0 P K x y * A y x0 := by
    have : borderU N Q0 * A * borderV N P * K * (borderU N Q0 * A * borderV N P) =
        borderU N Q0 * (A * (borderV N P * K * borderU N Q0) * A) * borderV N P := by
      simp only [Matrix.mul_assoc]
    rw [this]
    have hR : borderV N P * K * borderU N Q0 = restoreKernel N Q0 P K := rfl
    rw [hR]
    generalize restoreKernel N Q0 P K = R'
    simp only [Matrix.mul_apply, borderU, borderV, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inr, Matrix.one_apply, Fintype.sum_sum_type, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hW]; ring

end bilinear

end SkewRibbonRecognition
