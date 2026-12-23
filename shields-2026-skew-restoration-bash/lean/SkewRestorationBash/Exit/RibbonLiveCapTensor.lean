/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkPole
import SkewRestorationBash.RankOnePolarization

/-!
# The pole tensor of a live window as a coframe tensor

The gauge conjugate of the embedded tensor of the pole column \(u\) and pole row \(v\) is minus
the coframe tensor of two power series whose constant coefficients are the entries of \(u\) at the
deleted column and of \(v\) at the deleted row.
-/

open scoped Matrix

namespace SkewRestorationBash

section Tensor

variable {s L : Type*} [Fintype s] [DecidableEq s] [CommRing L] {w : ℕ}

/-- The embedded tensor of a column and a row is minus the outer product of their pushforwards. -/
theorem embed_vecMulVec (rows cols : s ↪ Fin (w + 1)) (u v : s → L) :
    embeddedNegativeInverse rows cols (Matrix.vecMulVec u v) =
      -Matrix.vecMulVec (fun a => ∑ j, if cols j = a then u j else 0)
        (fun b => ∑ i, if rows i = b then v i else 0) := by
  ext a b
  rw [embed_apply]
  simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

/-- Conjugation of an outer product is the outer product of the transported factors. -/
theorem normalizedInverse_vecMulVec (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) L)ˣ)
    (x y : Fin (w + 1) → L) :
    normalizedInverse G (Matrix.vecMulVec x y) =
      Matrix.vecMulVec ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) L) *ᵥ x)
        (Matrix.vecMul y (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) L)) := by
  simp only [normalizedInverse, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- The pole tensor of a live window is minus a coframe tensor with unit constants. -/
theorem pole_tensor_coframe {a : ℕ → L} (h₀ : a 0 = 1) (rows cols : s ↪ Fin (w + 1))
    (u v : s → L) (bot top : s) (hbot : cols bot = 0) (htop : rows top = Fin.last w)
    (hu : u bot = 1) (hv : v top = 1) :
    ∃ p q : PowerSeries L, PowerSeries.constantCoeff p = 1 ∧ PowerSeries.constantCoeff q = 1 ∧
      (∀ i : Fin (w + 1), PowerSeries.coeff i.val p =
        ((↑(toeplitzGaugeUnit (w + 1) h₀)⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) L) *ᵥ
          fun b => ∑ j, if cols j = b then u j else 0) i) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) h₀)
          (embeddedNegativeInverse rows cols (Matrix.vecMulVec u v)) = -coframeTensor w p q := by
  let uh : Fin (w + 1) → L := fun b => ∑ j, if cols j = b then u j else 0
  let vh : Fin (w + 1) → L := fun b => ∑ i, if rows i = b then v i else 0
  let x : Fin (w + 1) → L := (↑(toeplitzGaugeUnit (w + 1) h₀)⁻¹ :
    Matrix (Fin (w + 1)) (Fin (w + 1)) L) *ᵥ uh
  let y : Fin (w + 1) → L := Matrix.vecMul vh (↑(toeplitzGaugeUnit (w + 1) h₀) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) L)
  let p : PowerSeries L := PowerSeries.mk fun k => if hk : k < w + 1 then x ⟨k, hk⟩ else 0
  let q : PowerSeries L := PowerSeries.mk fun k => if hk : k < w + 1 then y (⟨k, hk⟩ : Fin (w + 1)).rev else 0
  have hneg : normalizedInverse (toeplitzGaugeUnit (w + 1) h₀)
      (embeddedNegativeInverse rows cols (Matrix.vecMulVec u v)) =
      -Matrix.vecMulVec x y := by
    rw [embed_vecMulVec]
    simp only [normalizedInverse, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul]
    rfl
  have hp : coframeColumn w p = x := by
    funext i
    rw [coframeColumn, PowerSeries.coeff_mk, dif_pos i.isLt]
  have hq : coframeRow w q = y := by
    funext j
    rw [coframeRow, coframeColumn, PowerSeries.coeff_mk, dif_pos (Fin.rev j).isLt]
    show y (⟨(Fin.rev j).val, (Fin.rev j).isLt⟩ : Fin (w + 1)).rev = y j
    rw [Fin.eta, Fin.rev_rev]
  have huh : uh 0 = 1 := by
    simp only [uh]
    rw [Finset.sum_eq_single bot]
    · rw [if_pos hbot, hu]
    · intro j _ hj
      rw [if_neg (fun h => hj (cols.injective (h.trans hbot.symm)))]
    · simp
  have hvh : vh (Fin.last w) = 1 := by
    simp only [vh]
    rw [Finset.sum_eq_single top]
    · rw [if_pos htop, hv]
    · intro i _ hi
      rw [if_neg (fun h => hi (rows.injective (h.trans htop.symm)))]
    · simp
  refine ⟨p, q, ?_, ?_, fun i => congrFun hp i, ?_⟩
  · have h0 : coframeColumn w p 0 = PowerSeries.constantCoeff p := by
      simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← h0, hp]
    change (Shields.toeplitzLower (Shields.recipCoeff a) (w + 1) *ᵥ uh) 0 = 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [Shields.toeplitzLower_apply, huh]
    · intro k _ hk
      have : ¬ k.val ≤ (0 : Fin (w + 1)).val := fun h => hk (Fin.ext (by simpa using h))
      rw [Shields.toeplitzLower_apply, if_neg this, zero_mul]
    · simp
  · have h0 : coframeRow w q (Fin.last w) = PowerSeries.constantCoeff q := by
      rw [coframeRow, Fin.rev_last]
      simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← h0, hq]
    change (Matrix.vecMul vh (Shields.toeplitzLower a (w + 1))) (Fin.last w) = 1
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last w)]
    · simp [Shields.toeplitzLower_apply, hvh, h₀]
    · intro b _ hb
      have : ¬ (Fin.last w).val ≤ b.val := fun h =>
        hb (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp b.isLt) h))
      simp only [Shields.toeplitzLower_apply, if_neg this, mul_zero]
    · simp
  · rw [hneg, coframeTensor, hp, hq]

end Tensor

end SkewRestorationBash
