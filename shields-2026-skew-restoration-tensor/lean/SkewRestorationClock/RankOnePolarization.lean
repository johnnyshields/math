/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/RankOnePolarization.lean (dependency closure of the cell admission)
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring

/-!
# Polarization of normalized rank-one residues

The factor extraction uses the
extreme row and column of a residue matrix. Recovery of the other factor uses equality
of the individual intrinsic series products through the inclusive width, not another
matrix product. The physical pole, normalized residue matrices, and intrinsic product
comparisons are inputs to this algebra.
-/

namespace SkewRestorationClock

/-- The column and row at the normalized entries recover the two factors of one tensor. -/
theorem eq_factors_of_normalized_tensor_eq {ι κ R : Type*} [MulOneClass R]
    (i₀ : ι) (j₀ : κ) {u₁ u : ι → R} {v₁ v : κ → R}
    (hu₁ : u₁ i₀ = 1) (hu : u i₀ = 1) (hv₁ : v₁ j₀ = 1) (hv : v j₀ = 1)
    (h : Matrix.vecMulVec u₁ v₁ = Matrix.vecMulVec u v) : u₁ = u ∧ v₁ = v := by
  constructor
  · funext i
    simpa only [Matrix.vecMulVec_apply, hv₁, hv, mul_one] using
      congrArg (fun A : Matrix ι κ R => A i j₀) h
  · funext j
    simpa only [Matrix.vecMulVec_apply, hu₁, hu, one_mul] using
      congrArg (fun A : Matrix ι κ R => A i₀ j) h

/-- If two normalized tensors add to twice the native tensor, both column factors are
native or both row factors are native. The scalar ring has no zero divisors and `2 ≠ 0`. -/
theorem normalized_tensor_pair_eq_two {ι κ R : Type*} [CommRing R] [IsDomain R]
    (i₀ : ι) (j₀ : κ) {u₁ u₂ u : ι → R} {v₁ v₂ v : κ → R}
    (hu₁ : u₁ i₀ = 1) (hu₂ : u₂ i₀ = 1) (hu : u i₀ = 1)
    (hv₁ : v₁ j₀ = 1) (hv₂ : v₂ j₀ = 1) (hv : v j₀ = 1) (h₂ : (2 : R) ≠ 0)
    (h : Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂ = 2 • Matrix.vecMulVec u v) :
    (u₁ = u ∧ u₂ = u) ∨ (v₁ = v ∧ v₂ = v) := by
  rw [two_smul] at h
  have hcol (i : ι) : u₁ i + u₂ i = u i + u i := by
    simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, hv₁, hv₂, hv, mul_one] using
      congrArg (fun A : Matrix ι κ R => A i j₀) h
  have hrow (j : κ) : v₁ j + v₂ j = v j + v j := by
    simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, hu₁, hu₂, hu, one_mul] using
      congrArg (fun A : Matrix ι κ R => A i₀ j) h
  have hleft (i : ι) : u₂ i = u i - (u₁ i - u i) := by
    calc
      _ = (u₁ i + u₂ i) - u₁ i := by ring
      _ = _ := by rw [hcol i]; ring
  have hright (j : κ) : v₂ j = v j - (v₁ j - v j) := by
    calc
      _ = (v₁ j + v₂ j) - v₁ j := by ring
      _ = _ := by rw [hrow j]; ring
  have hdev (i : ι) (j : κ) : (u₁ i - u i) * (v₁ j - v j) = 0 := by
    have hij := congrArg (fun A : Matrix ι κ R => A i j) h
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at hij
    rw [hleft i, hright j] at hij
    have hdouble : 2 * ((u₁ i - u i) * (v₁ j - v j)) = 0 := by
      calc
        _ = u₁ i * v₁ j + (u i - (u₁ i - u i)) * (v j - (v₁ j - v j)) -
            (u i * v j + u i * v j) := by ring
        _ = 0 := sub_eq_zero.mpr hij
    exact (mul_eq_zero.mp hdouble).resolve_left h₂
  classical
  by_cases hleft₁ : u₁ = u
  · left
    refine ⟨hleft₁, funext fun i => ?_⟩
    have hi := hcol i
    rw [hleft₁] at hi
    exact add_left_cancel hi
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hleft₁
    have hright₁ : v₁ = v := funext fun j =>
      sub_eq_zero.mp ((mul_eq_zero.mp (hdev i j)).resolve_left (sub_ne_zero.mpr hi))
    refine ⟨hright₁, funext fun j => ?_⟩
    have hj := hrow j
    rw [hright₁] at hj
    exact add_left_cancel hj

section Series

variable {R : Type*} [CommRing R]

/-- A unit series can be canceled modulo `z^n` even if the matching factor is known only
modulo `z^n`. Here `trunc n` retains precisely the coefficients in degrees less than `n`. -/
theorem trunc_eq_of_trunc_mul_eq_of_isUnit (n : ℕ) {a b c d : PowerSeries R}
    (ha : IsUnit a) (hab : PowerSeries.trunc n a = PowerSeries.trunc n b)
    (h : PowerSeries.trunc n (a * c) = PowerSeries.trunc n (b * d)) :
    PowerSeries.trunc n c = PowerSeries.trunc n d := by
  have h' : PowerSeries.trunc n (a * c) = PowerSeries.trunc n (a * d) := by
    calc
      _ = PowerSeries.trunc n (b * d) := h
      _ = PowerSeries.trunc n ((PowerSeries.trunc n b : PowerSeries R) * d) :=
        (PowerSeries.trunc_trunc_mul b d).symm
      _ = PowerSeries.trunc n ((PowerSeries.trunc n a : PowerSeries R) * d) := by rw [hab]
      _ = _ := PowerSeries.trunc_trunc_mul a d
  obtain ⟨u, rfl⟩ := ha
  have hh := congrArg (fun p : Polynomial R =>
    PowerSeries.trunc n ((↑u⁻¹ : PowerSeries R) * (p : PowerSeries R))) h'
  simpa only [PowerSeries.trunc_mul_trunc, Units.inv_mul_cancel_left] using hh

/-- With a fixed intrinsic truncated product, agreement of either normalized factor
recovers the other. In particular no integral-domain hypothesis on the truncated ring
is needed. -/
theorem trunc_coframe_factors_eq (n : ℕ) {a b u v : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hproduct : PowerSeries.trunc n (a * b) = PowerSeries.trunc n (u * v))
    (hfactor : PowerSeries.trunc n a = PowerSeries.trunc n u ∨
      PowerSeries.trunc n b = PowerSeries.trunc n v) :
    PowerSeries.trunc n a = PowerSeries.trunc n u ∧
      PowerSeries.trunc n b = PowerSeries.trunc n v := by
  rcases hfactor with hleft | hright
  · exact ⟨hleft, (trunc_eq_of_trunc_mul_eq_of_isUnit n
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one))
      hleft.symm hproduct.symm).symm⟩
  · have hswap : PowerSeries.trunc n (v * u) = PowerSeries.trunc n (b * a) := by
      rw [mul_comm v u, mul_comm b a]
      exact hproduct.symm
    exact ⟨(trunc_eq_of_trunc_mul_eq_of_isUnit n
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hv]; exact isUnit_one))
      hright.symm hswap).symm, hright⟩

/-- The output column in degrees `0, …, w`. -/
noncomputable def coframeColumn (w : ℕ) (p : PowerSeries R) (i : Fin (w + 1)) : R :=
  PowerSeries.coeff i.val p

/-- The input row in reversed coefficient order; its last entry is the constant. -/
noncomputable def coframeRow (w : ℕ) (p : PowerSeries R) (j : Fin (w + 1)) : R :=
  coframeColumn w p j.rev

private theorem coframeColumn_eq_iff {w : ℕ} {p q : PowerSeries R} :
    coframeColumn w p = coframeColumn w q ↔ PowerSeries.trunc (w + 1) p =
      PowerSeries.trunc (w + 1) q := by
  constructor
  · intro h
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · simpa only [coframeColumn, PowerSeries.coeff_trunc, ite_eq_left hk] using
        congrFun h (⟨k, hk⟩ : Fin (w + 1))
    · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]
  · intro h
    funext i
    simpa only [coframeColumn, PowerSeries.coeff_trunc, ite_eq_left i.isLt] using
      congrArg (fun P : Polynomial R => P.coeff i.val) h

private theorem coframeRow_eq_iff {w : ℕ} {p q : PowerSeries R} :
    coframeRow w p = coframeRow w q ↔ PowerSeries.trunc (w + 1) p =
      PowerSeries.trunc (w + 1) q := by
  rw [← coframeColumn_eq_iff]
  constructor
  · intro h
    funext i
    simpa only [coframeRow, Fin.rev_rev] using congrFun h i.rev
  · intro h
    funext i
    exact congrFun h i.rev

/-- The matrix of the normalized residue factors, omitting the common residue sign. -/
noncomputable def coframeTensor (w : ℕ) (u v : PowerSeries R) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) R :=
  Matrix.vecMulVec (coframeColumn w u) (coframeRow w v)

private theorem coframeColumn_zero {w : ℕ} {p : PowerSeries R} :
    coframeColumn w p 0 = PowerSeries.constantCoeff p := by
  simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem coframeRow_last {w : ℕ} {p : PowerSeries R} :
    coframeRow w p (Fin.last w) = PowerSeries.constantCoeff p := by
  rw [coframeRow, Fin.rev_last, coframeColumn_zero]

/-- The one-occurrence comparison returns both normalized series through degree `w`. -/
theorem trunc_factors_of_normalized_coframe_tensor_eq (w : ℕ) {a b u v : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (h : coframeTensor w a b = coframeTensor w u v) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) u ∧
      PowerSeries.trunc (w + 1) b = PowerSeries.trunc (w + 1) v := by
  obtain ⟨hleft, hright⟩ := eq_factors_of_normalized_tensor_eq 0 (Fin.last w)
    (coframeColumn_zero.trans ha) (coframeColumn_zero.trans hu)
    (coframeRow_last.trans hb) (coframeRow_last.trans hv) h
  exact ⟨coframeColumn_eq_iff.mp hleft, coframeRow_eq_iff.mp hright⟩

end Series

/-- The two-occurrence comparison returns both factors in both readings through degree `w`
when each individual unreversed series product agrees with the native product. -/
theorem trunc_factors_of_normalized_coframe_pair_eq_two {R : Type*} [CommRing R] [IsDomain R]
    (w : ℕ) {a₁ a₂ b₁ b₂ u v : PowerSeries R}
    (ha₁ : PowerSeries.constantCoeff a₁ = 1) (ha₂ : PowerSeries.constantCoeff a₂ = 1)
    (hb₁ : PowerSeries.constantCoeff b₁ = 1) (hb₂ : PowerSeries.constantCoeff b₂ = 1)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (h₂ : (2 : R) ≠ 0)
    (h : coframeTensor w a₁ b₁ + coframeTensor w a₂ b₂ = 2 • coframeTensor w u v)
    (hprod₁ : PowerSeries.trunc (w + 1) (a₁ * b₁) = PowerSeries.trunc (w + 1) (u * v))
    (hprod₂ : PowerSeries.trunc (w + 1) (a₂ * b₂) = PowerSeries.trunc (w + 1) (u * v)) :
    (PowerSeries.trunc (w + 1) a₁ = PowerSeries.trunc (w + 1) u ∧
      PowerSeries.trunc (w + 1) b₁ = PowerSeries.trunc (w + 1) v) ∧
    (PowerSeries.trunc (w + 1) a₂ = PowerSeries.trunc (w + 1) u ∧
      PowerSeries.trunc (w + 1) b₂ = PowerSeries.trunc (w + 1) v) := by
  rcases normalized_tensor_pair_eq_two 0 (Fin.last w)
    (coframeColumn_zero.trans ha₁) (coframeColumn_zero.trans ha₂) (coframeColumn_zero.trans hu)
    (coframeRow_last.trans hb₁) (coframeRow_last.trans hb₂) (coframeRow_last.trans hv) h₂ h with
    ⟨hleft₁, hleft₂⟩ | ⟨hright₁, hright₂⟩
  · exact ⟨trunc_coframe_factors_eq (w + 1) hu hv hprod₁
        (Or.inl (coframeColumn_eq_iff.mp hleft₁)),
      trunc_coframe_factors_eq (w + 1) hu hv hprod₂
        (Or.inl (coframeColumn_eq_iff.mp hleft₂))⟩
  · exact ⟨trunc_coframe_factors_eq (w + 1) hu hv hprod₁
        (Or.inr (coframeRow_eq_iff.mp hright₁)),
      trunc_coframe_factors_eq (w + 1) hu hv hprod₂
        (Or.inr (coframeRow_eq_iff.mp hright₂))⟩

end SkewRestorationClock
