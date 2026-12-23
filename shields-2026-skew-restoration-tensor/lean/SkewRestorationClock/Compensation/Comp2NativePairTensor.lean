/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NativePairTensor.lean (dependency closure of the cell admission)
import SkewRestorationClock.RankOnePolarization

/-!
# `lem:native-pair`: the residue sum `k e e_w^t` and the factors of its occurrences

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "For \(k=1,2\) actual occurrences at this pole the residue sum is thus
\(k e e_w^{\mathsf t}\).  [...] each occurrence \(C\) in reading \(\sigma\) contributes the column
\(U_C/U_{H^\sigma}\) times the reversed row of \(U_{C^*}/U_{H^{-\sigma}}\), evaluated at the pole
through degree \(w\).  Both series have constant one.  For \(k=1\) the last column and first row of
\(e e_w^{\mathsf t}\) therefore give the two series separately, both equal to one.  For \(k=2\) the
tensor argument of \Cref{lem:span-head} makes one factor common to the two occurrences.  The
products of the two series agree, being the same intrinsic product divided by the common exterior
product.  Hence the other factor is common too, and the sum again gives both series equal to one."

The residue matrix of an occurrence is `coframeTensor w a b` (column `a` in degrees `0..w`, reversed
row `b`), `e e_w^t` is `coframeTensor w 1 1` (`coframeTensor_one`).

* `residue_factors_one`: one occurrence, `coframeTensor w a b = coframeTensor w 1 1` gives
  `a ≡ 1` and `b ≡ 1` modulo `z^{w+1}`.
* `residue_factors_two`: two occurrences, `coframeTensor w a₁ b₁ + coframeTensor w a₂ b₂ =
  2 • coframeTensor w 1 1`, with the products `a₁ b₁`, `a₂ b₂` agreeing modulo `z^{w+1}` (the only
  hypothesis on the products), give `a_i ≡ 1` and `b_i ≡ 1`.  `RankOnePolarization` has the
  statement with each product equal to the native product `1`; here the products need only agree
  with each other.

The identification of the residue of a head block with these tensors (`eq:border`) is not part of
this module.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries

section Tensor

variable {R : Type*} [CommRing R]

/-- **The native residue tensor `e e_w^t`**: the unit at `(0, w)`. -/
theorem coframeTensor_one (w : ℕ) (i j : Fin (w + 1)) :
    coframeTensor w (1 : PowerSeries R) 1 i j =
      if i = 0 ∧ j = Fin.last w then 1 else 0 := by
  have hc : coframeColumn w (1 : PowerSeries R) i = if i = 0 then 1 else 0 := by
    simp only [coframeColumn, PowerSeries.coeff_one, Fin.ext_iff, Fin.val_zero]
  have hr : coframeRow w (1 : PowerSeries R) j = if j = Fin.last w then 1 else 0 := by
    simp only [coframeRow, coframeColumn, PowerSeries.coeff_one]
    by_cases h : j = Fin.last w
    · subst h; simp
    · have h' : (j.rev : ℕ) ≠ 0 := by
        intro h0
        apply h
        apply Fin.ext
        rw [Fin.val_rev] at h0
        simp only [Fin.val_last]
        have := j.isLt
        omega
      simp only [h', h, ite_false]
  simp only [coframeTensor, Matrix.vecMulVec_apply, hc, hr]
  by_cases h1 : i = 0 <;> by_cases h2 : j = Fin.last w <;> simp [h1, h2]

private theorem column_eq_iff {w : ℕ} {p q : PowerSeries R} :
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

private theorem row_eq_iff {w : ℕ} {p q : PowerSeries R} :
    coframeRow w p = coframeRow w q ↔ PowerSeries.trunc (w + 1) p =
      PowerSeries.trunc (w + 1) q := by
  rw [← column_eq_iff]
  constructor
  · intro h
    funext i
    simpa only [coframeRow, Fin.rev_rev] using congrFun h i.rev
  · intro h
    funext i
    exact congrFun h i.rev

/-- **One occurrence.** -/
theorem residue_factors_one (w : ℕ) {a b : PowerSeries R}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : coframeTensor w a b = coframeTensor w 1 1) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) 1 ∧
      PowerSeries.trunc (w + 1) b = PowerSeries.trunc (w + 1) 1 :=
  trunc_factors_of_normalized_coframe_tensor_eq w ha hb (map_one _) (map_one _) h

end Tensor

section Two

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Two occurrences with a common intrinsic product.** -/
theorem residue_factors_two (w : ℕ) {a₁ a₂ b₁ b₂ : PowerSeries R}
    (ha₁ : constantCoeff a₁ = 1) (ha₂ : constantCoeff a₂ = 1)
    (hb₁ : constantCoeff b₁ = 1) (hb₂ : constantCoeff b₂ = 1) (h₂ : (2 : R) ≠ 0)
    (h : coframeTensor w a₁ b₁ + coframeTensor w a₂ b₂ = 2 • coframeTensor w 1 1)
    (hprod : PowerSeries.trunc (w + 1) (a₁ * b₁) = PowerSeries.trunc (w + 1) (a₂ * b₂)) :
    (PowerSeries.trunc (w + 1) a₁ = PowerSeries.trunc (w + 1) 1 ∧
        PowerSeries.trunc (w + 1) b₁ = PowerSeries.trunc (w + 1) 1) ∧
      (PowerSeries.trunc (w + 1) a₂ = PowerSeries.trunc (w + 1) 1 ∧
        PowerSeries.trunc (w + 1) b₂ = PowerSeries.trunc (w + 1) 1) := by
  have c0 : ∀ {p : PowerSeries R}, coframeColumn w p 0 = constantCoeff p := fun {p} => by
    simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have rl : ∀ {p : PowerSeries R}, coframeRow w p (Fin.last w) = constantCoeff p := fun {p} => by
    rw [coframeRow, Fin.rev_last, c0]
  have one0 : coframeColumn w (1 : PowerSeries R) 0 = 1 := by rw [c0]; exact map_one _
  have oneL : coframeRow w (1 : PowerSeries R) (Fin.last w) = 1 := by rw [rl]; exact map_one _
  rcases normalized_tensor_pair_eq_two 0 (Fin.last w) (c0.trans ha₁) (c0.trans ha₂) one0
    (rl.trans hb₁) (rl.trans hb₂) oneL h₂ h with ⟨hl₁, hl₂⟩ | ⟨hr₁, hr₂⟩
  · -- the column factors are native; the rows follow from the products and the sum
    have ta₁ := column_eq_iff.mp hl₁
    have ta₂ := column_eq_iff.mp hl₂
    have hu : IsUnit (1 : PowerSeries R) := isUnit_one
    have tb : PowerSeries.trunc (w + 1) b₁ = PowerSeries.trunc (w + 1) b₂ := by
      have e1 : PowerSeries.trunc (w + 1) (a₁ * b₁) = PowerSeries.trunc (w + 1) b₁ := by
        rw [← PowerSeries.trunc_trunc_mul, ta₁, PowerSeries.trunc_trunc_mul, one_mul]
      have e2 : PowerSeries.trunc (w + 1) (a₂ * b₂) = PowerSeries.trunc (w + 1) b₂ := by
        rw [← PowerSeries.trunc_trunc_mul, ta₂, PowerSeries.trunc_trunc_mul, one_mul]
      rw [← e1, ← e2]; exact hprod
    have hrow : ∀ j, coframeRow w b₁ j + coframeRow w b₂ j =
        coframeRow w 1 j + coframeRow w 1 j := by
      intro j
      have := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) R => A 0 j) h
      simp only [Matrix.add_apply, Matrix.smul_apply, coframeTensor, Matrix.vecMulVec_apply,
        c0.trans ha₁, c0.trans ha₂, one0, one_mul, two_smul] at this
      exact this
    have hr₁ : coframeRow w b₁ = coframeRow w 1 := by
      funext j
      have hb12 : coframeRow w b₁ j = coframeRow w b₂ j := congrFun (row_eq_iff.mpr tb) j
      have := hrow j
      rw [← hb12] at this
      have h2 : (2 : R) * (coframeRow w b₁ j - coframeRow w 1 j) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h₂)
    refine ⟨⟨ta₁, row_eq_iff.mp hr₁⟩, ⟨ta₂, ?_⟩⟩
    rw [← tb]; exact row_eq_iff.mp hr₁
  · have tb₁ := row_eq_iff.mp hr₁
    have tb₂ := row_eq_iff.mp hr₂
    have ta : PowerSeries.trunc (w + 1) a₁ = PowerSeries.trunc (w + 1) a₂ := by
      have e1 : PowerSeries.trunc (w + 1) (a₁ * b₁) = PowerSeries.trunc (w + 1) a₁ := by
        rw [← PowerSeries.trunc_trunc_mul_trunc, tb₁]
        simp
      have e2 : PowerSeries.trunc (w + 1) (a₂ * b₂) = PowerSeries.trunc (w + 1) a₂ := by
        rw [← PowerSeries.trunc_trunc_mul_trunc, tb₂]
        simp
      rw [← e1, ← e2]; exact hprod
    have hcol : ∀ i, coframeColumn w a₁ i + coframeColumn w a₂ i =
        coframeColumn w 1 i + coframeColumn w 1 i := by
      intro i
      have := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) R => A i (Fin.last w)) h
      simp only [Matrix.add_apply, Matrix.smul_apply, coframeTensor, Matrix.vecMulVec_apply,
        rl.trans hb₁, rl.trans hb₂, oneL, mul_one, two_smul] at this
      exact this
    have hc₁ : coframeColumn w a₁ = coframeColumn w 1 := by
      funext i
      have ha12 : coframeColumn w a₁ i = coframeColumn w a₂ i := congrFun (column_eq_iff.mpr ta) i
      have := hcol i
      rw [← ha12] at this
      have h2 : (2 : R) * (coframeColumn w a₁ i - coframeColumn w 1 i) = 0 := by
        linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h₂)
    refine ⟨⟨column_eq_iff.mp hc₁, tb₁⟩, ⟨?_, tb₂⟩⟩
    rw [← ta]; exact column_eq_iff.mp hc₁

end Two

end SkewRestorationClock.Compensation
