/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedTransport.lean (neutral strip)
import SkewRestorationClock.Domino.MixedIdempotents
import SkewRestorationClock.Domino.CyclicPeriodSum

/-!
# Transport of the mixed identity to the evaluation basis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:mixed`, `eq:columns`, `eq:disjoint`).

`evalAt_cycApply`: the evaluation `x ↦ (x(s ζ^i))_i` intertwines the action of an operator `P` on
`𝒜` with the action of its transformed matrix.  Evaluation is a ring homomorphism, so the defect of
the mixed identity on `𝒜` (`mixErrA`) evaluates to the defect `mixErr` of the transformed matrices
on the evaluation vectors (`evalAt_mixErrA`).  If the defect on `𝒜` vanishes through degree `2p - 1`
(the mixed identity modulo `t²`), the defect of the transformed matrices on the vectors of the
monomials has order at least `2p` (`ordGe_mixErr_evec`), and so the column identity holds to order
`2` (`columns_of_mixed_mod`) and `eq:disjoint` follows (`disjoint_of_mixed_mod`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries Matrix

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ}

/-- The evaluation of a series of `𝒜` is the Fourier matrix applied to the phases. -/
theorem evalAt_eq_fourier (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (i : Fin p)
    (u : K⟦X⟧) :
    evalAt K' ζ i u = (fourier p (HahnSeries.C ζ : LaurentSeries K') (sL K') *ᵥ
      fun b => subP K' p hp.ne' (phaseVec p u b)) i := by
  rw [evalAt_eq_sum hp hζ.pow_eq_one, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [single_eq_sL_pow, map_pow]
  simp only [fourier, Matrix.of_apply, phaseVec]
  ring

/-- **The evaluation intertwines an operator with its transformed matrix.** -/
theorem evalAt_cycApply (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (P : Matrix (Fin p) (Fin p) K⟦X⟧) (x : K⟦X⟧) (i : Fin p) :
    evalAt K' ζ i (cycApply P x) =
      (transformE (HahnSeries.C ζ) (sL K') (P.map (subP K' p hp.ne')) *ᵥ
        fun j : Fin p => evalAt K' ζ j x) i := by
  have hζL := isPrimitiveRoot_C (K' := K') hζ
  have hF' := fourierInv_mul_fourier hζL hp (natCast_laurent_ne_zero hpK) (sL_ne_zero (K' := K'))
  set F := fourier p (HahnSeries.C ζ : LaurentSeries K') (sL K') with hF
  set ι := subP (K := K) K' p hp.ne' with hι
  have h1 : (fun j : Fin p => evalAt K' ζ j x) = F *ᵥ fun b => ι (phaseVec p x b) := by
    funext j; exact evalAt_eq_fourier hp hζ j x
  have h2 : evalAt K' ζ i (cycApply P x) =
      (F *ᵥ fun b => ι (phaseVec p (cycApply P x) b)) i := evalAt_eq_fourier hp hζ i _
  have h3 : (fun b => ι (phaseVec p (cycApply P x) b)) =
      P.map ι *ᵥ fun b => ι (phaseVec p x b) := by
    funext b
    rw [phaseVec_cycApply, RingHom.map_mulVec]
    rfl
  have hm : (F * P.map ι * fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K')) * F =
      F * P.map ι := by
    rw [Matrix.mul_assoc, hF', Matrix.mul_one]
  rw [h2, h3, h1, Matrix.mulVec_mulVec]
  unfold transformE
  rw [← hF, Matrix.mulVec_mulVec, hm]

/-- The defect of the mixed identity for the operators `P`, `Q` on `𝒜`. -/
noncomputable def mixErrA (P Q : Matrix (Fin p) (Fin p) K⟦X⟧) (x y : K⟦X⟧) : K⟦X⟧ :=
  (cycApply P x * cycApply Q y + cycApply P y * cycApply Q x) -
    (cycApply P (x * cycApply Q y + y * cycApply Q x) +
      cycApply Q (x * cycApply P y + y * cycApply P x))

/-- **Evaluation carries the defect on `𝒜` to the defect of the transformed matrices.** -/
theorem evalAt_mixErrA (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (P Q : Matrix (Fin p) (Fin p) K⟦X⟧) (x y : K⟦X⟧) (i : Fin p) :
    evalAt K' ζ i (mixErrA P Q x y) =
      mixErr (transformE (HahnSeries.C ζ) (sL K') (P.map (subP K' p hp.ne')))
        (transformE (HahnSeries.C ζ) (sL K') (Q.map (subP K' p hp.ne')))
        (fun j : Fin p => evalAt K' ζ j x) (fun j : Fin p => evalAt K' ζ j y) i := by
  unfold mixErrA mixErr
  simp only [map_sub, map_add, map_mul, evalAt_cycApply hp hζ hpK, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply]
  rfl

/-- A series with no coefficients below degree `2p` evaluates to order at least `2p`. -/
theorem ordGe_evalAt_of_coeff {ζ : K'} (i : ℕ) {f : K⟦X⟧} (h : ∀ n, n < 2 * p → coeff n f = 0) :
    OrdGe (2 * (p : ℤ)) (evalAt K' ζ i f) := fun e he => by
  rw [coeff_evalAt]
  by_cases he0 : e < 0
  · simp [he0]
  · simp only [he0, ite_false, h e.natAbs (by omega), map_zero, mul_zero]

theorem evalAt_X_pow_eq_evec {ζ : K'} (a : Fin p) :
    (fun j : Fin p => evalAt K' ζ j (X ^ (a : ℕ) : K⟦X⟧)) = evec p ζ a := by
  funext j
  rw [evec, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, fourier, Matrix.of_apply, map_pow, evalAt_X, mul_pow, ← pow_mul]
  rw [mul_comm]

/-- **The mixed identity modulo `t²` gives order `2p` on the monomial evaluation vectors.** -/
theorem ordGe_mixErr_evec (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (Dm Bm : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hM : ∀ x y : K⟦X⟧, ∀ n, n < 2 * p → coeff n (mixErrA Dm Bm x y) = 0) (a b i : Fin p) :
    OrdGe (2 * (p : ℤ))
      (mixErr (transformE (HahnSeries.C ζ) (sL K') (Dm.map (subP K' p hp.ne')))
        (transformE (HahnSeries.C ζ) (sL K') (Bm.map (subP K' p hp.ne')))
        (evec p ζ a) (evec p ζ b) i) := by
  rw [← evalAt_X_pow_eq_evec (K := K) a, ← evalAt_X_pow_eq_evec (K := K) b,
    ← evalAt_mixErrA hp hζ hpK Dm Bm (X ^ (a : ℕ)) (X ^ (b : ℕ)) i]
  exact ordGe_evalAt_of_coeff i (hM _ _)

/-- **`eq:columns` to order `2`, from the mixed identity modulo `t²`.** -/
theorem columns_of_mixed_mod (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (Dm Bm : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hM : ∀ x y : K⟦X⟧, ∀ n, n < 2 * p → coeff n (mixErrA Dm Bm x y) = 0) (i j k : Fin p) :
    OrdGe 2 (tSeries p ζ (fun a b => Dm a b) i j * tSeries p ζ (fun a b => Bm a b) i k +
        tSeries p ζ (fun a b => Dm a b) i k * tSeries p ζ (fun a b => Bm a b) i j -
      (tSeries p ζ (fun a b => Dm a b) i j * tSeries p ζ (fun a b => Bm a b) j k +
        tSeries p ζ (fun a b => Dm a b) i k * tSeries p ζ (fun a b => Bm a b) k j +
        tSeries p ζ (fun a b => Bm a b) i j * tSeries p ζ (fun a b => Dm a b) j k +
        tSeries p ζ (fun a b => Bm a b) i k * tSeries p ζ (fun a b => Dm a b) k j)) := by
  have := columns_identity_ord hp hζ hpK
    (transformE (HahnSeries.C ζ) (sL K') (Dm.map (subP K' p hp.ne')))
    (transformE (HahnSeries.C ζ) (sL K') (Bm.map (subP K' p hp.ne')))
    (ordGe_mixErr_evec hp hζ hpK Dm Bm hM) i j k
  simpa only [transformE_map_apply hp] using this

/-- **`eq:disjoint`, from the mixed identity modulo `t²` and the diagonal orders.** -/
theorem disjoint_of_mixed_mod (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (Dm Bm : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hM : ∀ x y : K⟦X⟧, ∀ n, n < 2 * p → coeff n (mixErrA Dm Bm x y) = 0)
    (hDd : ∀ j : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => Dm a b) j j))
    (hBd : ∀ j : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun a b => Bm a b) j j))
    (i j : Fin p) :
    OrdGe 2 (tSeries p ζ (fun a b => Dm a b) i j * tSeries p ζ (fun a b => Bm a b) i j) := by
  have hord : ∀ (M : Matrix (Fin p) (Fin p) K⟦X⟧) (a b : Fin p),
      OrdGe (1 - (p : ℤ)) (tSeries p ζ (fun c d => M c d) a b) := fun M a b e he => by
    rw [coeff_tSeries]
    exact tCoeff_eq_zero_of_lt _ _ _ he
  have hcol := columns_of_mixed_mod hp hζ hpK Dm Bm hM i j j
  let D' : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun c d => Dm c d) a b
  let B' : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun c d => Bm c d) a b
  exact disjoint_ord h2 D' B' i j (hord Dm i j) (hord Bm i j) (hDd j) (hBd j) hcol

end SkewRestorationClock.Domino
