/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.MvPolynomial.Eval
import SkewRibbonThickening.BoundaryBoard

/-!
# Polynomial coordinate presentations of the boundary streams

In `eq:streams` every nonconstant inverse coefficient is obtained by ring
operations from the degree-zero inverse. Consequently selected positive-period
variables may be kept as polynomial variables, including when their physical
index also occurs in other entries of the same coefficient.
-/

open scoped BigOperators Matrix

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard Matrix

variable {r : ℕ}

/-- Inverse coefficients with the degree-zero inverse already in the fixed coefficient ring. -/
def inverseFrom {R : Type*} [Ring R] (D₀ : Matrix (Fin r) (Fin r) R)
    (g : ℤ → Matrix (Fin r) (Fin r) R) : ℕ → Matrix (Fin r) (Fin r) R
  | 0 => D₀
  | n + 1 => D₀ * (-(∑ i : Fin (n + 1), g (i.val + 1 : ℕ) * inverseFrom D₀ g (n - i.val)))
termination_by n => n
decreasing_by omega

@[simp] theorem inverseFrom_zero {R : Type*} [Ring R] (D₀ : Matrix (Fin r) (Fin r) R)
    (g : ℤ → Matrix (Fin r) (Fin r) R) : inverseFrom D₀ g 0 = D₀ := by
  rw [inverseFrom]

private theorem inverseFrom_succ {R : Type*} [Ring R] (D₀ : Matrix (Fin r) (Fin r) R)
    (g : ℤ → Matrix (Fin r) (Fin r) R) (n : ℕ) : inverseFrom D₀ g (n + 1) =
      D₀ * (-(∑ i : Fin (n + 1), g (i.val + 1 : ℕ) * inverseFrom D₀ g (n - i.val))) := by
  rw [inverseFrom]

/-- Evaluation commutes with the positive-degree inverse recurrence. -/
theorem map_inverseFrom {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (D₀ : Matrix (Fin r) (Fin r) R) (g : ℤ → Matrix (Fin r) (Fin r) R) (n : ℕ) :
    (inverseFrom D₀ g n).map f = inverseFrom (D₀.map f) (fun k => (g k).map f) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [inverseFrom_zero]
    | succ n =>
      rw [inverseFrom_succ, inverseFrom_succ]
      change f.mapMatrix (D₀ * (-(∑ i : Fin (n + 1),
        g (i.val + 1 : ℕ) * inverseFrom D₀ g (n - i.val)))) = _
      simp only [map_mul, map_neg, map_sum]
      have he : (∑ i : Fin (n + 1),
          f.mapMatrix (g (i.val + 1 : ℕ)) * f.mapMatrix (inverseFrom D₀ g (n - i.val))) =
          ∑ i : Fin (n + 1),
            (g (i.val + 1 : ℕ)).map f * inverseFrom (D₀.map f)
              (fun k => (g k).map f) (n - i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun M => (g (i.val + 1 : ℕ)).map f * M)
          (ih (n - i.val) (by omega))
      rw [he]
      rfl

/-- The ring recurrence specializes to the native inverse recurrence in the fraction field. -/
theorem inverseFrom_eq_native {K : Type*} [Field K] (g : ℤ → Matrix (Fin r) (Fin r) K)
    (n : ℕ) : inverseFrom (g 0)⁻¹ g n = inverseCoeff g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [inverseFrom_zero, inverseCoeff_zero]
    | succ n =>
      rw [inverseFrom_succ, inverseCoeff_succ]
      have he : (∑ l : Fin (n + 1), g (l.val + 1 : ℕ) * inverseFrom (g 0)⁻¹ g (n - l.val)) =
          ∑ l : Fin (n + 1), g (l.val + 1 : ℕ) * inverseCoeff g (n - l.val) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [ih (n - l.val) (by omega)]
      rw [he]

/-- The finite Laurent convolution with its base inverse kept separate. -/
def streamFrom {R : Type*} [Ring R] (B : Period r) (h : ℤ → R)
    (D₀ : Matrix (Fin r) (Fin r) R) (corner forcing : Bool) (n : ℤ) : R :=
  U B h n - ∑ i ∈ Finset.Icc (if corner then 0 else 1) (n + 1),
    ∑ j ∈ Finset.Icc (if forcing then -1 else 0) n,
    C B h i ⬝ᵥ ((if n - i - j < 0 then 0 else inverseFrom D₀ (G B h) (n - i - j).toNat) *ᵥ A B h j)

/-- Evaluation of the polynomial presentation gives the exact paper coefficient. -/
theorem map_streamFrom {R K : Type*} [Ring R] [Field K] (B : Period r)
    (f : R →+* K) (h : ℤ → R) (D₀ : Matrix (Fin r) (Fin r) R)
    (hD : D₀.map f = (G B (f ∘ h) 0)⁻¹) (corner forcing : Bool) (n : ℤ) :
    f (streamFrom B h D₀ corner forcing n) = stream B (f ∘ h) corner forcing n := by
  unfold streamFrom stream
  rw [map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RingHom.map_dotProduct]
  have hc : f ∘ C B h i = C B (f ∘ h) i := rfl
  rw [hc]
  congr 1
  funext q
  rw [Function.comp_apply, RingHom.map_mulVec]
  have ha : f ∘ A B h j = A B (f ∘ h) j := rfl
  rw [ha]
  by_cases hd : n - i - j < 0
  · simp [hd, inverseCoeffInt]
  · have he : (fun k => (G B h k).map f) = G B (f ∘ h) := by
      funext k
      apply Matrix.ext
      intro a b
      rfl
    simp only [hd, ite_false, inverseCoeffInt, map_inverseFrom, hD, he, inverseFrom_eq_native]

/-- A polynomial alphabet with fixed variables in the repeated block yields a
polynomial presentation using its actual constant inverse. -/
theorem polynomial_stream_evaluation {ι K : Type*} [Field K] (B : Period r)
    (h : ℤ → MvPolynomial ι K) (g₀ : Matrix (Fin r) (Fin r) K)
    (hg : G B h 0 = g₀.map MvPolynomial.C)
    (x : ι → K) (corner forcing : Bool) (n : ℤ) :
    MvPolynomial.eval x (streamFrom B h (g₀⁻¹.map MvPolynomial.C) corner forcing n) =
      stream B (MvPolynomial.eval x ∘ h) corner forcing n := by
  apply map_streamFrom
  have he : G B (MvPolynomial.eval x ∘ h) 0 = g₀ := by
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun M : Matrix (Fin r) (Fin r) (MvPolynomial ι K) =>
      MvPolynomial.eval x (M i j)) hg
    change MvPolynomial.eval x (G B h 0 i j) = _
    simpa only [Matrix.map_apply, MvPolynomial.eval_C] using hh
  rw [he]
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval x (MvPolynomial.C (g₀⁻¹ i j)) = g₀⁻¹ i j
  exact MvPolynomial.eval_C _

/-- Only the specified physical indices are assigned coordinates; every other
generator is retained in the coefficient field. -/
noncomputable def selectedAlphabet {ι K : Type*} [Field K]
    (raw : ι → ℤ) (h : ℤ → K) : ℤ → MvPolynomial ι K :=
  Function.extend raw MvPolynomial.X (MvPolynomial.C ∘ h)

/-- Substitution into the selected alphabet is the corresponding physical replacement. -/
theorem eval_selectedAlphabet {ι K : Type*} [Field K] {raw : ι → ℤ}
    (hs : Function.Injective raw) (h : ℤ → K) (x : ι → K) :
    MvPolynomial.eval x ∘ selectedAlphabet raw h = Function.extend raw x h := by
  classical
  funext i
  change MvPolynomial.eval x (Function.extend raw MvPolynomial.X (MvPolynomial.C ∘ h) i) =
    Function.extend raw x h i
  by_cases hi : ∃ j, raw j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [hs.extend_apply, hs.extend_apply, MvPolynomial.eval_X]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
      Function.comp_apply, MvPolynomial.eval_C]

/-- If a physical generator is outside the selection, it has its unchanged coefficient value. -/
theorem selectedAlphabet_of_notMem {ι K : Type*} [Field K] {raw : ι → ℤ}
    (h : ℤ → K) {i : ℤ} (hi : ¬ ∃ j, raw j = i) :
    selectedAlphabet raw h i = MvPolynomial.C (h i) :=
  Function.extend_apply' _ _ _ hi

end SkewRibbonThickening.BoundaryResponse
