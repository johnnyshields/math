/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PhysicalRawShift
import Shields.LinearAlgebra.Matrix.TotallyNonneg.TriangularCriterion
import Shields.LinearAlgebra.Matrix.ExpVandermonde

/-!
# Which minors of the physical Toeplitz matrix vanish

The lower Toeplitz matrix `T(i, j) = h_{i-j}` of the physical letters (`h_0 = 1`, `h_k` generic for
`k ≥ 1`) has a minor `det T[ρ, σ]`, with `ρ` and `σ` strictly increasing, that is nonzero exactly when
`σ b ≤ ρ b` for every `b`.  The zero direction is a zero-block determinant argument
(`Shields.det_submatrix_eq_zero_of_row_lt_col`).  The nonzero direction specializes the letters to the
exponential sequence `1/k!`, whose Toeplitz matrix has every minor against an initial block positive
(a Vandermonde determinant over descending factorials), and applies the triangular criterion
(`Shields.det_pos_of_initialPos`): a polynomial that takes a positive value is not zero.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField CohRing)

/-- The exponential Toeplitz matrix `1/(i-j)!` on the natural numbers. -/
noncomputable def expToeplitz : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 / ((i - j).factorial : ℝ) else 0

theorem expToeplitz_lower : ∀ i j : ℕ, i < j → expToeplitz i j = 0 := fun i j h => by
  simp only [expToeplitz, Matrix.of_apply]
  rw [ite_eq_right (by omega)]

/-- Entry of a row against the descending factorial: `1/(n-j)! = n.descFactorial j / n!`. -/
theorem expToeplitz_eq_desc (n j : ℕ) :
    expToeplitz n j = ((n.descFactorial j : ℕ) : ℝ) / (n.factorial : ℝ) := by
  simp only [expToeplitz, Matrix.of_apply]
  by_cases h : j ≤ n
  · rw [ite_eq_left h]
    have := Nat.factorial_mul_descFactorial h
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnj : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff hnj hn]
    have h2 : (((n - j).factorial : ℕ) : ℝ) * ((n.descFactorial j : ℕ) : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast this
    linarith
  · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-- **Every minor of the exponential Toeplitz matrix against an initial block is positive.** -/
theorem expToeplitz_initialPos : Shields.InitialPos expToeplitz := by
  intro k S hS
  set x : Fin k → ℝ := fun i => ((S i : ℕ) : ℝ) with hx
  have hD : (expToeplitz.submatrix S (fun b : Fin k => (b : ℕ))) =
      Matrix.of fun i j : Fin k => (1 / ((S i).factorial : ℝ)) *
        (((S i).descFactorial (j : ℕ) : ℕ) : ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, expToeplitz_eq_desc, Matrix.of_apply]
    ring
  rw [hD]
  refine lt_of_lt_of_eq ?_ (Matrix.det_mul_column (fun i : Fin k => 1 / ((S i).factorial : ℝ))
    (Matrix.of fun i j : Fin k => (((S i).descFactorial (j : ℕ) : ℕ) : ℝ))).symm
  refine mul_pos (Finset.prod_pos fun i _ => by positivity) ?_
  have hdet := Shields.det_monic_eval_eq_pow (R := ℝ) (n := k)
    (fun i => descPochhammer ℝ (i : ℕ)) (fun i => monic_descPochhammer ℝ i)
    (fun i => descPochhammer_natDegree ℝ i) x
  have hmat : (Matrix.of fun i j : Fin k => (((S i).descFactorial (j : ℕ) : ℕ) : ℝ)) =
      (Matrix.of fun i j : Fin k => (descPochhammer ℝ (i : ℕ)).eval (x j))ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, hx]
    rw [descPochhammer_eval_eq_descFactorial ℝ (S i) (j : ℕ)]
  rw [hmat, Matrix.det_transpose, hdet]
  have hv : (Matrix.of fun i j : Fin k => (x j) ^ (i : ℕ)) = (Matrix.vandermonde x)ᵀ := by
    ext i j; simp [Matrix.vandermonde]
  rw [hv, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have : (S i : ℝ) < (S j : ℝ) := by exact_mod_cast hS hij
  simp only [hx]
  linarith

/-- The physical Toeplitz matrix on the natural numbers. -/
noncomputable def physToeplitz : Matrix ℕ ℕ CohField :=
  Matrix.of fun i j => if j ≤ i then physicalLetters (i - j) else 0

theorem physToeplitz_lower : ∀ i j : ℕ, i < j → physToeplitz i j = 0 := fun i j h => by
  simp only [physToeplitz, Matrix.of_apply]
  rw [ite_eq_right (by omega)]

theorem physToeplitz_apply {n : ℕ} (i j : Fin n) :
    physicalRawMatrix n i j = physToeplitz i.val j.val := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  simp only [physToeplitz, Matrix.of_apply]

/-- **A dominating minor of the physical Toeplitz matrix is nonzero.** -/
theorem physToeplitz_minor_ne_zero {k : ℕ} (ρ σ : Fin k → ℕ) (hρ : StrictMono ρ)
    (hσ : StrictMono σ) (h : ∀ b, σ b ≤ ρ b) :
    (physToeplitz.submatrix ρ σ).det ≠ 0 := by
  let plet : ℕ → CohRing := fun m => if m = 0 then 1 else MvPolynomial.X m
  let Tp : Matrix ℕ ℕ CohRing := Matrix.of fun i j => if j ≤ i then plet (i - j) else 0
  let ev : CohRing →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun m => 1 / (m.factorial : ℝ))
  have hev : ∀ m, ev (plet m) = 1 / (m.factorial : ℝ) := fun m => by
    by_cases hm : m = 0
    · subst hm; simp [plet, ev]
    · simp [plet, ev, hm]
  have hexp : ∀ i j, ev (Tp i j) = expToeplitz i j := fun i j => by
    simp only [Tp, expToeplitz, Matrix.of_apply]
    by_cases hij : j ≤ i
    · rw [ite_eq_left hij, ite_eq_left hij, hev]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  have hphys : ∀ i j, algebraMap CohRing CohField (Tp i j) = physToeplitz i j := fun i j => by
    simp only [Tp, physToeplitz, Matrix.of_apply]
    by_cases hij : j ≤ i
    · rw [ite_eq_left hij, ite_eq_left hij]
      by_cases hm : i - j = 0
      · simp [plet, physicalLetters, hm]
      · simp [plet, physicalLetters, hm, SkewCoframeRigidity.Coframe.cohLetters]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  have hpos := Shields.det_pos_of_initialPos expToeplitz_lower expToeplitz_initialPos k ρ σ hρ hσ h
  have h1 : ev ((Tp.submatrix ρ σ).det) = (expToeplitz.submatrix ρ σ).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hexp]
  have h2 : (Tp.submatrix ρ σ).det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact (ne_of_gt hpos) h1.symm
  have h3 : algebraMap CohRing CohField ((Tp.submatrix ρ σ).det) =
      (physToeplitz.submatrix ρ σ).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hphys]
  rw [← h3]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).mpr h2

/-- **A minor of the physical Toeplitz matrix with a row below its column vanishes.** -/
theorem physToeplitz_minor_eq_zero {k : ℕ} {ρ σ : Fin k → ℕ} (hρ : StrictMono ρ)
    (hσ : Monotone σ) {a : Fin k} (ha : ρ a < σ a) :
    (physToeplitz.submatrix ρ σ).det = 0 :=
  Shields.det_submatrix_eq_zero_of_row_lt_col physToeplitz_lower hρ hσ ha

/-- **The Gale criterion for the physical Toeplitz matrix.** -/
theorem physToeplitz_minor_ne_zero_iff {k : ℕ} {ρ σ : Fin k → ℕ} (hρ : StrictMono ρ)
    (hσ : StrictMono σ) :
    (physToeplitz.submatrix ρ σ).det ≠ 0 ↔ ∀ b, σ b ≤ ρ b := by
  constructor
  · intro h b
    by_contra hb
    exact h (physToeplitz_minor_eq_zero hρ hσ.monotone (not_le.mp hb))
  · exact physToeplitz_minor_ne_zero ρ σ hρ hσ

end SkewRestorationBash
