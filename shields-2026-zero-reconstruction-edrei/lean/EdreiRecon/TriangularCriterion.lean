/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Fekete
import EdreiRecon.PolyaFrequency
import EdreiRecon.FiniteDepth
import Shields.LinearAlgebra.Matrix.ExpVandermonde
import Shields.LinearAlgebra.Matrix.TotallyNonneg.TriangularCriterion

/-!
# The triangular criterion at an arbitrary column set

`Fekete` proves the triangular criterion for **initial-block** columns: positivity of the
rectangles forces positivity of every straight Jacobi--Trudi test.  What `HausdorffToeplitz`
and `FiniteDepth`
carried as hypotheses -- `SkewNonnegOfStraight` and `QuasiInitialCriterion` -- is the step from
an initial column block to an arbitrary one, which is `Pinkus2010TotallyPositive`, Thm. 2.8 in
the strict case and `Fallat2011TotallyNonnegative`, Lem. 3.3.4 in the nonnegative one.  This
module proves both and discharges both hypotheses, at an arbitrary coefficient sequence.  No
Littlewood--Richardson coefficients enter, and none are needed.

The general half is paper-independent and now lives in
`Shields.LinearAlgebra.Matrix.TotallyNonneg.TriangularCriterion`, re-exported below so that every
reference in this development resolves unchanged: `minor_three_term` (the three-term identity of
`Fekete.blockMinor_three_term` with the column family freed), `detT` and `det_detT` (the
transposed embedding, which turns a row deletion into the column deletion the induction needs),
`minor_three_term_col`, `det_consecutive_pos` and `det_pos_of_initialPosOn`.  What is proved here
is the Toeplitz half:

* `toeplitzMinor_expSeq_pos` and `initialPosOn_convCoeff_expSeq` supply the perturbation the
  nonnegative case needs, and `isTN_of_blockMinor_nonneg` sends its parameter to zero.
* `skewNonnegOfStraight_of_isCoeffSeq` and `quasiInitialCriterion` are the two hypotheses,
  discharged; `isTN_iff_forall_jacobiTrudi_nonneg'` and `minorsNonneg_toeplitzLower_iff'` are the
  paper's two equivalences, unconditionally.

Sorry-free.
-/

namespace EdreiRecon

open Matrix

variable {R : Type*} [CommRing R]

export Shields (minor_three_term detT detT_low detT_diag det_detT minor_three_term_col InitialPos
  InitialPosOn det_consecutive_pos det_pos_of_initialPosOn det_pos_of_initialPos)


/-! ### The exponential is strictly positive on every rectangle

The nonnegative form of the criterion needs a perturbation with **strictly** positive
initial-block minors, and the exponential supplies one.  Its rectangles reduce to the
reciprocal-factorial determinant, which clears to a descending-factorial matrix and hence to a
Vandermonde at the nodes `i, i+1, …` -- `Shields.det_descFactorial_matrix`.  Reversing both index
families rather than one keeps every sign out of the computation. -/

section ExpRectangle

open Nat

/-- The reciprocal-factorial matrix, with the padding convention of a coefficient sequence. -/
private noncomputable def factMat (i k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b =>
    if (a : ℕ) ≤ i + (b : ℕ) then 1 / ((i + (b : ℕ) - (a : ℕ))! : ℝ) else 0

private theorem factMat_eq_descFactorial (i k : ℕ) (a b : Fin k) :
    factMat i k a b
      = (1 / ((i + k - 1 - (a : ℕ))! : ℝ))
        * (((i + k - 1 - (a : ℕ)).descFactorial (k - 1 - (b : ℕ)) : ℕ) : ℝ) := by
  have hak : (a : ℕ) < k := a.isLt
  have hbk : (b : ℕ) < k := b.isLt
  by_cases h : (a : ℕ) ≤ i + (b : ℕ)
  · have hle : k - 1 - (b : ℕ) ≤ i + k - 1 - (a : ℕ) := by omega
    have hsub : i + k - 1 - (a : ℕ) - (k - 1 - (b : ℕ)) = i + (b : ℕ) - (a : ℕ) := by omega
    have hfac := Nat.factorial_mul_descFactorial hle
    rw [hsub] at hfac
    have hne : (((i + (b : ℕ) - (a : ℕ))! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (((i + k - 1 - (a : ℕ))! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast : (((i + (b : ℕ) - (a : ℕ))! : ℕ) : ℝ)
        * (((i + k - 1 - (a : ℕ)).descFactorial (k - 1 - (b : ℕ)) : ℕ) : ℝ)
        = (((i + k - 1 - (a : ℕ))! : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hfac]
    rw [factMat, Matrix.of_apply, ite_eq_left h, div_mul_eq_mul_div, one_mul,
      div_eq_div_iff hne hne2, one_mul, ← hcast]
    ring
  · have hzero : (i + k - 1 - (a : ℕ)).descFactorial (k - 1 - (b : ℕ)) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [factMat, Matrix.of_apply, ite_eq_right h, hzero]
    simp

private theorem det_factMat_pos (i k : ℕ) : 0 < (factMat i k).det := by
  have hrow : (factMat i k).det
      = (∏ a : Fin k, (1 / ((i + k - 1 - (a : ℕ))! : ℝ)))
        * (Matrix.of fun a b : Fin k =>
            (((i + k - 1 - (a : ℕ)).descFactorial (k - 1 - (b : ℕ)) : ℕ) : ℝ)).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext a b
    rw [Matrix.of_apply]
    exact factMat_eq_descFactorial i k a b
  rw [hrow]
  refine mul_pos (Finset.prod_pos fun a _ => ?_) ?_
  · positivity
  -- reversing both index families leaves the determinant alone and puts the nodes in order
  have hrev : (Matrix.of fun a b : Fin k =>
        (((i + k - 1 - (a : ℕ)).descFactorial (k - 1 - (b : ℕ)) : ℕ) : ℝ)).det
      = (Matrix.of fun a b : Fin k => (((i + (a : ℕ)).descFactorial (b : ℕ) : ℕ) : ℝ)).det := by
    rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm : Equiv.Perm (Fin k))]
    congr 1
    ext a b
    have ha : ((Fin.revPerm a : Fin k) : ℕ) = k - 1 - (a : ℕ) := by
      change ((a.rev : Fin k) : ℕ) = k - 1 - (a : ℕ)
      rw [Fin.val_rev]
      omega
    have hb : ((Fin.revPerm b : Fin k) : ℕ) = k - 1 - (b : ℕ) := by
      change ((b.rev : Fin k) : ℕ) = k - 1 - (b : ℕ)
      rw [Fin.val_rev]
      omega
    have hak : (a : ℕ) < k := a.isLt
    have hbk : (b : ℕ) < k := b.isLt
    simp only [Matrix.submatrix_apply, Matrix.of_apply, ha, hb]
    congr 2 <;> omega
  rw [hrev]
  have htr : (Matrix.of fun a b : Fin k => (((i + (a : ℕ)).descFactorial (b : ℕ) : ℕ) : ℝ))
      = (Matrix.of fun p q : Fin k => (((i + (q : ℕ)).descFactorial (p : ℕ) : ℕ) : ℝ))ᵀ := rfl
  rw [htr, Matrix.det_transpose, Shields.det_descFactorial_matrix]
  refine Finset.prod_pos fun p _ => Finset.prod_pos fun q hq => ?_
  have : (p : ℕ) < (q : ℕ) := by
    have := Finset.mem_Ioi.mp hq
    exact this
  have h1 : ((p : ℕ) : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- **Every rectangle of the exponential symbol is positive.**  `R_{k,i}` for `e^{γz}` is the
reciprocal-factorial determinant times positive powers of `γ`. -/
theorem toeplitzMinor_expSeq_pos {γ : ℝ} (hγ : 0 < γ) (k i : ℕ) :
    0 < toeplitzMinor (extendZ (expSeq γ)) k (i : ℤ) := by
  match k with
  | 0 => rw [toeplitzMinor, Matrix.det_isEmpty]; exact zero_lt_one
  | (K + 1) =>
    have hentry : ∀ a b : Fin (K + 1),
        extendZ (expSeq γ) ((i : ℤ) + (b : ℕ) - (a : ℕ))
          = (γ ^ (i + K - (a : ℕ)) * (γ ^ (b : ℕ) / γ ^ K)) * factMat i (K + 1) a b := by
      intro a b
      have hak : (a : ℕ) ≤ K := by have := a.isLt; omega
      have hγne : γ ≠ 0 := ne_of_gt hγ
      by_cases h : (a : ℕ) ≤ i + (b : ℕ)
      · have hz : (i : ℤ) + (b : ℕ) - (a : ℕ) = ((i + (b : ℕ) - (a : ℕ) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub h]
          ring
        have hexp : γ ^ (i + K - (a : ℕ)) * γ ^ (b : ℕ)
            = γ ^ (i + (b : ℕ) - (a : ℕ)) * γ ^ K := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hdiv : γ ^ (i + K - (a : ℕ)) * (γ ^ (b : ℕ) / γ ^ K)
            = γ ^ (i + (b : ℕ) - (a : ℕ)) := by
          field_simp
          linear_combination hexp
        rw [hz, extendZ_natCast, expSeq, factMat, Matrix.of_apply, ite_eq_left h, hdiv]
        ring
      · have hz : (i : ℤ) + (b : ℕ) - (a : ℕ) < 0 := by
          have h1 : (i : ℕ) + (b : ℕ) < (a : ℕ) := by omega
          have h2 : ((i + (b : ℕ) : ℕ) : ℤ) < ((a : ℕ) : ℤ) := by exact_mod_cast h1
          push_cast at h2
          omega
        rw [extendZ, ite_eq_left hz, factMat, Matrix.of_apply, ite_eq_right h, mul_zero]
    have hA : (Matrix.of fun a b : Fin (K + 1) =>
          extendZ (expSeq γ) ((i : ℤ) + (b : ℕ) - (a : ℕ)))
        = Matrix.of (fun a b : Fin (K + 1) =>
            (fun c : Fin (K + 1) => γ ^ (i + K - (c : ℕ))) a
              * (Matrix.of fun a' b' : Fin (K + 1) =>
                  (fun c : Fin (K + 1) => γ ^ (c : ℕ) / γ ^ K) b'
                    * factMat i (K + 1) a' b') a b) := by
      ext a b
      simp only [Matrix.of_apply]
      rw [hentry a b]
      ring
    rw [toeplitzMinor, hA, Matrix.det_mul_column, Matrix.det_mul_row]
    exact mul_pos (Finset.prod_pos fun a _ => by positivity)
      (mul_pos (Finset.prod_pos fun b _ => by positivity) (det_factMat_pos i (K + 1)))

end ExpRectangle

/-! ### The nonnegative criterion

Strictness is essential to the induction -- it divides by the minor on the left of the identity --
so the nonnegative form needs a perturbation.  Convolving with the exponential supplies one:
Cauchy--Binet across `T(e * a) = T(e) T(a)` writes a straight test of the convolution as a
nonnegative combination of straight tests of `a`, and the term at the initial selection is
`R_{k,i}(e)` times the leading principal minor `1`, which is positive.  Then the criterion applies
to the convolution, and letting the exponential parameter go to zero gives the nonnegative
statement for `a` itself. -/

section NonnegCriterion

open Finset

/-- **Convolving with the exponential makes every straight test strictly positive.** -/
theorem initialPosOn_convCoeff_expSeq {a : ℕ → ℝ} (ha0 : a 0 = 1) {γ : ℝ} (hγ : 0 < γ) {N : ℕ}
    (hstraight : ∀ (r : ℕ) (ρ : Fin r → ℕ), StrictMono ρ → (∀ b, ρ b < N) →
      0 ≤ ((toeplitzMat (extendZ a)).submatrix ρ (fun b : Fin r => (b : ℕ))).det) :
    InitialPosOn (toeplitzMat (extendZ (convCoeff (expSeq γ) a))) N := by
  intro r ρ hρ hρN
  classical
  set n : ℕ := N with hn
  have hρn : ∀ i, ρ i < n := hρN
  have hbn : ∀ b : Fin r, (b : ℕ) < n := by
    intro b
    have h1 := val_le_of_strictMono hρ b
    have h2 := hρN b
    omega
  set ρ' : Fin r → Fin n := fun i => ⟨ρ i, hρn i⟩ with hρ'
  set ι' : Fin r → Fin n := fun b => ⟨(b : ℕ), hbn b⟩ with hι'
  have hρ'mono : StrictMono ρ' := fun p q h => Fin.mk_lt_mk.mpr (hρ h)
  have hι'mono : StrictMono ι' := fun p q h => Fin.mk_lt_mk.mpr (by exact_mod_cast h)
  have htrans : ∀ (c : ℕ → ℝ) (f g : Fin r → Fin n),
      ((toeplitzMat (extendZ c)).submatrix (fun i => ((f i : Fin n) : ℕ))
          (fun j => ((g j : Fin n) : ℕ))).det
        = ((toeplitzLower c n).submatrix f g).det := by
    intro c f g
    rw [← toeplitzMat_submatrix_eq_toeplitzLower c n]
    rfl
  have hgoal : ((toeplitzMat (extendZ (convCoeff (expSeq γ) a))).submatrix ρ
        (fun b : Fin r => (b : ℕ))).det
      = ((toeplitzLower (convCoeff (expSeq γ) a) n).submatrix ρ' ι').det :=
    htrans _ ρ' ι'
  rw [hgoal, ← toeplitzLower_mul]
  have hs : ((toeplitzLower (expSeq γ) n * toeplitzLower a n).submatrix ρ' ι')
      = (toeplitzLower (expSeq γ) n).submatrix ρ' id
        * (toeplitzLower a n).submatrix id ι' := by
    ext p q
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hs, Shields.det_mul_eq_sum_increasing]
  refine Finset.sum_pos' (fun K hK => ?_) ⟨ι', Shields.mem_increasingSelections.mpr hι'mono, ?_⟩
  · -- every term is nonnegative
    have he : ((toeplitzLower (expSeq γ) n).submatrix ρ' id).submatrix id K
        = (toeplitzLower (expSeq γ) n).submatrix ρ' K := rfl
    have ha : ((toeplitzLower a n).submatrix id ι').submatrix K id
        = (toeplitzLower a n).submatrix K ι' := rfl
    rw [he, ha]
    refine mul_nonneg (minorsNonneg_toeplitzLower_expSeq hγ.le n r ρ' K
      (Shields.mem_increasingSelections.mpr hρ'mono) hK) ?_
    rw [← htrans a K ι']
    exact hstraight r (fun i => ((K i : Fin n) : ℕ))
      (fun p q h => by
        have := (Shields.mem_increasingSelections.mp hK) h
        exact_mod_cast this)
      (fun p => by have := (K p).isLt; omega)
  · -- and the term at the initial selection is positive
    have he : ((toeplitzLower (expSeq γ) n).submatrix ρ' id).submatrix id ι'
        = (toeplitzLower (expSeq γ) n).submatrix ρ' ι' := rfl
    have ha : ((toeplitzLower a n).submatrix id ι').submatrix ι' id
        = (toeplitzLower a n).submatrix ι' ι' := rfl
    rw [he, ha]
    refine mul_pos ?_ ?_
    · rw [← htrans (expSeq γ) ρ' ι']
      exact blockMinor_pos_of_rectangles_one_le (isCoeffSeq_extendZ (expSeq_zero γ))
        (fun k i _ _ => toeplitzMinor_expSeq_pos hγ k i) r ρ hρ
    · -- the leading principal minor of a unitriangular Toeplitz matrix is one
      have hlt : (toeplitzLower a n).submatrix ι' ι'
          = Matrix.of fun p q : Fin r =>
              if (q : ℕ) ≤ (p : ℕ) then a ((p : ℕ) - (q : ℕ)) else 0 := by
        ext p q
        rw [Matrix.submatrix_apply, toeplitzLower_apply, Matrix.of_apply]
      rw [hlt, Matrix.det_of_isLowerTriangular]
      · have hdiag : ∀ p : Fin r,
            (Matrix.of fun p q : Fin r =>
              if (q : ℕ) ≤ (p : ℕ) then a ((p : ℕ) - (q : ℕ)) else 0) p p = 1 := by
          intro p
          rw [Matrix.of_apply, ite_eq_left (le_refl _), Nat.sub_self, ha0]
        rw [Finset.prod_congr rfl fun p _ => hdiag p, Finset.prod_const_one]
        exact zero_lt_one
      · intro p q hpq
        have hpq' : (p : ℕ) < (q : ℕ) := hpq
        rw [Matrix.of_apply, ite_eq_right (by omega)]

/-- Convolving with `expSeq 0` changes nothing: the exponential degenerates to the unit. -/
theorem convCoeff_expSeq_zero (a : ℕ → ℝ) : convCoeff (expSeq (0 : ℝ)) a = a := by
  funext n
  rw [convCoeff, Finset.sum_eq_single n]
  · simp [expSeq]
  · intro m hm hmn
    have hle : m ≤ n := Finset.mem_range_succ_iff.mp hm
    have h1 : n - m ≠ 0 := by omega
    simp [expSeq, zero_pow h1]
  · intro h
    exact absurd (Finset.self_mem_range_succ n) h

/-- Each coefficient of the convolution is continuous in the exponential parameter. -/
private theorem continuous_convCoeff_expSeq (a : ℕ → ℝ) (m : ℕ) :
    Continuous fun γ : ℝ => convCoeff (expSeq γ) a m := by
  unfold convCoeff
  refine continuous_finsetSum _ fun l _ => ?_
  unfold expSeq
  fun_prop

private theorem continuous_extendZ_convCoeff (a : ℕ → ℝ) (z : ℤ) :
    Continuous fun γ : ℝ => extendZ (convCoeff (expSeq γ) a) z := by
  rcases lt_or_ge z 0 with hz | hz
  · simp only [extendZ_of_neg _ hz]
    exact continuous_const
  · simp only [extendZ_of_nonneg _ hz]
    exact continuous_convCoeff_expSeq a _

/-- **The nonnegative triangular criterion.**  For a coefficient sequence, nonnegativity of every
minor against an initial column block forces total nonnegativity.  This is
`Fallat2011TotallyNonnegative`, Lem. 3.3.4 at a Toeplitz matrix, reached from the strict criterion
by convolving with the exponential and letting its parameter go to zero. -/
theorem det_nonneg_of_blockMinor_nonneg_on {a : ℕ → ℝ} (ha0 : a 0 = 1) {N : ℕ}
    (hstraight : ∀ (r : ℕ) (ρ : Fin r → ℕ), StrictMono ρ → (∀ b, ρ b < N) →
      0 ≤ ((toeplitzMat (extendZ a)).submatrix ρ (fun b : Fin r => (b : ℕ))).det) :
    ∀ (k : ℕ) (R C : Fin k → ℕ), StrictMono R → StrictMono C → (∀ b, R b < N) →
      0 ≤ ((toeplitzMat (extendZ a)).submatrix R C).det := by
  intro k R C hR hC hRN
  by_cases hdom : ∀ b, C b ≤ R b
  · -- the perturbed minor is positive for every positive parameter
    have hpos : ∀ γ : ℝ, 0 < γ →
        0 < ((toeplitzMat (extendZ (convCoeff (expSeq γ) a))).submatrix R C).det := by
      intro γ hγ
      have hc0 : convCoeff (expSeq γ) a 0 = 1 := by
        simp [convCoeff, ha0]
      exact det_pos_of_initialPosOn
        (fun i j hij => toeplitzMat_lowerTriangular (isCoeffSeq_extendZ hc0) i j hij)
        (initialPosOn_convCoeff_expSeq ha0 hγ hstraight) k R C hR hC hdom hRN
    -- and the parameter may be sent to zero
    set f : ℝ → ℝ := fun γ =>
      ((toeplitzMat (extendZ (convCoeff (expSeq γ) a))).submatrix R C).det with hf
    have hf0 : f 0 = ((toeplitzMat (extendZ a)).submatrix R C).det := by
      rw [hf]
      simp only [convCoeff_expSeq_zero]
    have hcont : Continuous f := by
      rw [hf]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun p => continuous_pi fun q => ?_
      exact continuous_extendZ_convCoeff a _
    have htend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ f γ := by
      refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun γ hγ => ?_)
      exact le_of_lt (hpos γ hγ)
    rw [← hf0]
    exact ge_of_tendsto htend hev
  · -- a minor whose rows fail to dominate its columns vanishes
    push Not at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [det_submatrix_eq_zero_of_row_lt_col
      (fun i j hij => toeplitzMat_lowerTriangular (isCoeffSeq_extendZ ha0) i j hij) hR
      hC.monotone hb]

/-- **The nonnegative criterion, unwindowed.**  Nonnegativity of every straight test forces total
nonnegativity of the Toeplitz matrix. -/
theorem isTN_of_blockMinor_nonneg {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hstraight : ∀ (r : ℕ) (ρ : Fin r → ℕ), StrictMono ρ →
      0 ≤ ((toeplitzMat (extendZ a)).submatrix ρ (fun b : Fin r => (b : ℕ))).det) :
    IsTN (toeplitzMat (extendZ a)) := by
  classical
  intro k R C hR hC
  refine det_nonneg_of_blockMinor_nonneg_on ha0 (N := (Finset.univ.sup R) + 1)
    (fun r ρ h _ => hstraight r ρ h) k R C hR hC fun b => ?_
  have h := Finset.le_sup (f := R) (Finset.mem_univ b)
  omega

/-! ### The two hypotheses discharged -/

/-- The straight tests in the Jacobi--Trudi presentation are the initial-block minors: a row set
names the partition `rowSetPartition` and the two determinants agree. -/
theorem blockMinor_nonneg_of_jacobiTrudi_nonneg {a : ℕ → ℝ} {N : ℕ}
    (h : ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam →
      (∀ c : Fin r, jtRows lam c < N) →
      0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ)) :
    ∀ (r : ℕ) (ρ : Fin r → ℕ), StrictMono ρ → (∀ b, ρ b < N) →
      0 ≤ ((toeplitzMat (extendZ a)).submatrix ρ (fun b : Fin r => (b : ℕ))).det := by
  intro r ρ hρ hρN
  have hdom : ∀ i : Fin r, (i : ℕ) ≤ ρ i := val_le_of_strictMono hρ
  set lam : Fin r → ℕ := fun i => ρ i.rev - (i.rev : ℕ) with hlam
  have hcast : rowSetPartition ρ = fun i => ((lam i : ℕ) : ℤ) := by
    funext i
    have := hdom i.rev
    rw [rowSetPartition, hlam]
    push_cast [Nat.cast_sub this]
    ring
  have hjt : ∀ c : Fin r, jtRows lam c = ρ c := by
    intro c
    have hd := hdom c
    change lam c.rev + (c : ℕ) = ρ c
    rw [hlam]
    simp only [Fin.rev_rev]
    omega
  have hmono : Monotone (fun i : Fin r => ρ i - (i : ℕ)) := by
    cases r with
    | zero => intro x; exact x.elim0
    | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      have h1 := hρ (show (i.castSucc : Fin (n + 1)) < i.succ from Fin.castSucc_lt_succ)
      have h2 := hdom i.castSucc
      have h3 : ((i.succ : Fin (n + 1)) : ℕ) = ((i.castSucc : Fin (n + 1)) : ℕ) + 1 := by simp
      change ρ i.castSucc - ((i.castSucc : Fin (n + 1)) : ℕ)
        ≤ ρ i.succ - ((i.succ : Fin (n + 1)) : ℕ)
      omega
  have hanti : Antitone lam := fun x y hxy => hmono (Fin.rev_le_rev.mpr hxy)
  have hsub : ((toeplitzMat (extendZ a)).submatrix ρ (fun b : Fin r => (b : ℕ)))
      = Matrix.of fun u c : Fin r => extendZ a ((ρ u : ℤ) - (c : ℕ)) := rfl
  rw [hsub, det_initialMinor_eq_jacobiTrudi, hcast]
  exact h r lam hanti fun c => (hjt c) ▸ hρN c

/-- **`HausdorffToeplitz.SkewNonnegOfStraight`, discharged.**  For every coefficient sequence,
nonnegativity of the straight tests carries to the skew ones -- the implication
`thm:Hausdorff-Toeplitz` cites Littlewood--Richardson positivity for. -/
theorem skewNonnegOfStraight_extendZ {a : ℕ → ℝ} (ha0 : a 0 = 1) :
    SkewNonnegOfStraight (extendZ a) := by
  intro hstr q lam nu hlam hnu hle
  refine skewJacobiTrudi_nonneg_of_isTN (isTN_of_blockMinor_nonneg ha0 ?_) lam nu hlam hnu hle
  classical
  intro r ρ hρ
  refine blockMinor_nonneg_of_jacobiTrudi_nonneg
    (N := (Finset.univ.sup ρ) + 1) (fun r' lam' hlam' _ => hstr r' lam' hlam') r ρ hρ fun b => ?_
  have h := Finset.le_sup (f := ρ) (Finset.mem_univ b)
  omega

/-- **`SkewNonnegOfStraight` for an arbitrary coefficient sequence**, in the form
`thm:Hausdorff-Toeplitz` consumes. -/
theorem skewNonnegOfStraight_of_isCoeffSeq {d : ℤ → ℝ} (hd : IsCoeffSeq d) :
    SkewNonnegOfStraight d := by
  have hde : d = extendZ (fun n : ℕ => d (n : ℤ)) := by
    funext z
    rcases lt_or_ge z 0 with hz | hz
    · rw [extendZ_of_neg _ hz, hd.neg z hz]
    · rw [extendZ_of_nonneg _ hz]
      congr 1
      omega
  rw [hde]
  exact skewNonnegOfStraight_extendZ (by
    have := hd.zero
    simpa using this)

/-- **`thm:Hausdorff-Toeplitz`, `(2) ⟺ (3)`, unconditionally.**  Total nonnegativity of the
Toeplitz matrix is equivalent to nonnegativity of every straight test. -/
theorem isTN_iff_forall_jacobiTrudi_nonneg' {d : ℤ → ℝ} (hd : IsCoeffSeq d) :
    IsTN (toeplitzMat d) ↔
      ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → 0 ≤ jacobiTrudi d fun i => (lam i : ℤ) :=
  isTN_iff_forall_jacobiTrudi_nonneg hd (skewNonnegOfStraight_of_isCoeffSeq hd)

/-- **`FiniteDepth.QuasiInitialCriterion`, discharged.**  Nonnegativity of the quasi-initial
minors inside the window forces total nonnegativity of the truncation. -/
theorem quasiInitialCriterion {a : ℕ → ℝ} (ha0 : a 0 = 1) (N : ℕ) : QuasiInitialCriterion a N := by
  intro h r f g hf hg
  rw [Shields.mem_increasingSelections] at hf hg
  have htrans : ((toeplitzLower a N).submatrix f g).det
      = ((toeplitzMat (extendZ a)).submatrix (fun i => ((f i : Fin N) : ℕ))
          (fun j => ((g j : Fin N) : ℕ))).det := by
    rw [← toeplitzMat_submatrix_eq_toeplitzLower a N]
    rfl
  rw [htrans]
  refine det_nonneg_of_blockMinor_nonneg_on ha0 (N := N) (fun r' s hs hsN => ?_) r _ _
    (fun p q hpq => by exact_mod_cast hf hpq) (fun p q hpq => by exact_mod_cast hg hpq)
    (fun b => (f b).isLt)
  exact h r' s hs hsN

/-- **`prop:app-finite-depth`, the converse, unconditionally.**  The quasi-initial criterion is no
longer a hypothesis. -/
theorem minorsNonneg_toeplitzLower_of_initialMinors' {a : ℕ → ℝ} (ha0 : a 0 = 1) {N : ℕ}
    (h : ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → (∀ c : Fin r, jtRows lam c < N) →
      0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ)) :
    ∀ r, Shields.MinorsNonneg r (toeplitzLower a N) :=
  minorsNonneg_toeplitzLower_of_initialMinors (quasiInitialCriterion ha0 N) h

/-- **`prop:app-finite-depth` as an equivalence, unconditionally.** -/
theorem minorsNonneg_toeplitzLower_iff' {a : ℕ → ℝ} (ha0 : a 0 = 1) {N : ℕ} :
    (∀ r, Shields.MinorsNonneg r (toeplitzLower a N))
      ↔ ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → (∀ c : Fin r, jtRows lam c < N) →
          0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ) :=
  minorsNonneg_toeplitzLower_iff (quasiInitialCriterion ha0 N)

end NonnegCriterion

end EdreiRecon
