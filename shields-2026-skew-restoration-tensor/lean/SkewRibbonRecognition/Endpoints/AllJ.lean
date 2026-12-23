-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AllJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AllJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AllJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGrade

/-!
# The cutoff family `J_a`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`ph:all-J`).

Over the generic coherent letters `R_0 = ϑ`, `R_ℓ = H_ℓ`, the absolute adjugate difference of two
profiles `V`, `V'` of span `M` is `ΔA(j, k) = keyAdj V (j, k) - keyAdj V' (j, k)`, its prefixes are
`C_{a,D} = -∑_{j - k = D, k ≥ a} ΔA(j, k)`, and `J_a = ∑_D C_{a,D} R_{D + a - 1}` (`allJ`).
`AllJStatement` is the lemma: for distinct connected coequal profiles some `J_a`, `2 ≤ a < M`,
is not divisible by the common whole polynomial `e`.

`not_dvd_allJ`: a nonzero `J_a` is never divisible by `e`.  Both are homogeneous of total degree
`n + 1`, so a quotient would be a constant; but in the weight `ℓ` of the letter `R_ℓ` the whole
polynomial has weight equal to the area and `J_a` has weight the area plus `a - 1`.  So the lemma
is equivalent to the nonvanishing of some `J_a`, `allJStatement_of_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Finset Matrix MvPolynomial

/-! ### Weighted homogeneity of determinants and adjugates -/

section Weighted

variable {σ' M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (w : σ' → M)

/-- A matrix whose entry `(i, j)` has weight `u i + v j` has determinant of weight
`∑ u + ∑ v`. -/
theorem isWeightedHomogeneous_det (A : Matrix ι ι (MvPolynomial σ' ℚ)) (u v : ι → M)
    (h : ∀ i j, IsWeightedHomogeneous w (A i j) (u i + v j)) :
    IsWeightedHomogeneous w A.det (∑ i, u i + ∑ j, v j) := by
  rw [det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  change _ ∈ weightedHomogeneousSubmodule ℚ w _
  refine Submodule.smul_of_tower_mem _ _ ?_
  change IsWeightedHomogeneous w _ _
  have e : ∑ i, u i + ∑ j, v j = ∑ i, (u (σ i) + v i) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ u]
  rw [e]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => h (σ i) i

/-- The adjugate entry `(c, r)`: row `r` is replaced by the unit vector at `c`, of weight
`x + v c = 0`. -/
theorem isWeightedHomogeneous_adjugate (A : Matrix ι ι (MvPolynomial σ' ℚ)) (u v : ι → M)
    (h : ∀ i j, IsWeightedHomogeneous w (A i j) (u i + v j)) (c r : ι) (x : M)
    (hx : x + v c = 0) :
    IsWeightedHomogeneous w (adjugate A c r) (∑ i, Function.update u r x i + ∑ j, v j) := by
  rw [adjugate_apply]
  refine isWeightedHomogeneous_det w _ _ _ fun i j => ?_
  by_cases hi : i = r
  · subst hi
    rw [updateRow_self, Function.update_self]
    by_cases hj : j = c
    · subst hj; rw [Pi.single_eq_same, hx]; exact isWeightedHomogeneous_one ℚ w
    · rw [Pi.single_eq_of_ne hj]; exact isWeightedHomogeneous_zero ℚ w _
  · rw [updateRow_ne hi, Function.update_of_ne hi]; exact h i j

end Weighted

/-! ### The weights of the coherent matrix -/

section Letters

/-- The weight `ℓ` of the letter `R_ℓ`. -/
def letterWeight : ℕ → ℤ := fun ℓ => ℓ

theorem letterOf_weighted (d : ℤ) :
    IsWeightedHomogeneous letterWeight (letterOf (X : ℕ → CohRing) d) d := by
  unfold letterOf
  split_ifs with h
  · exact isWeightedHomogeneous_zero ℚ _ _
  · have := isWeightedHomogeneous_X ℚ letterWeight d.toNat
    simpa [letterWeight, show ((d.toNat : ℕ) : ℤ) = d by omega] using this

theorem letterOf_homogeneous (d : ℤ) : IsHomogeneous (letterOf (X : ℕ → CohRing) d) 1 := by
  unfold letterOf
  split_ifs
  · exact isHomogeneous_zero ℕ ℚ 1
  · exact isHomogeneous_X ℚ _

variable {N : ℕ} (D : BetaDiagram N)

theorem fullMatrix_weighted (i j : Fin N) :
    IsWeightedHomogeneous letterWeight (fullMatrixOf (X : ℕ → CohRing) D i j)
      (D.row i + (-D.col j)) := by
  rw [← sub_eq_add_neg]; exact letterOf_weighted _

theorem fullMatrix_homogeneous (i j : Fin N) :
    IsWeightedHomogeneous (1 : ℕ → ℕ) (fullMatrixOf (X : ℕ → CohRing) D i j)
      ((fun _ => 1) i + (fun _ => 0) j) :=
  letterOf_homogeneous _

/-- The area of a diagram, `∑ X - ∑ Y`. -/
def areaOf : ℤ := ∑ i, D.row i + ∑ j, -D.col j

theorem cohSchur_weighted : IsWeightedHomogeneous letterWeight (cohSchur D) (areaOf D) :=
  isWeightedHomogeneous_det _ _ _ _ (fullMatrix_weighted D)

theorem cohSchur_homogeneous : IsHomogeneous (cohSchur D) N := by
  have := isWeightedHomogeneous_det (1 : ℕ → ℕ) (fullMatrixOf (X : ℕ → CohRing) D)
    (fun _ => 1) (fun _ => 0) (fun i j => fullMatrix_homogeneous D i j)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  exact this

theorem keyAdj_weighted (j k : ℤ) :
    IsWeightedHomogeneous letterWeight (keyAdj D j k) (areaOf D - j + k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun c _ => IsWeightedHomogeneous.sum _ _ _ fun r _ => ?_
  split_ifs with h
  · obtain ⟨hc, hr⟩ := h
    have := isWeightedHomogeneous_adjugate letterWeight (fullMatrixOf (X : ℕ → CohRing) D) D.row
      (fun j => -D.col j) (fullMatrix_weighted D) c r (D.col c) (by ring)
    convert this using 1
    rw [Finset.sum_update_of_mem (mem_univ r), areaOf, ← hc, ← hr,
      ← Finset.add_sum_erase _ _ (mem_univ r), Finset.sdiff_singleton_eq_erase]
    ring
  · exact isWeightedHomogeneous_zero ℚ _ _

theorem keyAdj_homogeneous {n : ℕ} (D : BetaDiagram (n + 1)) (j k : ℤ) :
    IsHomogeneous (keyAdj D j k) n := by
  refine IsHomogeneous.sum _ _ _ fun c _ => IsHomogeneous.sum _ _ _ fun r _ => ?_
  split_ifs
  · have := isWeightedHomogeneous_adjugate (1 : ℕ → ℕ) (fullMatrixOf (X : ℕ → CohRing) D)
      (fun _ => 1) (fun _ => 0) (fun i j => fullMatrix_homogeneous D i j) c r 0 (by simp)
    rw [Finset.sum_update_of_mem (mem_univ r)] at this
    simp only [sum_const, smul_eq_mul, mul_one, zero_add,
      Finset.sdiff_singleton_eq_erase, card_erase_of_mem (mem_univ r), card_univ,
      Fintype.card_fin, add_tsub_cancel_right] at this
    exact this
  · exact isHomogeneous_zero ℕ ℚ n

end Letters

/-! ### The family `J_a` -/

/-- The absolute adjugate difference over the generic letters. -/
noncomputable def adjDiff {n n' : ℕ} (V : Profile n) (V' : Profile n') (j k : ℤ) : CohRing :=
  keyAdj (betaDiagramOf V) j k - keyAdj (betaDiagramOf V') j k

/-- `J_a = ∑_D C_{a,D} R_{D+a-1}` with `C_{a,D} = -∑_{j - k = D, k ≥ a} ΔA(j, k)`, summed over the
flags `0 ≤ j ≤ M`, `a ≤ k ≤ M`. -/
noncomputable def allJ {n n' : ℕ} (V : Profile n) (V' : Profile n') (a : ℤ) : CohRing :=
  -∑ k ∈ Icc a (V.xi 0), ∑ j ∈ Icc 0 (V.xi 0),
    adjDiff V V' j k * letterOf (X : ℕ → CohRing) (j - k + a - 1)

/-- **`ph:all-J`.**  For two distinct connected profiles of the same span `M` and the same skew
Schur function, some `J_a`, `2 ≤ a < M`, is not divisible by the common whole polynomial. -/
def AllJStatement : Prop :=
  ∀ {n n' : ℕ} (V : Profile n) (V' : Profile n'), V.xi 0 = V'.xi 0 → 3 ≤ V.xi 0 →
    V.schur = V'.schur → (∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells) →
      ∃ a : ℤ, 2 ≤ a ∧ a < V.xi 0 ∧ ¬ cohSchur (betaDiagramOf V) ∣ allJ V V' a

theorem cohSchur_ne_zero {N : ℕ} (D : BetaDiagram N) : cohSchur D ≠ 0 := fun h =>
  not_theta_dvd_cohSchur D (by rw [h]; exact dvd_zero _)

section Coequal

variable {n : ℕ} {V V' : Profile n}

theorem areaOf_eq (h : V.schur = V'.schur) :
    areaOf (betaDiagramOf V) = areaOf (betaDiagramOf V') :=
  (cohSchur_weighted _).inj_right (cohSchur_ne_zero _) (by
    rw [cohSchur_eq_of_profile h]; exact cohSchur_weighted _) |>.symm.symm

theorem allJ_weighted (h : V.schur = V'.schur) (a : ℤ) :
    IsWeightedHomogeneous letterWeight (allJ V V' a) (areaOf (betaDiagramOf V) + (a - 1)) := by
  unfold allJ
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ => ?_)
  rw [mem_weightedHomogeneousSubmodule]
  have e : areaOf (betaDiagramOf V) + (a - 1) =
      (areaOf (betaDiagramOf V) - j + k) + (j - k + a - 1) := by ring
  rw [e, adjDiff]
  refine IsWeightedHomogeneous.mul ?_ (letterOf_weighted _)
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.sub_mem _ (keyAdj_weighted _ j k) ?_
  rw [areaOf_eq h]; exact keyAdj_weighted _ j k

theorem allJ_homogeneous (a : ℤ) : IsHomogeneous (allJ V V' a) (n + 1) := by
  unfold allJ
  refine (IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.sum _ _ _ fun j _ => ?_).neg
  exact ((keyAdj_homogeneous _ j k).sub (keyAdj_homogeneous _ j k)).mul (letterOf_homogeneous _)

/-- **A nonzero `J_a` is not divisible by the whole polynomial.** -/
theorem not_dvd_allJ (h : V.schur = V'.schur) {a : ℤ} (ha : 2 ≤ a) (hJ : allJ V V' a ≠ 0) :
    ¬ cohSchur (betaDiagramOf V) ∣ allJ V V' a := by
  rintro ⟨f, hf⟩
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hJ hf
  have he0 := cohSchur_ne_zero (betaDiagramOf V)
  have hdeg := totalDegree_mul_of_isDomain he0 hf0
  rw [← hf, (allJ_homogeneous a).totalDegree hJ, (cohSchur_homogeneous _).totalDegree he0] at hdeg
  have hc : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hw2 : IsWeightedHomogeneous letterWeight (allJ V V' a) (areaOf (betaDiagramOf V)) := by
    rw [hf, hc, mul_comm]; exact (cohSchur_weighted _).C_mul _
  have := (allJ_weighted h a).inj_right hJ hw2
  omega

end Coequal

/-- **`ph:all-J` reduces to the nonvanishing of some `J_a`.** -/
theorem allJStatement_of_ne_zero
    (hne : ∀ {n : ℕ} (V V' : Profile n), V.xi 0 = V'.xi 0 → 3 ≤ V.xi 0 →
      V.schur = V'.schur → (∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells) →
        ∃ a : ℤ, 2 ≤ a ∧ a < V.xi 0 ∧ allJ V V' a ≠ 0) : AllJStatement := by
  intro n n' V V' hM h3 h hd
  obtain rfl := rows_eq_of_schur_eq h
  obtain ⟨a, ha2, haM, hJ⟩ := hne V V' hM h3 h hd
  exact ⟨a, ha2, haM, not_dvd_allJ h ha2 hJ⟩

end SkewRibbonRecognition.Endpoints
