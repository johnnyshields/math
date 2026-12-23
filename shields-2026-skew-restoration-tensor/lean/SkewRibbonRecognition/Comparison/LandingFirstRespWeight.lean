-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespWeight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespLists
import SkewRibbonRecognition.Endpoints.AllJ
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals

/-!
# The weight of the graded adjugate difference

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`: in the weight `ℓ` of the
coordinate `x_ℓ` (and `0` for `ρ`), the grade-`μ` adjugate difference `ΔA^{[μ]}(j, k)` of two
profiles with the same skew Schur function is weighted homogeneous of weight
`area - j + k`, which depends on `j - k` only.

* `GradedWeighted`: every `ε`-coefficient of a polynomial is weighted homogeneous.
* `gradeDiff_weighted`: the weight of `ΔA^{[μ]}(j, k)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Polynomial MvPolynomial SkewCoframeRigidity.Coframe

/-- The weight `ℓ` of the coordinate `x_ℓ`, and `0` of `ρ`. -/
def coordWeight : Option ℕ+ → ℤ
  | none => 0
  | some ℓ => ((ℓ : ℕ) : ℤ)

/-- Every `ε`-coefficient of a graded polynomial is weighted homogeneous of weight `d`. -/
def GradedWeighted (q : GradedRing) (d : ℤ) : Prop :=
  ∀ μ, IsWeightedHomogeneous coordWeight (q.coeff μ) d

theorem GradedWeighted.add {q q' : GradedRing} {d : ℤ} (h : GradedWeighted q d)
    (h' : GradedWeighted q' d) : GradedWeighted (q + q') d := fun μ => by
  rw [Polynomial.coeff_add]; exact (h μ).add (h' μ)

theorem GradedWeighted.sub {q q' : GradedRing} {d : ℤ} (h : GradedWeighted q d)
    (h' : GradedWeighted q' d) : GradedWeighted (q - q') d := fun μ => by
  rw [Polynomial.coeff_sub]; exact (h μ).sub (h' μ)

theorem gradedWeighted_zero (d : ℤ) : GradedWeighted 0 d := fun μ => by
  rw [Polynomial.coeff_zero]; exact isWeightedHomogeneous_zero ℚ _ _

theorem GradedWeighted.mul {q q' : GradedRing} {d e : ℤ} (h : GradedWeighted q d)
    (h' : GradedWeighted q' e) : GradedWeighted (q * q') (d + e) := fun μ => by
  rw [Polynomial.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun p _ => (h p.1).mul (h' p.2)

theorem gradedWeighted_one : GradedWeighted 1 0 := fun μ => by
  rw [Polynomial.coeff_one]
  split_ifs
  · exact isWeightedHomogeneous_one ℚ _
  · exact isWeightedHomogeneous_zero ℚ _ _

theorem gradedWeighted_prod {ι : Type*} (s : Finset ι) (g : ι → GradedRing) (e : ι → ℤ)
    (h : ∀ i ∈ s, GradedWeighted (g i) (e i)) : GradedWeighted (∏ i ∈ s, g i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gradedWeighted_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The image of a generic letter. -/
noncomputable def letterImage (k : ℕ) : GradedRing :=
  if h : k = 0 then Polynomial.C (MvPolynomial.X none)
  else Polynomial.X * Polynomial.C (MvPolynomial.X (some ⟨k, Nat.pos_of_ne_zero h⟩))

theorem letterImage_weighted (k : ℕ) : GradedWeighted (letterImage k) (k : ℤ) := fun μ => by
  unfold letterImage
  split_ifs with h
  · subst h
    rw [Polynomial.coeff_C]
    split_ifs
    · exact (isWeightedHomogeneous_X ℚ coordWeight none : _)
    · exact isWeightedHomogeneous_zero ℚ _ _
  · cases μ with
    | zero => rw [Polynomial.coeff_X_mul_zero]; exact isWeightedHomogeneous_zero ℚ _ _
    | succ n =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C]
      split_ifs
      · exact isWeightedHomogeneous_X ℚ coordWeight (some ⟨k, Nat.pos_of_ne_zero h⟩)
      · exact isWeightedHomogeneous_zero ℚ _ _

theorem GradedWeighted.pow {q : GradedRing} {d : ℤ} (h : GradedWeighted q d) (n : ℕ) :
    GradedWeighted (q ^ n) (n * d) := by
  induction n with
  | zero => simpa using gradedWeighted_one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul h
    convert this using 1
    push_cast; ring

theorem gradedWeighted_C (a : ℚ) : GradedWeighted (algebraMap ℚ GradedRing a) 0 := fun μ => by
  rw [show algebraMap ℚ GradedRing a = Polynomial.C (MvPolynomial.C a) from rfl,
    Polynomial.coeff_C]
  split_ifs
  · exact isWeightedHomogeneous_C coordWeight a
  · exact isWeightedHomogeneous_zero ℚ _ _

theorem cohToGraded_eq_aeval : (cohToGraded : CohRing →ₐ[ℚ] GradedRing)
    = MvPolynomial.aeval letterImage := rfl

/-- **The weight survives the passage to the graded ring.**  The image of a polynomial of letter
weight `d` has every `ε`-coefficient of weight `d` in the weights `ℓ` of `x_ℓ`. -/
theorem cohToGraded_weighted (p : CohRing) (d : ℤ) (hp : IsWeightedHomogeneous letterWeight p d) :
    GradedWeighted (cohToGraded p) d := by
  classical
  rw [p.as_sum, map_sum]
  have hz : GradedWeighted (0 : GradedRing) d := gradedWeighted_zero d
  refine Finset.sum_induction _ (fun q => GradedWeighted q d) (fun a b ha hb => ha.add hb) hz
    fun m hm => ?_
  have hmd : Finsupp.weight letterWeight m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [cohToGraded_eq_aeval, MvPolynomial.aeval_monomial]
  have := (gradedWeighted_C (p.coeff m)).mul
    (gradedWeighted_prod m.support (fun i => letterImage i ^ m i)
      (fun i => (m i : ℤ) * (i : ℤ))
      (fun i _ => (letterImage_weighted i).pow (m i)))
  rw [zero_add] at this
  have e : d = ∑ i ∈ m.support, (m i : ℤ) * (i : ℤ) := by
    rw [← hmd, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [letterWeight]
  rw [e]
  exact this

/-- The graded adjugate is the image of the keyed adjugate. -/
theorem absAdj_eq_cohToGraded {n : ℕ} (P : Profile n) (j k : ℤ) :
    absAdj P j k = cohToGraded (keyAdj (betaDiagramOf P) j k) := by
  classical
  by_cases hx : ∃ r, P.xi r = j
  · by_cases hy : ∃ c, P.zeta c = k
    · obtain ⟨r, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      rw [absAdj_flags, adjugate_coherentMatrix]
      exact congrArg _ (keyAdj_apply (betaDiagramOf P) c r).symm
    · have h1 : absAdj P j k = 0 := absAdj_eq_zero_of_col P j (fun c hc => hy ⟨c, hc⟩)
      rw [h1, keyAdj_of_col _ _ (fun c hc => hy ⟨c, hc⟩), map_zero]
  · have h1 : absAdj P j k = 0 := absAdj_eq_zero_of_row P (fun r hr => hx ⟨r, hr⟩) k
    rw [h1, keyAdj_of_row _ (fun r hr => hx ⟨r, hr⟩), map_zero]

theorem areaOf_eq' {n n' : ℕ} {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur) :
    areaOf (betaDiagramOf V) = areaOf (betaDiagramOf V') :=
  (cohSchur_weighted _).inj_right (cohSchur_ne_zero _) (by
    rw [cohSchur_eq_of_profile h]; exact cohSchur_weighted _)

/-- **The weight of the graded adjugate difference.**  For two profiles with the same skew Schur
function, `ΔA^{[μ]}(j, k)` is weighted homogeneous of weight `area - j + k`. -/
theorem gradeDiff_weighted {n n' : ℕ} {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur)
    (μ : ℕ) (j k : ℤ) :
    IsWeightedHomogeneous coordWeight (gradeDiff μ V V' j k)
      (areaOf (betaDiagramOf V) - j + k) := by
  have h1 := cohToGraded_weighted _ _ (keyAdj_weighted (betaDiagramOf V) j k) μ
  have h2 := cohToGraded_weighted _ _ (keyAdj_weighted (betaDiagramOf V') j k) μ
  rw [← areaOf_eq' h] at h2
  unfold gradeDiff gradeAdj
  rw [absAdj_eq_cohToGraded, absAdj_eq_cohToGraded]
  exact h1.sub h2

end SkewRibbonRecognition.Comparison
