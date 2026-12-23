-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/TopDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/TopDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/TopDegree.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import SkewRibbonPeriod.Coincident.Chart.SplitChart

/-!
# The `g`-graded top component of a board determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; the exact degree
`L - #{x : x mod g < π(x) mod g}` and `eq:marked-floor`).

Give the complete generator `h_j` the degree `⌊j / g⌋`.  For beta lists `ρ` (rows) and `κ`
(columns), the term of a permutation `σ` in `det (h_{ρ i - κ j})` has degree
`L - #{i : ρ (σ i) mod g < κ i mod g}`, with `L = ∑ ⌊ρ i / g⌋ - ∑ ⌊κ i / g⌋`
(`degree_term`).  Hence the degree-`L` component of the determinant is the determinant of the
matrix with the residue-inversion entries zeroed (`top_component_belt`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial SkewJacobiNegative Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree of the complete generator `h_j`: `⌊j / g⌋`. -/
def gWeight (g : ℕ) : ℕ+ → ℤ := fun j => ((j : ℕ) : ℤ) / g

/-- The floor of a difference of two naturals splits through the residues. -/
theorem floor_sub {g : ℕ} (hg : 0 < g) (a b : ℕ) :
    (((a : ℤ) - b) / g) =
      (a : ℤ) / g - (b : ℤ) / g - (if a % g < b % g then 1 else 0) := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have h1 : (g : ℤ) * ((a : ℤ) / g) + (a : ℤ) % g = a := Int.mul_ediv_add_emod _ _
  have h2 : (g : ℤ) * ((b : ℤ) / g) + (b : ℤ) % g = b := Int.mul_ediv_add_emod _ _
  have ha0 : 0 ≤ (a : ℤ) % g := Int.emod_nonneg _ hg'.ne'
  have hb0 : 0 ≤ (b : ℤ) % g := Int.emod_nonneg _ hg'.ne'
  have ha1 : (a : ℤ) % g < g := Int.emod_lt_of_pos _ hg'
  have hb1 : (b : ℤ) % g < g := Int.emod_lt_of_pos _ hg'
  have hcmp : (a % g < b % g) ↔ ((a : ℤ) % g < (b : ℤ) % g) := by
    constructor <;> intro h <;> omega
  by_cases h : a % g < b % g
  · have h' := hcmp.mp h
    have key : ((a : ℤ) - (b : ℤ)) / (g : ℤ) = (a : ℤ) / g - (b : ℤ) / g - 1 ∧
        ((a : ℤ) - (b : ℤ)) % (g : ℤ) = (a : ℤ) % g - (b : ℤ) % g + g :=
      (Int.ediv_emod_unique hg').mpr ⟨by nlinarith, by omega, by omega⟩
    simp only [h, ite_true]
    exact key.1
  · have h' : ¬ ((a : ℤ) % g < (b : ℤ) % g) := fun x => h (hcmp.mpr x)
    have key : ((a : ℤ) - (b : ℤ)) / (g : ℤ) = (a : ℤ) / g - (b : ℤ) / g ∧
        ((a : ℤ) - (b : ℤ)) % (g : ℤ) = (a : ℤ) % g - (b : ℤ) % g :=
      (Int.ediv_emod_unique hg').mpr ⟨by nlinarith, by omega, by omega⟩
    simp only [h, ite_false, sub_zero]
    exact key.1

/-- Every board entry is weighted homogeneous of the degree `⌊(ρ i - κ j) / g⌋`. -/
theorem complete_hom (g : ℕ) (k : ℤ) :
    IsWeightedHomogeneous (gWeight g) (complete k : CompleteRing) (k / g) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [complete_of_neg hk]; exact isWeightedHomogeneous_zero _ _ _
  · simp only [complete_zero, Int.zero_ediv]; exact isWeightedHomogeneous_one _ _
  · rw [complete_of_pos hk]
    have := isWeightedHomogeneous_X ℚ (gWeight g) (⟨k.toNat, by omega⟩ : ℕ+)
    have e : gWeight g ⟨k.toNat, by omega⟩ = k / g := by
      simp [gWeight, Int.toNat_of_nonneg hk.le]
    rwa [e] at this

/-- The board matrix `(h_{ρ i - κ j})`. -/
noncomputable def beltMat (ρ κ : ι → ℕ) : Matrix ι ι CompleteRing :=
  Matrix.of fun i j => complete ((ρ i : ℤ) - κ j)

/-- The board matrix with the residue-inversion entries zeroed. -/
noncomputable def topMat (g : ℕ) (ρ κ : ι → ℕ) : Matrix ι ι CompleteRing :=
  Matrix.of fun i j => if ρ i % g < κ j % g then 0 else complete ((ρ i : ℤ) - κ j)

/-- The top degree `L = ∑ ⌊ρ i / g⌋ - ∑ ⌊κ i / g⌋`. -/
def topDegreeL (g : ℕ) (ρ κ : ι → ℕ) : ℤ := ∑ i, (ρ i : ℤ) / g - ∑ i, (κ i : ℤ) / g

omit [DecidableEq ι] in
/-- The degree of the term of `σ`, as `L` minus the number of residue inversions. -/
theorem degree_term {g : ℕ} (hg : 0 < g) (ρ κ : ι → ℕ) (σ : Equiv.Perm ι) :
    ∑ i, (((ρ (σ i) : ℤ) - κ i) / g) =
      topDegreeL g ρ κ - ∑ i, (if ρ (σ i) % g < κ i % g then (1 : ℤ) else 0) := by
  have h1 : ∑ i, (ρ (σ i) : ℤ) / g = ∑ i, (ρ i : ℤ) / g :=
    Equiv.sum_comp σ (fun i => (ρ i : ℤ) / g)
  simp only [floor_sub hg, Finset.sum_sub_distrib]
  unfold topDegreeL
  rw [h1]

/-- The degree-`L` component of the board determinant is the determinant with the
residue-inversion entries zeroed. -/
theorem top_component_belt {g : ℕ} (hg : 0 < g) (ρ κ : ι → ℕ) :
    weightedHomogeneousComponent (gWeight g) (topDegreeL g ρ κ) (beltMat ρ κ).det =
      (topMat g ρ κ).det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hhom : IsWeightedHomogeneous (gWeight g) (∏ i, beltMat ρ κ (σ i) i)
      (∑ i, (((ρ (σ i) : ℤ) - κ i) / g)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => complete_hom g _
  rw [Units.smul_def, map_zsmul, Units.smul_def]
  congr 1
  have hprod : ∏ i, topMat g ρ κ (σ i) i =
      if ∀ i, ¬ ρ (σ i) % g < κ i % g then ∏ i, beltMat ρ κ (σ i) i else 0 := by
    have : ∀ i, topMat g ρ κ (σ i) i =
        if ¬ ρ (σ i) % g < κ i % g then beltMat ρ κ (σ i) i else 0 := by
      intro i; simp only [topMat, beltMat, Matrix.of_apply]; split_ifs <;> simp_all
    simp only [this]
    rw [Finset.prod_ite_zero]
    simp
  rw [hprod]
  have hdeg := degree_term hg ρ κ σ
  have hnn : 0 ≤ ∑ i, (if ρ (σ i) % g < κ i % g then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  split_ifs with hall
  · have hz : ∑ i, (if ρ (σ i) % g < κ i % g then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hall i]
    rw [hdeg, hz, sub_zero] at hhom
    exact hhom.weightedHomogeneousComponent_same
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hpos : 0 < ∑ i, (if ρ (σ i) % g < κ i % g then (1 : ℤ) else 0) :=
      lt_of_lt_of_le (by simp [hi]) (Finset.single_le_sum (f := fun i =>
        if ρ (σ i) % g < κ i % g then (1 : ℤ) else 0) (fun j _ => by split_ifs <;> norm_num)
        (Finset.mem_univ i))
    refine hhom.weightedHomogeneousComponent_ne _ ?_
    rw [hdeg]; omega

section Evaluation

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The specialization of the complete generators to the kept values `hn`. -/
noncomputable def evalHn (g u : ℕ) (lo x : ℕ → K) : CompleteRing →ₐ[ℚ] K :=
  MvPolynomial.aeval fun j : ℕ+ => hn g u lo x j

theorem evalHn_complete (g u : ℕ) (lo x : ℕ → K) (k : ℤ) :
    evalHn g u lo x (complete k) = if k < 0 then 0 else hn g u lo x k.toNat := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk]
  · simp [hn]
  · rw [complete_of_pos hk]
    simp only [not_lt.mpr hk.le, ↓reduceIte]
    exact MvPolynomial.aeval_X _ _

theorem evalHn_topMat (g u : ℕ) (lo x : ℕ → K) (ρ κ : ι → ℕ) :
    (evalHn g u lo x).toRingHom.mapMatrix (topMat g ρ κ) =
      Matrix.of fun i j => topE g u lo x (ρ i) (κ j) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, topMat, Matrix.of_apply, topE]
  by_cases h1 : ρ i % g < κ j % g
  · simp [h1]
  · by_cases h2 : ρ i < κ j
    · have : ((ρ i : ℤ) - κ j) < 0 := by omega
      simp [h1, h2, this]
    · have : ¬ ((ρ i : ℤ) - κ j) < 0 := by omega
      have e : ((ρ i : ℤ) - κ j).toNat = ρ i - κ j := by omega
      simp [h1, h2, evalHn_complete, this, e]

/-- The marked floor of the top component, on the chart's marked and private bands:
`eq:marked-floor`, `Top_g Q_S = G_private Q_M` after specialization. -/
theorem top_component_split {g : ℕ} (hg : 0 < g) (u L : ℕ) (lo x : ℕ → K) (ρ κ : ι → ℕ)
    (hmark : ∀ i, (κ i % g ≤ u ↔ ρ i % g ≤ u))
    (hsq : ∀ i, ¬ ρ i % g ≤ u → ρ i / g = κ i / g)
    (hbd : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) :
    evalHn g u lo x (weightedHomogeneousComponent (gWeight g) (topDegreeL g ρ κ)
        (beltMat ρ κ).det) =
      ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).toSquareBlock (splitBand g u L ρ)
          (Fin.last L)).det *
        ∏ k : Fin L, ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).toSquareBlock
          (splitBand g u L ρ) k.castSucc).det := by
  rw [top_component_belt hg, ← det_split_topE g u L hg lo x ρ κ hmark hsq hbd,
    ← evalHn_topMat g u lo x ρ κ]
  exact RingHom.map_det (evalHn g u lo x).toRingHom (topMat g ρ κ)

end Evaluation

/-- The board matrix of beta lists `ρ`, `κ` over `Fin s` is the Jacobi--Trudi board matrix. -/
theorem beltMat_eq_boardMat {s : ℕ} (ρ κ : Fin s → ℕ) :
    beltMat ρ κ = boardMat (fun i => (ρ i : ℤ)) (fun j => (κ j : ℤ)) := rfl

/-- The `g`-graded top component of the skew Schur function of a connected diagram whose beta
lists are `ρ`, `κ` (as natural numbers) is the determinant with the residue-inversion entries
zeroed. -/
theorem top_component_profile {n : ℕ} (P : SkewGluing.Profile n) {g : ℕ} (hg : 0 < g)
    (ρ κ : Fin (n + 1) → ℕ) (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ j) :
    weightedHomogeneousComponent (gWeight g) (topDegreeL g ρ κ) P.schur =
      (topMat g ρ κ).det := by
  rw [← boardDet_profile P, ← top_component_belt hg ρ κ]
  have h1 : P.xi = fun i => (ρ i : ℤ) := funext hρ
  have h2 : P.zeta = fun j => (κ j : ℤ) := funext hκ
  rw [h1, h2]
  rfl

end SkewRibbonPeriod
