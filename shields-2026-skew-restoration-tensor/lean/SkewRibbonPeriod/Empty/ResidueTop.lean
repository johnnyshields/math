-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ResidueTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ResidueTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ResidueTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The top band component of a board determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, `eq:empty-floor`): "Assign degree `⌊j/g⌋` to `h_j`.  In
the whole top degree, a matching has no residue inversion."

Write each label as `x = g ⌊x/g⌋ + (x mod g)`.  The entry `h_{x-y}` has band degree
`⌊x/g⌋ - ⌊y/g⌋ - [x mod g < y mod g]`, so the term of a permutation has band degree
`W - (number of residue inversions)`, where `W = ∑ ⌊x_i/g⌋ - ∑ ⌊y_j/g⌋`.  Hence every component of
band degree above `W` vanishes, and the component of band degree `W` is the determinant of the
masked board keeping the entries with `x_i mod g ≥ y_j mod g` (`bandTop_boardDet`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

variable {s : ℕ}

/-- The band degree `⌊k/g⌋` of `h_k`. -/
def bandW (g : ℕ) : ℕ+ → ℤ := fun k => ((k : ℕ) : ℤ) / (g : ℤ)

/-- The residue inversion indicator of a pair of labels. -/
def resInv (g : ℕ) (x y : ℤ) : ℤ := if x % (g : ℤ) < y % (g : ℤ) then 1 else 0

/-- The masked board: the entries without residue inversion. -/
noncomputable def residueTopMat (g : ℕ) (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun i j => if X i % (g : ℤ) < Y j % (g : ℤ) then 0 else complete (X i - Y j)

/-- The top band degree `W = ∑ ⌊x_i/g⌋ - ∑ ⌊y_j/g⌋`. -/
def bandTopDeg (g : ℕ) (X Y : Fin s → ℤ) : ℤ := ∑ i, X i / (g : ℤ) - ∑ j, Y j / (g : ℤ)

theorem ediv_sub_eq {g : ℤ} (hg : 0 < g) (x y : ℤ) :
    (x - y) / g = x / g - y / g - if x % g < y % g then 1 else 0 := by
  have hx := Int.emod_add_mul_ediv x g
  have hy := Int.emod_add_mul_ediv y g
  have hx0 := Int.emod_nonneg x hg.ne'
  have hy0 := Int.emod_nonneg y hg.ne'
  have hxg := Int.emod_lt_of_pos x hg
  have hyg := Int.emod_lt_of_pos y hg
  split_ifs with h
  · have e : x - y = (x % g - y % g + g) + g * (x / g - y / g - 1) := by linarith
    rw [e, Int.add_mul_ediv_left _ _ hg.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  · have e : x - y = (x % g - y % g) + g * (x / g - y / g) := by linarith
    rw [e, Int.add_mul_ediv_left _ _ hg.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring

/-- **The band degree of an entry.** -/
theorem isWeightedHomogeneous_complete {g : ℕ} (hg : 0 < g) (x y : ℤ) :
    IsWeightedHomogeneous (bandW g) (complete (x - y))
      (x / (g : ℤ) - y / (g : ℤ) - resInv g x y) := by
  rcases lt_trichotomy (x - y) 0 with hl | hz | hp
  · rw [complete_of_neg hl]; exact isWeightedHomogeneous_zero _ _ _
  · have : x = y := by omega
    subst this
    rw [sub_self, complete_zero]
    simp only [resInv, lt_irrefl, ite_false, sub_self]
    exact isWeightedHomogeneous_one (R := ℚ) (bandW g)
  · rw [complete_of_pos hp]
    have e : bandW g ⟨(x - y).toNat, by omega⟩ = x / (g : ℤ) - y / (g : ℤ) - resInv g x y := by
      unfold bandW resInv
      simp only [PNat.mk_coe]
      rw [Int.toNat_of_nonneg hp.le]
      exact ediv_sub_eq (by exact_mod_cast hg) x y
    rw [← e]
    exact isWeightedHomogeneous_X _ _ _

/-- The term of a permutation has band degree `W` minus its residue inversions. -/
theorem isWeightedHomogeneous_term {g : ℕ} (hg : 0 < g) (X Y : Fin s → ℤ)
    (σ : Equiv.Perm (Fin s)) :
    IsWeightedHomogeneous (bandW g) (∏ i, boardMat X Y (σ i) i)
      (bandTopDeg g X Y - ∑ i, resInv g (X (σ i)) (Y i)) := by
  have h := IsWeightedHomogeneous.prod (w := bandW g) Finset.univ
    (fun i => boardMat X Y (σ i) i)
    (fun i => X (σ i) / (g : ℤ) - Y i / (g : ℤ) - resInv g (X (σ i)) (Y i))
    (fun i _ => isWeightedHomogeneous_complete hg _ _)
  have e : ∑ i, (X (σ i) / (g : ℤ) - Y i / (g : ℤ) - resInv g (X (σ i)) (Y i)) =
      bandTopDeg g X Y - ∑ i, resInv g (X (σ i)) (Y i) := by
    unfold bandTopDeg
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i => X i / (g : ℤ))]
  rw [e] at h
  exact h

theorem resInv_nonneg (g : ℕ) (x y : ℤ) : 0 ≤ resInv g x y := by
  unfold resInv; split_ifs <;> norm_num

/-- **`eq:empty-floor`, the top band.**  The component of band degree `W` of a board determinant
is the determinant of the masked board without residue inversions. -/
theorem bandTop_boardDet {g : ℕ} (hg : 0 < g) (X Y : Fin s → ℤ) :
    weightedHomogeneousComponent (bandW g) (bandTopDeg g X Y) (boardDet X Y) =
      (residueTopMat g X Y).det := by
  classical
  unfold boardDet
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  have hT := isWeightedHomogeneous_term hg X Y σ
  by_cases hinv : ∑ i, resInv g (X (σ i)) (Y i) = 0
  · rw [hinv, sub_zero] at hT
    rw [hT.weightedHomogeneousComponent_same]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 : resInv g (X (σ i)) (Y i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => resInv_nonneg g _ _)).mp hinv i
        (Finset.mem_univ _)
    unfold resInv at h0
    simp only [boardMat, residueTopMat, Matrix.of_apply]
    split_ifs at h0 ⊢ with h
    · norm_num at h0
    · rfl
  · rw [hT.weightedHomogeneousComponent_ne _ (by omega)]
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinv
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    unfold resInv at hi
    simp only [residueTopMat, Matrix.of_apply]
    split_ifs at hi ⊢ with h
    · rfl
    · exact absurd rfl hi

/-- **Nothing lies above the top band.** -/
theorem bandAbove_boardDet {g : ℕ} (hg : 0 < g) (X Y : Fin s → ℤ) {m : ℤ}
    (hm : bandTopDeg g X Y < m) :
    weightedHomogeneousComponent (bandW g) m (boardDet X Y) = 0 := by
  classical
  unfold boardDet
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  have hT := isWeightedHomogeneous_term hg X Y σ
  have : 0 ≤ ∑ i, resInv g (X (σ i)) (Y i) :=
    Finset.sum_nonneg fun j _ => resInv_nonneg g _ _
  rw [hT.weightedHomogeneousComponent_ne _ (by omega), smul_zero]

/-- **The residue blocks of the top band.**  If the columns are matched to the rows residue by
residue through `τ`, the top band is `± ∏_r` of the same-residue sub-boards, whose entries are
`h_{x-y}` with `x ≡ y ≡ r (mod g)`, so `h_{gk}` alone. -/
theorem residueTopMat_det_blocks (g : ℕ) (X Y : Fin s → ℤ) (τ : Equiv.Perm (Fin s))
    (hτ : ∀ i, Y (τ i) % (g : ℤ) = X i % (g : ℤ)) :
    (residueTopMat g X Y).det = Equiv.Perm.sign τ *
      ∏ a ∈ univ.image (fun i => OrderDual.toDual (X i % (g : ℤ))),
        ((boardMat X (Y ∘ τ)).toSquareBlock (fun i => OrderDual.toDual (X i % (g : ℤ))) a).det := by
  classical
  set b : Fin s → (ℤ)ᵒᵈ := fun i => OrderDual.toDual (X i % (g : ℤ)) with hb
  have hsub : (residueTopMat g X Y).submatrix id τ = (residueTopMat g X (Y ∘ τ)) := by
    ext i j; simp [residueTopMat]
  have htri : (residueTopMat g X (Y ∘ τ)).BlockTriangular b := by
    intro i j hij
    simp only [residueTopMat, Matrix.of_apply, Function.comp_apply, hτ]
    exact if_pos hij
  have hblk : ∀ a, (residueTopMat g X (Y ∘ τ)).toSquareBlock b a =
      (boardMat X (Y ∘ τ)).toSquareBlock b a := by
    intro a
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, residueTopMat, boardMat,
      Function.comp_apply, hτ]
    have : X i % (g : ℤ) = X j % (g : ℤ) := by
      have := hi.trans hj.symm
      exact OrderDual.toDual.injective this
    rw [this]; simp
  have hdet := htri.det
  simp only [hblk] at hdet
  have hp := Matrix.det_permute' τ (residueTopMat g X Y)
  rw [hsub, hdet] at hp
  have hs : (Equiv.Perm.sign τ : CompleteRing) * Equiv.Perm.sign τ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc (residueTopMat g X Y).det = (Equiv.Perm.sign τ : CompleteRing) * Equiv.Perm.sign τ *
        (residueTopMat g X Y).det := by rw [hs, one_mul]
    _ = _ := by rw [mul_assoc, ← hp]

end SkewRibbonPeriod
