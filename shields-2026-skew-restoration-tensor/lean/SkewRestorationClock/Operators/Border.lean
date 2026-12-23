/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Border.lean (proper square)
import SkewRestorationClock.Operators.Selection

/-!
# The bordered inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:border`).

Let `L` be the padded inverse of the square `M[I, C]` and let `a ∉ C`, `b ∉ I` be the deleted
column and row.  Put `u = e_a - L M[·, a]` (`borderU`; for the Toeplitz matrix of `H` and
`a = 0` this is `U = 1 - L H`), `w = e_b - M[b, ·] L` (`borderW`) and
`χ = M[b, a] - M[b, ·] L M[·, a]` (`borderChi`, the Schur complement).  For `χ ≠ 0` the padded
inverse of the bordered square `M[I ∪ {b}, C ∪ {a}]` is `L + χ⁻¹ u ⊗ w` (`borderInv`,
`isPaddedInverse_borderInv`): this is `eq:border`, the retained extreme column and row of the
same elimination.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  (M L : Matrix n n K) (a b : n)

/-- `u = e_a - L M[·, a]`. -/
def borderU : n → K := Pi.single a 1 - L *ᵥ fun i => M i a

/-- `w = e_b - M[b, ·] L`. -/
def borderW : n → K := Pi.single b 1 - (fun c => M b c) ᵥ* L

/-- The Schur complement `χ = M[b, a] - M[b, ·] L M[·, a]`. -/
def borderChi : K := M b a - (fun c => M b c) ⬝ᵥ (L *ᵥ fun i => M i a)

/-- The bordered inverse `L + χ⁻¹ u ⊗ w`. -/
noncomputable def borderInv : Matrix n n K :=
  Matrix.of fun c i => L c i + (borderChi M L a b)⁻¹ * borderU M L a c * borderW M L b i

variable {M L} {C I : Finset n}

theorem borderU_eq_zero (hr : ∀ c ∉ C, ∀ i, L c i = 0) {c : n} (hc : c ∉ C) (hca : c ≠ a) :
    borderU M L a c = 0 := by
  simp [borderU, Matrix.mulVec, dotProduct, hr c hc, Pi.single_apply, hca]

theorem borderW_eq_zero (hcol : ∀ c, ∀ i ∉ I, L c i = 0) {i : n} (hi : i ∉ I) (hib : i ≠ b) :
    borderW M L b i = 0 := by
  simp [borderW, Matrix.vecMul, dotProduct, hcol _ i hi, Pi.single_apply, hib]

theorem sum_borderW_mul (c' : n) :
    ∑ i, borderW M L b i * M i c' = M b c' - ∑ c'', M b c'' * (L * M) c'' c' := by
  simp only [borderW, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.vecMul, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, ite_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c'' _ => Finset.sum_congr rfl fun i _ => by ring

theorem sum_borderW_mul_a : ∑ i, borderW M L b i * M i a = borderChi M L a b := by
  rw [sum_borderW_mul]
  simp only [borderChi, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem sum_borderW_mul_of_mem (hL : IsPaddedInverse M L C I) {c' : n} (hc' : c' ∈ C) :
    ∑ i, borderW M L b i * M i c' = 0 := by
  rw [sum_borderW_mul, sub_eq_zero]
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  · rw [Finset.sum_eq_single c']
    · rw [hL.mul_apply_left, hL.left c' hc' c' hc']; simp
    · intro c'' hc'' hne
      rw [hL.mul_apply_left, hL.left c'' hc'' c' hc']; simp [hne]
    · exact fun h => absurd hc' h
  · intro c'' _ hc''
    simp [Matrix.mul_apply, hL.row_eq_zero c'' hc'']

theorem sum_mul_borderU (i : n) :
    ∑ c, M i c * borderU M L a c = M i a - ∑ i'', (M * L) i i'' * M i'' a := by
  simp only [borderU, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c'' _ => Finset.sum_congr rfl fun i _ => by ring

theorem sum_mul_borderU_b : ∑ c, M b c * borderU M L a c = borderChi M L a b := by
  rw [sum_mul_borderU]
  simp only [borderChi, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem sum_mul_borderU_of_mem (hL : IsPaddedInverse M L C I) {i : n} (hi : i ∈ I) :
    ∑ c, M i c * borderU M L a c = 0 := by
  rw [sum_mul_borderU, sub_eq_zero]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [Finset.sum_eq_single i]
    · rw [hL.mul_apply_right, hL.right i hi i hi]; simp
    · intro i'' hi'' hne
      rw [hL.mul_apply_right, hL.right i hi i'' hi'']; simp [Ne.symm hne]
    · exact fun h => absurd hi h
  · intro i'' _ hi''
    simp [Matrix.mul_apply, hL.col_eq_zero _ i'' hi'']

theorem borderW_b (hcol : ∀ c, ∀ i ∉ I, L c i = 0) (hb : b ∉ I) : borderW M L b b = 1 := by
  simp [borderW, Matrix.vecMul, dotProduct, hcol _ b hb]

theorem borderW_of_ne {i : n} (hib : i ≠ b) :
    borderW M L b i = -∑ c, M b c * L c i := by
  simp [borderW, Matrix.vecMul, dotProduct, Pi.single_apply, hib]

theorem borderU_a (hr : ∀ c ∉ C, ∀ i, L c i = 0) (ha : a ∉ C) : borderU M L a a = 1 := by
  simp [borderU, Matrix.mulVec, dotProduct, hr a ha]

theorem borderU_of_ne {c : n} (hca : c ≠ a) :
    borderU M L a c = -∑ i, L c i * M i a := by
  simp [borderU, Matrix.mulVec, dotProduct, Pi.single_apply, hca]

/-- **`eq:border`**: for `χ ≠ 0` the padded inverse of the bordered square
`M[I ∪ {b}, C ∪ {a}]` is `L + χ⁻¹ u ⊗ w`. -/
theorem isPaddedInverse_borderInv (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (hb : b ∉ I)
    (hχ : borderChi M L a b ≠ 0) :
    IsPaddedInverse M (borderInv M L a b) (insert a C) (insert b I) := by
  have hrow : ∀ c ∉ insert a C, ∀ i, borderInv M L a b c i = 0 := by
    intro c hc i
    rw [Finset.mem_insert, not_or] at hc
    simp [borderInv, hL.row_eq_zero c hc.2 i, borderU_eq_zero a hL.row_eq_zero hc.2 hc.1]
  have hcol : ∀ c, ∀ i ∉ insert b I, borderInv M L a b c i = 0 := by
    intro c i hi
    rw [Finset.mem_insert, not_or] at hi
    simp [borderInv, hL.col_eq_zero c i hi.2, borderW_eq_zero b hL.col_eq_zero hi.2 hi.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hrow
  · exact hcol
  · intro c hc c' hc'
    rw [Finset.sum_subset (Finset.subset_univ (insert b I))
      (fun i _ hi => by rw [hcol c i hi, zero_mul])]
    have hsplit : ∑ i, borderInv M L a b c i * M i c' =
        ∑ i, L c i * M i c' + (borderChi M L a b)⁻¹ * borderU M L a c *
          ∑ i, borderW M L b i * M i c' := by
      simp only [borderInv, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    rcases Finset.mem_insert.mp hc' with rfl | hc'C
    · rw [sum_borderW_mul_a]
      have hA : ∑ i, L c i * M i c' = (Pi.single c' 1 : n → K) c - borderU M L c' c := by
        simp [borderU, Matrix.mulVec, dotProduct]
      rw [hA, mul_assoc, mul_comm (borderU M L c' c), ← mul_assoc, inv_mul_cancel₀ hχ, one_mul]
      simp [Pi.single_apply]
    · rw [sum_borderW_mul_of_mem b hL hc'C, mul_zero, add_zero]
      rcases Finset.mem_insert.mp hc with rfl | hcC
      · have : c ≠ c' := fun h => ha (h ▸ hc'C)
        simp [hL.row_eq_zero c ha, this]
      · have := hL.left c hcC c' hc'C
        rw [← hL.mul_apply_left, Matrix.mul_apply] at this
        exact this
  · intro i hi i' hi'
    rw [Finset.sum_subset (Finset.subset_univ (insert a C))
      (fun c _ hc => by rw [hrow c hc, mul_zero])]
    have hsplit : ∑ c, M i c * borderInv M L a b c i' =
        ∑ c, M i c * L c i' + (borderChi M L a b)⁻¹ * borderW M L b i' *
          ∑ c, M i c * borderU M L a c := by
      simp only [borderInv, Matrix.of_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    rcases Finset.mem_insert.mp hi' with rfl | hi'I
    · rw [borderW_b i' hL.col_eq_zero hb]
      have h0 : ∑ c, M i c * L c i' = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hL.col_eq_zero c i' hb, mul_zero]
      rw [h0, zero_add, mul_one]
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · rw [sum_mul_borderU_b, inv_mul_cancel₀ hχ]; simp
      · rw [sum_mul_borderU_of_mem a hL hiI, mul_zero]
        have : i ≠ i' := fun h => hb (h ▸ hiI)
        simp [this]
    · have hne : i' ≠ b := fun h => hb (h ▸ hi'I)
      rw [borderW_of_ne b hne]
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · rw [sum_mul_borderU_b]
        have : i ≠ i' := fun h => hne h.symm
        rw [show ((borderChi M L a i)⁻¹ * -∑ c, M i c * L c i') * borderChi M L a i =
          -∑ c, M i c * L c i' by field_simp]
        simp [this]
      · rw [sum_mul_borderU_of_mem a hL hiI, mul_zero, add_zero]
        have := hL.right i hiI i' hi'I
        rw [← hL.mul_apply_right, Matrix.mul_apply] at this
        exact this

/-- If the bordered square is invertible then the Schur complement `χ` is nonzero. -/
theorem borderChi_ne_zero (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (hb : b ∉ I)
    (hLf : ∃ Lf, IsPaddedInverse M Lf (insert a C) (insert b I)) : borderChi M L a b ≠ 0 := by
  intro hχ
  obtain ⟨Lf, hf⟩ := hLf
  have hwM : ∀ c ∈ insert a C, ∑ i, borderW M L b i * M i c = 0 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcC
    · rw [sum_borderW_mul_a, hχ]
    · exact sum_borderW_mul_of_mem b hL hcC
  have h1 : ∑ i, borderW M L b i * (∑ c ∈ insert a C, M i c * Lf c b) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert b I)) (fun i _ hi => by
      rw [borderW_eq_zero b hL.col_eq_zero (fun h => hi (Finset.mem_insert_of_mem h))
        (fun h => hi (h ▸ Finset.mem_insert_self _ _)), zero_mul])]
    rw [Finset.sum_eq_single b]
    · rw [hf.right b (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _), borderW_b b
        hL.col_eq_zero hb]; simp
    · intro i hi hne
      rw [hf.right i hi b (Finset.mem_insert_self _ _), if_neg hne, mul_zero]
    · exact fun h => absurd (Finset.mem_insert_self _ _) h
  have h2 : ∑ i, borderW M L b i * (∑ c ∈ insert a C, M i c * Lf c b) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c hc => ?_
    have := hwM c hc
    calc ∑ i, borderW M L b i * (M i c * Lf c b) = (∑ i, borderW M L b i * M i c) * Lf c b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, zero_mul]
  rw [h1] at h2
  exact one_ne_zero h2

section Toeplitz

open PowerSeries

variable {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}

theorem coeffVec_one_eq_single : coeffVec m (1 : K⟦X⟧) = Pi.single 0 1 := by
  ext i
  by_cases h : i = 0
  · subst h; simp [coeffVec]
  · have : (i : ℕ) ≠ 0 := fun hh => h (Fin.ext hh)
    simp [coeffVec, coeff_one, this, h]

/-- `u = U`: the vector `e_0 - L M[·, 0]` of the bordered inverse is `U = 1 - L H`. -/
theorem borderU_eq_unitU (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    borderU (mulMat m H) L 0 = coeffVec m (unitU m L H) := by
  ext c
  simp only [borderU, unitU, Pi.sub_apply, coeffVec, map_sub, coeff_ofVec_fin]
  rw [show ((1 : K⟦X⟧).coeff c) = (coeffVec m (1 : K⟦X⟧)) c from rfl, coeffVec_one_eq_single]
  congr 1

/-- The Schur complement `χ = [z^m] V`. -/
theorem borderChi_eq_coeff (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    borderChi (mulMat m H) L 0 (Fin.last m) = coeff m (valueV m L H) := by
  set w : Fin (m + 1) → K := L *ᵥ coeffVec m H with hw
  have h1 : coeff m (valueV m L H) = coeff m H - coeff m (ofVec m w * H) := by
    rw [valueV, unitU, mul_sub, mul_one, map_sub, mul_comm H (ofVec m w)]
  have h2 : coeff m (ofVec m w * H) = ∑ c : Fin (m + 1), w c * coeff (m - (c : ℕ)) H := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Fin.sum_univ_eq_sum_range (fun k => coeff k (ofVec m w) * coeff (m - k) H) (m + 1)]
    exact Finset.sum_congr rfl fun c _ => by rw [coeff_ofVec_fin]
  rw [h1, h2]
  have hcol : (fun i => mulMat m H i 0) = coeffVec m H := by
    ext i; simp [mulMat_apply, coeffVec]
  have e1 : mulMat m H (Fin.last m) 0 = coeff m H := by simp [mulMat_apply]
  have e2 : ∑ c, mulMat m H (Fin.last m) c * (L *ᵥ coeffVec m H) c =
      ∑ c : Fin (m + 1), w c * coeff (m - (c : ℕ)) H := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (c : ℕ) ≤ m := Nat.lt_succ_iff.mp c.2
    rw [mulMat_apply]
    simp only [Fin.val_last, this, ↓reduceIte, hw]
    ring
  simp only [borderChi, dotProduct, hcol] at e2 ⊢
  rw [e1, e2]

/-- The row vector `w = e_m - M[m, ·] L` is the reversed `U` of the turned board: `U_{B*}` is
built with the antidiagonal transpose of `L`. -/
theorem borderW_eq_unitU_antiT (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) :
    borderW (mulMat m H) L (Fin.last m) i = coeffVec m (unitU m (antiT L) H) i.rev := by
  simp only [borderW, unitU, coeffVec, Pi.sub_apply, map_sub, coeff_ofVec_fin, Matrix.vecMul,
    dotProduct, Matrix.mulVec, antiT_apply]
  congr 1
  · by_cases h : i = Fin.last m
    · subst h; simp [coeff_one]
    · have hi : (i : ℕ) < m := by
        have := Fin.val_lt_last h
        simpa using this
      have h' : ((i.rev : Fin (m + 1)) : ℕ) ≠ 0 := by rw [Fin.val_rev]; omega
      have h'' : m - (i : ℕ) ≠ 0 := by omega
      simp [h, coeff_one, h', h'']
  · rw [← Equiv.sum_comp Fin.revPerm (fun x => mulMat m H (Fin.last m) x * L x i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, mulMat_apply, Fin.val_rev, Fin.val_last]
    have hc := c.2
    have : m + 1 - (↑c + 1) ≤ m := by omega
    simp only [this, ↓reduceIte, show m - (m + 1 - (↑c + 1)) = c by omega]
    ring

end Toeplitz

end SkewRestorationClock.Operators
