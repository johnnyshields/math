/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Degree.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import SkewParityWord.Basic
import SkewParityWord.Degree.SortedMonomial
import SkewParityWord.Example.OfLists

/-!
# The row monomial and the extreme generator of `s_{X,Y}`

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`), the final paragraphs of the proof of `thm:parity` for
nonempty connected diagrams in unpadded frames: the sorted monomial survives in `s_{X,Y}`, no
term has larger degree, and `h_N` occurs with no higher generator, so the largest index and the
maximum degree recover `N` and `r`.

In `Lam = ℚ[h₁, h₂, …]` each `h_j`, `j ≥ 1`, has degree one, so the degree of a polynomial is
`MvPolynomial.totalDegree`, and "the generator `h_j` occurs" is `m j ≠ 0` for a monomial `m` in
the support.  The named steps are `FlagPair.coeff_sorted` (the sorted monomial has coefficient
`1`), `FlagPair.totalDegree_s_le` and `FlagPair.totalDegree_s_eq` (the degree is `r`),
`FlagPair.s_mem_supported` (no generator above `N`) and `FlagPair.exists_support_N` (`h_N`
occurs).

Sorry-free.
-/

namespace SkewParityWord

open MvPolynomial

variable {N r N' r' : ℕ}

/-! ## Gaps of a flag pair -/

theorem FlagPair.strictMono_x (F : FlagPair N r) : StrictMono F.x :=
  (F.X.orderEmbOfFin F.hX).strictMono

theorem FlagPair.strictMono_y (F : FlagPair N r) : StrictMono F.y :=
  (F.Y.orderEmbOfFin F.hY).strictMono

theorem FlagPair.x_le_frame (F : FlagPair N r) (i : Fin r) : F.x i ≤ N := by
  have h : F.x i ∈ F.X := Finset.orderEmbOfFin_mem F.X F.hX i
  have := Finset.mem_range.mp (F.hXI h)
  omega

theorem FlagPair.s_eq (F : FlagPair N r) :
    F.s = (Matrix.of fun i j : Fin r ↦ hh ((F.x i : ℤ) - F.y j)).det := rfl

/-- No generator above `h_N` occurs in `s_{X,Y}`: every gap `x_i - y_j` is at most `N`. -/
theorem FlagPair.s_mem_supported (F : FlagPair N r) : F.s ∈ supported ℚ (Set.Iio (N + 1)) := by
  rw [F.s_eq]
  refine det_mem_supported _ fun i j ↦ ?_
  refine hh_mem_supported ?_
  have := F.x_le_frame i
  omega

/-- No term of `s_{X,Y}` has degree above `r`, each positive `h_j` having degree one. -/
theorem FlagPair.totalDegree_s_le (F : FlagPair N r) : F.s.totalDegree ≤ r := by
  rw [F.s_eq]
  exact totalDegree_det_le _ fun i j ↦ totalDegree_hh_le _

/-- The sorted monomial `∏ h_{x_i - y_i}` has coefficient `1` in `s_{X,Y}`. -/
theorem FlagPair.coeff_sorted (F : FlagPair N r) :
    F.s.coeff (gapMon fun i ↦ (F.x i : ℤ) - F.y i) = 1 := by
  rw [F.s_eq]
  exact det_coeff_sorted F.x F.y F.strictMono_x F.strictMono_y F.weak

/-- With all row lengths positive, the sorted monomial has degree `r`, so `s_{X,Y}` has degree
exactly `r`. -/
theorem FlagPair.totalDegree_s_eq (F : FlagPair N r) (hpos : ∀ i, F.y i < F.x i) :
    F.s.totalDegree = r := by
  refine le_antisymm F.totalDegree_s_le ?_
  have hmem : (gapMon fun i ↦ (F.x i : ℤ) - F.y i) ∈ F.s.support := by
    rw [MvPolynomial.mem_support_iff, F.coeff_sorted]
    exact one_ne_zero
  have := le_totalDegree hmem
  have h2 : degFun (gapMon fun i ↦ (F.x i : ℤ) - F.y i) = r :=
    degFun_gapMon_of_pos _ fun i ↦ by have := hpos i; omega
  have h3 : degFun (gapMon fun i ↦ (F.x i : ℤ) - F.y i) ≤ F.s.totalDegree := this
  omega

/-- **The extreme generator occurs.**  For a nonempty connected diagram in its unpadded frame the
generator `h_N` occurs in `s_{X,Y}`: expanding along the row `x_r = N`, the entry `h_N` sits in
the column `y_1 = 0` only, and its cofactor is a determinant whose sorted monomial survives
(`det_coeff_sorted`) and contains no `h_N`. -/
theorem FlagPair.exists_support_N (F : FlagPair N r) (hF : F.UnpaddedConnected) :
    ∃ m ∈ F.s.support, m N ≠ 0 := by
  obtain ⟨hr, hy0, hxN, hpos, hconn⟩ := hF
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hxl : F.x (Fin.last r') = N := hxN _ (by simp)
  have hy0' : F.y 0 = 0 := hy0 _ rfl
  have hN : 0 < N := by
    have := hpos (Fin.last r')
    omega
  have hxlt : ∀ i' : Fin r', F.x (Fin.castSucc i') < N := fun i' ↦ by
    have := F.strictMono_x (Fin.castSucc_lt_last i')
    rwa [hxl] at this
  have hylt : ∀ j' : Fin r', 0 < F.y j'.succ := fun j' ↦ by
    have := F.strictMono_y (Fin.succ_pos j')
    simpa [hy0'] using this
  set S : Set ℕ := Set.Iio N with hS
  set A : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Lam :=
    Matrix.of fun i j ↦ hh ((F.x i : ℤ) - F.y j) with hA
  have hmin : ∀ j : Fin (r' + 1),
      (A.submatrix (Fin.last r').succAbove j.succAbove).det ∈ supported ℚ S := by
    intro j
    refine det_mem_supported _ fun i' j' ↦ ?_
    simp only [Matrix.submatrix_apply, hA, Matrix.of_apply, Fin.succAbove_last]
    refine hh_mem_supported ?_
    have := hxlt i'
    omega
  have hlap := Matrix.det_succ_row A (Fin.last r')
  rw [Fin.sum_univ_succ] at hlap
  set C : Lam := (-1) ^ ((Fin.last r' : ℕ) + ((0 : Fin (r' + 1)) : ℕ)) *
    (A.submatrix (Fin.last r').succAbove (0 : Fin (r' + 1)).succAbove).det with hC
  set R : Lam := ∑ j : Fin r', (-1) ^ ((Fin.last r' : ℕ) + (j.succ : ℕ)) * A (Fin.last r') j.succ *
    (A.submatrix (Fin.last r').succAbove j.succ.succAbove).det with hR
  have hA0 : A (Fin.last r') 0 = MvPolynomial.X N := by
    simp only [hA, Matrix.of_apply, hxl, hy0']
    simpa using hh_natCast hN
  have hs : F.s = MvPolynomial.X N * C + R := by
    rw [F.s_eq]
    change A.det = _
    rw [hlap, hA0]
    simp only [hC, hR]
    ring
  have hRmem : R ∈ supported ℚ S := by
    refine Subalgebra.sum_mem _ fun j' _ ↦ ?_
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (hmin _)
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · simp only [hA, Matrix.of_apply]
      refine hh_mem_supported ?_
      have := hylt j'
      rw [hxl]
      omega
  have hminor : A.submatrix (Fin.last r').succAbove (0 : Fin (r' + 1)).succAbove =
      Matrix.of fun i j : Fin r' ↦ hh (((F.x (Fin.castSucc i) : ℕ) : ℤ) - F.y j.succ) := by
    ext i j
    simp [hA, Fin.succAbove_last, Fin.succAbove_zero]
  have hcoef := det_coeff_sorted (fun i : Fin r' ↦ F.x (Fin.castSucc i))
    (fun j : Fin r' ↦ F.y j.succ) (F.strictMono_x.comp (Fin.strictMono_castSucc))
    (F.strictMono_y.comp (Fin.strictMono_succ)) fun i ↦ by
      have := hconn (Fin.castSucc i) i.succ (by simp)
      exact this
  rw [← hminor] at hcoef
  set m0 := gapMon fun i : Fin r' ↦ (((F.x (Fin.castSucc i) : ℕ) : ℤ) - F.y i.succ) with hm0
  have hm0mem : m0 ∈ (A.submatrix (Fin.last r').succAbove
      (0 : Fin (r' + 1)).succAbove).det.support := by
    rw [mem_support_iff, hcoef]
    exact one_ne_zero
  have hm0N : m0 N = 0 :=
    apply_eq_zero_of_mem_supported (hmin 0) hm0mem (by simp [hS])
  refine ⟨m0 + Finsupp.single N 1, ?_, by simp [hm0N]⟩
  have hadd : ∀ (p q : Lam) (m : ℕ →₀ ℕ), (p + q).coeff m = p.coeff m + q.coeff m :=
    fun p q m ↦ rfl
  rw [mem_support_iff, hs, hadd, mul_comm, coeff_mul_X]
  have hR0 : R.coeff (m0 + Finsupp.single N 1) = 0 := by
    by_contra hne
    have := apply_eq_zero_of_mem_supported hRmem (mem_support_iff.mpr hne) (i := N)
      (by simp [hS])
    simp [hm0N] at this
  have hk : ∀ k : ℕ, ((-1 : Lam) ^ k) = MvPolynomial.C ((-1 : ℚ) ^ k) := fun k ↦ by simp
  rw [hR0, add_zero, hC, hk, coeff_C_mul, hcoef]
  simp

/-- The span `N` is determined by `s_{X,Y}` among connected unpadded diagrams: it is the largest
generator index. -/
theorem FlagPair.le_of_s_eq_connected (F : FlagPair N r) (F' : FlagPair N' r')
    (hF : F.UnpaddedConnected) (h : F.s = F'.s) : N ≤ N' := by
  obtain ⟨m, hm, hmN⟩ := F.exists_support_N hF
  by_contra hlt
  have hmem : F.s ∈ supported ℚ (Set.Iio (N' + 1)) := h ▸ F'.s_mem_supported
  exact hmN (apply_eq_zero_of_mem_supported hmem hm (by simp; omega))

/-- For nonempty connected diagrams in unpadded frames, equality of the ordinary determinants
forces the spans and the row counts to agree. -/
theorem FlagPair.eq_of_s_eq_connected (F : FlagPair N r) (F' : FlagPair N' r')
    (hF : F.UnpaddedConnected) (hF' : F'.UnpaddedConnected) (h : F.s = F'.s) :
    N = N' ∧ r = r' := by
  refine ⟨le_antisymm (F.le_of_s_eq_connected F' hF h) (F'.le_of_s_eq_connected F hF' h.symm), ?_⟩
  have h1 := F.totalDegree_s_eq hF.2.2.2.1
  have h2 := F'.totalDegree_s_eq hF'.2.2.2.1
  rw [← h1, ← h2, h]

/-! ## Non-vacuity -/

/-- Smallest instance: `N = 1`, a single row from `0` to `1`. -/
theorem listData_one : FlagPair.ListData 1 [1] [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The single row `(X, Y) = ({1}, {0})` in the frame `[0, 1]` is a nonempty connected diagram in
its unpadded frame.

**No consumer here:** a non-vacuity witness for the hypotheses of `FlagPair.eq_of_s_eq_connected`.
-/
theorem unpaddedConnected_one :
    (FlagPair.ofLists 1 [1] [0] listData_one).UnpaddedConnected := by
  have hx : (FlagPair.ofLists 1 [1] [0] listData_one).x ⟨0, by decide⟩ = 1 := by
    simpa using FlagPair.ofLists_x listData_one ⟨0, by decide⟩
  have hy : (FlagPair.ofLists 1 [1] [0] listData_one).y ⟨0, by decide⟩ = 0 := by
    simpa using FlagPair.ofLists_y listData_one ⟨0, by decide⟩
  have hi : ∀ i : Fin [1].length, i = ⟨0, by decide⟩ := fun i ↦
    Fin.ext (by have h : i.val < 1 := i.2; change i.val = 0; omega)
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i _
    rw [hi i]
    exact hy
  · intro i _
    rw [hi i]
    exact hx
  · intro i
    rw [hi i, hx, hy]
    decide
  · intro i j hij
    have := hi i
    simp only [this, hi j] at hij
    simp at hij

/-- Every hypothesis of `FlagPair.eq_of_s_eq_connected` is met at the smallest case, with the
single row `({1}, {0})` as both diagrams. -/
example : 1 = 1 ∧ 1 = 1 :=
  FlagPair.eq_of_s_eq_connected (FlagPair.ofLists 1 [1] [0] listData_one)
    (FlagPair.ofLists 1 [1] [0] listData_one) unpaddedConnected_one unpaddedConnected_one rfl

end SkewParityWord
