/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Schur.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import Shields.Combinatorics.Young.LGVTableau
import Shields.Combinatorics.Young.SkewSchurPolynomial
import SkewParityWord.Basic
import SkewParityWord.Degree
import SkewParityWord.Example.OfLists
import SkewParityWord.Schur.RowsDiagram
import SkewParityWord.Schur.CompleteHomOnes

/-!
# `s_{X,Y}` is the skew Schur function, and its positivity on an alphabet of ones

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), the paragraph
identifying `s_{X,Y}` with the ordinary skew Schur function by Jacobi–Trudi, and the positivity
used in the proof of `thm:parity` (`sec:equivalence`): both skew Schur functions are positive on
a sufficiently large alphabet of ones.

A flag pair gives the outer partition `λ_i = x_{r+1-i} + i - 1` and the inner partition
`μ_i = y_{r+1-i} + i - 1` (`FlagPair.outer`, `FlagPair.inner`), with `μ ⊆ λ`.  At any numeric
alphabet `β` in `b` variables (`alphabetEval`), `s_{X,Y}` becomes the Jacobi–Trudi determinant of
`λ` and `μ`, which `Shields.jacobiTrudiDet_eq_skewSchur` identifies with `Shields.skewSchur`
(`FlagPair.alphabetEval_s_eq_skewSchur`).  Every column of `λ / μ` has height at most `r`, so by
`Shields.skewSchur_pos` the value at the alphabet of `m ≥ r` ones is positive
(`FlagPair.onesEval_s_pos`); `onesEval m` is that alphabet because `h_d(1^m) = C(m + d - 1, d)`
(`completeHom_ones`).

Sorry-free.
-/

namespace SkewParityWord

open Shields

variable {N r : ℕ}

/-! ## The partitions of a flag pair -/

theorem FlagPair.outer_antitone (F : FlagPair N r) :
    Antitone fun u : Fin r ↦ F.x u.rev + u := by
  intro u v huv
  have := strictMono_add_le_fin F.strictMono_x (show v.rev ≤ u.rev from Fin.rev_le_rev.mpr huv)
  simp only [Fin.val_rev] at this ⊢
  omega

theorem FlagPair.inner_antitone (F : FlagPair N r) :
    Antitone fun u : Fin r ↦ F.y u.rev + u := by
  intro u v huv
  have := strictMono_add_le_fin F.strictMono_y (show v.rev ≤ u.rev from Fin.rev_le_rev.mpr huv)
  simp only [Fin.val_rev] at this ⊢
  omega

/-- The outer partition `λ_i = x_{r+1-i} + i - 1`. -/
noncomputable def FlagPair.outer (F : FlagPair N r) : YoungDiagram :=
  rowsDiagram _ F.outer_antitone

/-- The inner partition `μ_i = y_{r+1-i} + i - 1`. -/
noncomputable def FlagPair.inner (F : FlagPair N r) : YoungDiagram :=
  rowsDiagram _ F.inner_antitone

theorem FlagPair.rowLen_outer (F : FlagPair N r) (u : Fin r) :
    F.outer.rowLen u = F.x u.rev + u :=
  rowLen_rowsDiagram u

theorem FlagPair.rowLen_inner (F : FlagPair N r) (u : Fin r) :
    F.inner.rowLen u = F.y u.rev + u :=
  rowLen_rowsDiagram u

theorem FlagPair.rowLen_outer_of_le (F : FlagPair N r) {u : ℕ} (hu : r ≤ u) :
    F.outer.rowLen u = 0 :=
  rowLen_rowsDiagram_of_le hu

/-- The inner partition is contained in the outer one. -/
theorem FlagPair.inner_le_outer (F : FlagPair N r) : F.inner ≤ F.outer :=
  rowsDiagram_le fun u ↦ by
    have : F.y u.rev ≤ F.x u.rev := F.weak u.rev
    omega

/-! ## The bridge to the skew Schur function -/

section Bridge

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The specialization of `Lam` at a numeric alphabet: `h_d ↦ h_d(β_0, …, β_{b-1})`. -/
noncomputable def alphabetEval (b : ℕ) (β : ℕ → R) : Lam →ₐ[ℚ] R :=
  MvPolynomial.aeval fun d ↦ completeHom b d β

theorem alphabetEval_hh (b : ℕ) (β : ℕ → R) (g : ℤ) :
    alphabetEval b β (hh g) = if g < 0 then 0 else completeHom b g.toNat β := by
  unfold hh alphabetEval
  by_cases h1 : g < 0
  · simp [h1]
  · by_cases h2 : g = 0
    · simp [h2, completeHom_zero]
    · simp [h1, h2]

/-- `s_{X,Y}` specialized at an alphabet is the Jacobi–Trudi determinant of its two partitions. -/
theorem FlagPair.alphabetEval_s (F : FlagPair N r) (b : ℕ) (β : ℕ → R) :
    alphabetEval b β F.s = jacobiTrudiDet (fun k ↦ completeHom b k β) F.outer F.inner r := by
  rw [F.s_eq, (alphabetEval b β).map_det]
  unfold jacobiTrudiDet
  have hrev : (Matrix.of fun u v : Fin r ↦ jtCoeff (fun k ↦ completeHom b k β)
      (F.outer.rowLen u + v) (F.inner.rowLen v + u)) =
      ((alphabetEval b β).mapMatrix
        (Matrix.of fun i j : Fin r ↦ hh ((F.x i : ℤ) - F.y j))).submatrix Fin.rev Fin.rev := by
    ext u v
    simp only [Matrix.of_apply, Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      alphabetEval_hh, jtCoeff, F.rowLen_outer, F.rowLen_inner]
    split_ifs with h1 h2 h2 <;> first | omega | rfl | (congr 1; omega)
  rw [hrev]
  exact (Matrix.det_submatrix_equiv_self (R := R) (Fin.revPerm : Fin r ≃ Fin r) _).symm


/-- **`s_{X,Y}` is the ordinary skew Schur function.**  Specialized at any numeric alphabet, the
determinant `det (h_{x_i - y_j})` is the skew Schur function of the outer and inner partitions. -/
theorem FlagPair.alphabetEval_s_eq_skewSchur (F : FlagPair N r) (b : ℕ) (β : ℕ → R) :
    alphabetEval b β F.s = skewSchur F.outer F.inner b β := by
  rw [F.alphabetEval_s]
  exact jacobiTrudiDet_eq_skewSchur β F.outer F.inner F.inner_le_outer fun _ hi ↦
    F.rowLen_outer_of_le hi

end Bridge

/-! ## Positivity on an alphabet of ones -/

/-- The specialization of `Lam` to the alphabet of `m` ones: `h_d ↦ h_d(1^m) = C(m + d - 1, d)`. -/
noncomputable def onesEval (m : ℕ) : Lam →+* ℚ :=
  MvPolynomial.eval₂Hom (RingHom.id ℚ) fun d ↦ ((m + d - 1).choose d : ℚ)

/-- `onesEval m` is the specialization at the alphabet `(1, …, 1)` of length `m`. -/
theorem onesEval_eq_alphabetEval (m : ℕ) :
    onesEval m = (alphabetEval m (fun _ ↦ (1 : ℚ))).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun q ↦ ?_) (fun d ↦ ?_)
  · simp [onesEval, alphabetEval]
  · simp [onesEval, alphabetEval, completeHom_ones]

/-- A ring homomorphism commutes with `skewSchur`. -/
theorem map_skewSchur {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (lam mu : YoungDiagram) (n : ℕ) (x : ℕ → A) :
    f (skewSchur lam mu n x) = skewSchur lam mu n (fun i ↦ f (x i)) := by
  simp [skewSchur, map_sum, map_prod]

/-- Every column of `λ / μ` has height at most `r`. -/
theorem FlagPair.skewColLen_le (F : FlagPair N r) (j : ℕ) : skewColLen F.outer F.inner j ≤ r := by
  unfold skewColLen
  have : F.outer.colLen j ≤ r := by
    by_contra h
    have hmem : (r, j) ∈ F.outer := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [F.rowLen_outer_of_le le_rfl] at this
    omega
  omega

/-- `s_{X,Y}` is strictly positive on an alphabet of `m ≥ r` ones.

**Differs from the paper's route.**  The paper obtains positivity from the tableau expansion by
filling each row with its row number.  Here positivity is read from `Shields.skewSchur_pos`, whose
witness is the tableau `skewHighestWeight` with entry `i - μ.colLen j` at the cell `(i, j)`; the
filling by row number, also semistandard, is not constructed. -/
theorem FlagPair.onesEval_s_pos (F : FlagPair N r) {m : ℕ} (hm : r ≤ m) :
    0 < onesEval m F.s := by
  have h1 : onesEval m F.s = skewSchur F.outer F.inner m (fun _ ↦ (1 : ℚ)) := by
    rw [onesEval_eq_alphabetEval]
    exact F.alphabetEval_s_eq_skewSchur m _
  rw [h1]
  have h2 : 0 < (Rat.castHom ℝ) (skewSchur F.outer F.inner m (fun _ ↦ (1 : ℚ))) := by
    rw [map_skewSchur]
    exact skewSchur_pos (fun _ _ ↦ by simp) fun j ↦ (F.skewColLen_le j).trans hm
  have h3 : (0 : ℝ) < ((skewSchur F.outer F.inner m (fun _ ↦ (1 : ℚ)) : ℚ) : ℝ) := h2
  exact_mod_cast h3

/-! ## Non-vacuity -/

/-- Smallest instance of `FlagPair.onesEval_s_pos`: the single row `({1}, {0})`, `r = m = 1`.

**No consumer here:** a non-vacuity witness for the hypothesis of `FlagPair.onesEval_s_pos`. -/
theorem onesEval_s_pos_one : 0 < onesEval 1 (FlagPair.ofLists 1 [1] [0] listData_one).s :=
  FlagPair.onesEval_s_pos _ le_rfl

end SkewParityWord
