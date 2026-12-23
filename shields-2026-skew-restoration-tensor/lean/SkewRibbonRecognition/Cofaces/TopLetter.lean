-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TopLetter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TopLetter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TopLetter.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyInj
import SkewGluing.Irreducibility
import SkewRibbonRecognition.Comparison.ActualSupport

/-!
# The top letter of a connected function

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`, "the largest connected
numerator cannot divide a mark factor of ceiling at most `v`": the Jacobi--Trudi determinant of a
profile of span `N` is linear in the letter `h_N`, which occurs only in the corner entry, with
coefficient the nonzero minor of the remaining lists.  So a connected function of span `N` is not
free of `h_N`, and does not divide a nonzero element of the subalgebra of the letters below `N`.

* `topShift_schur_sub`: the shift `h_N ↦ h_N + 1` changes the determinant by `±` that minor.
* `not_dvd_lowLetters`: a connected function of span `> v` does not divide a nonzero element of
  `lowLetters v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing MvPolynomial Matrix

/-- The shift `h_N ↦ h_N + 1` of the letter ring. -/
noncomputable def topShift (N : ℕ+) : Lambda →ₐ[ℚ] Lambda :=
  aeval fun k => if k = N then X k + 1 else X k

theorem topShift_X (N : ℕ+) (k : ℕ+) : topShift N (X k) = if k = N then X k + 1 else X k := by
  simp [topShift]

theorem topShift_hh (N : ℕ+) {m : ℤ} (hm : m ≠ ((N : ℕ) : ℤ)) : topShift N (hh m) = hh m := by
  unfold hh
  by_cases h0 : m < 0
  · simp [h0]
  · rw [if_neg h0]
    unfold hPos
    by_cases hp : 0 < m.toNat
    · rw [dif_pos hp]
      refine (topShift_X N ⟨m.toNat, hp⟩).trans (if_neg ?_)
      intro h
      apply hm
      have := congrArg (fun x : ℕ+ => (x : ℕ)) h
      simp only [PNat.mk_coe] at this
      omega
    · rw [dif_neg hp]; simp

theorem topShift_hh_top (N : ℕ+) : topShift N (hh ((N : ℕ) : ℤ)) = hh ((N : ℕ) : ℤ) + 1 := by
  unfold hh
  rw [if_neg (by omega)]
  unfold hPos
  have h1 : (((N : ℕ) : ℤ)).toNat = (N : ℕ) := by simp
  rw [h1, dif_pos N.pos]
  have hN : (⟨(N : ℕ), N.pos⟩ : ℕ+) = N := rfl
  rw [hN]
  rw [topShift_X, if_pos rfl]

theorem topShift_of_notMem_vars (N : ℕ+) {p : Lambda} (hp : N ∉ p.vars) : topShift N p = p := by
  have h : topShift N p = aeval (fun k : ℕ+ => (X k : Lambda)) p := by
    unfold topShift
    refine eval₂Hom_congr' rfl (fun i hi => ?_) rfl
    have hne : i ≠ N := fun h => hp (h ▸ hi)
    simp [hne]
  rw [h]
  simp

theorem schur_entry_lt {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) (hi : i ≠ 0) :
    P.xi i - P.zeta j < P.xi 0 := by
  have h1 : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
  have h2 : 0 ≤ P.zeta j := by
    have := P.zeta_strictAnti.antitone (Fin.le_last j)
    rw [P.zeta_last] at this; exact this
  omega

theorem topShift_schur_sub {n : ℕ} (P : Profile n) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    topShift N P.schur - P.schur =
      (-1) ^ n * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  classical
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i j => hh (P.xi i - P.zeta j) with hA
  have hs : P.schur = A.det := rfl
  have hexp := Matrix.det_succ_row_zero A
  have hminor : ∀ j : Fin (n + 1),
      topShift N (A.submatrix Fin.succ j.succAbove).det = (A.submatrix Fin.succ j.succAbove).det := by
    intro j
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hA, Matrix.of_apply]
    refine topShift_hh N ?_
    have := schur_entry_lt P a.succ (j.succAbove b) (Fin.succ_ne_zero a)
    omega
  have hrow : ∀ j : Fin (n + 1), j ≠ Fin.last n → topShift N (A 0 j) = A 0 j := by
    intro j hj
    simp only [hA, Matrix.of_apply]
    refine topShift_hh N ?_
    intro h
    apply hj
    have hz : P.zeta j = 0 := by omega
    exact P.zeta_strictAnti.injective (hz.trans P.zeta_last.symm)
  have hlast : topShift N (A 0 (Fin.last n)) = A 0 (Fin.last n) + 1 := by
    simp only [hA, Matrix.of_apply, P.zeta_last, sub_zero]
    rw [← hN]
    exact topShift_hh_top N
  rw [hs, hexp, map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, hminor]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [hlast]
    have : (A.submatrix Fin.succ (Fin.last n).succAbove) =
        Matrix.of fun a b => hh ((P.xi ∘ Fin.succ) a - (P.zeta ∘ Fin.castSucc) b) := by
      ext a b; simp [hA, Fin.succAbove_last]
    rw [this]
    simp only [jtMatrix]
    simp [Fin.val_last]
    ring
  · intro j _ hj
    rw [hrow j hj]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem topShift_schur_ne {n : ℕ} (P : Profile n) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    topShift N P.schur ≠ P.schur := by
  intro h
  have h1 := topShift_schur_sub P N hN
  rw [h, sub_self] at h1
  have hne : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 :=
    det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
      (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
      (fun j => by simpa using P.zeta_le_xi_succ j)
  have h2 : ((-1 : Lambda) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero h2 hne h1.symm

theorem lowLetters_le_supported (v : ℕ) :
    lowLetters v ≤ supported ℚ {k : ℕ+ | (k : ℕ) ≤ v} := by
  unfold lowLetters
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  have hk : 0 < ((k : ℕ) + 1) := Nat.succ_pos _
  have e : hh (((k : ℕ) + 1 : ℕ) : ℤ) = X (⟨(k : ℕ) + 1, hk⟩ : ℕ+) := by
    unfold hh
    rw [if_neg (by omega)]
    unfold hPos
    have h1 : ((((k : ℕ) + 1 : ℕ) : ℤ)).toNat = (k : ℕ) + 1 := by simp
    rw [h1, dif_pos hk]
    rfl
  change hh (((k : ℕ) + 1 : ℕ) : ℤ) ∈ _
  rw [e]
  exact X_mem_supported.mpr (by
    change ((k : ℕ) + 1) ≤ v
    exact k.2)

/-- **A connected function of span `> v` does not divide a nonzero element of `lowLetters v`.** -/
theorem not_dvd_lowLetters {S : Diagram} (hS : IsConnectedSkew S) {v : ℕ} (hv : v < span S)
    {m : Lambda} (hm0 : m ≠ 0) (hm : m ∈ lowLetters v) : ¬ cellSchur S ∣ m := by
  rintro ⟨q, hq⟩
  have hspan := SkewRibbonRecognition.Comparison.span_eq_xi_zero hS
  have hNpos : 0 < span S := by omega
  set N : ℕ+ := ⟨span S, hNpos⟩ with hNdef
  have hN : ((N : ℕ) : ℤ) = (cellProfile S).2.xi 0 := hspan
  have hNm : N ∉ m.vars := by
    intro h
    have := (mem_supported.mp (lowLetters_le_supported v hm)) h
    change (N : ℕ) ≤ v at this
    have h2 : (N : ℕ) = span S := rfl
    omega
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hm0 hq
  have hs0 : cellSchur S ≠ 0 := by rintro h; rw [h, zero_mul] at hq; exact hm0 hq
  have h1 := degreeOf_mul_eq (n := N) hs0 hq0
  rw [← hq] at h1
  have h2 : m.degreeOf N = 0 := by
    by_contra h; exact hNm (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have h3 : (cellSchur S).degreeOf N = 0 := by omega
  have h4 : N ∉ (cellSchur S).vars := fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) h3
  have h5 := topShift_of_notMem_vars N h4
  rw [cellSchur_of_isConnectedSkew hS] at h5
  exact topShift_schur_ne _ N hN h5

end SkewRibbonRecognition
