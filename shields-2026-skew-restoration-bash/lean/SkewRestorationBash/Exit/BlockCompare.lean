/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ForestBlocks
import SkewRestorationBash.Exit.SingleSamePrefix

/-!
# Two blocks above the same lower forest with the same response are the same block

Two forests with the same lower part and the same lowest column above it, whose lower coframes
agree at that column, have the same lowest block: the responses `Ψ_K(B)` of two positive heads
agree only if the heads are equal (positive-heads step of the head decoder), and a positive head
never has the response of a genuine unit.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response Bridge

section Congr

variable {m : ℕ}

/-- The connected completion depends only on the lists and the top label. -/
theorem forestBoard_congr {I C I' C' : Fin m → ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i)
    (hpos' : ∀ j, 0 < C' j) {c' : ℤ} (hc' : ∀ i, I' i < c') (hc0' : 0 < c')
    (hII : I = I') (hCC : C = C') (hcc : c = c') :
    forestBoard I C hI hC hle hpos hc hc0 = forestBoard I' C' hI' hC' hle' hpos' hc' hc0' := by
  subst hII hCC hcc
  rfl

end Congr

section SplitFacts

variable {p m b : ℕ} {I C : Fin (p + (m + (b + 1))) → ℤ}

theorem Split.kappa_eq (h : Split I C) :
    (rawMatrix hh (fun i : Fin m => rowSeq h.K i) (fun i : Fin m => colSeq h.K (i + 1))).det =
      (jtMatrix (lowerList I) (lowerList C)).det := by
  have e : rawMatrix hh (fun i : Fin m => rowSeq h.K i) (fun i : Fin m => colSeq h.K (i + 1)) =
      (jtMatrix (lowerList I) (lowerList C)).submatrix Fin.rev Fin.rev := by
    refine Matrix.ext fun i j => ?_
    simp only [rawMatrix, jtMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    have e1 := rowSeq_forestBoard_lt h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos i.isLt
    have e2 := colSeq_forestBoard_succ h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos j.isLt
    change hh (rowSeq (forestBoard _ _ _ _ _ _ _ _) i - colSeq (forestBoard _ _ _ _ _ _ _ _) (j + 1))
      = _
    rw [e1, e2]
  have h1 : ((jtMatrix (lowerList I) (lowerList C)).submatrix Fin.rev Fin.rev).det =
      (jtMatrix (lowerList I) (lowerList C)).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm _
  rw [e, h1]

/-- The coefficient, for any board equal to the completion. -/
theorem Split.coeff' (h : Split I C) (K₂ : BetaDiagram (m + 1)) (hK₂ : K₂ = h.K)
    (hK₂n : IsNorm K₂) :
    (srcR I C).coeff (blockStart C).toNat =
      -((-1) ^ m * iota (splice h.B K₂ h.B_norm hK₂n).schur /
        (iota (jtMatrix (lowerList I) (lowerList C)).det * iota h.B.schur)) := by
  subst hK₂
  rw [h.coeff, h.kappa_eq]

end SplitFacts

section Compare

/-- Equal responses `Ψ_K(B)` of two positive connected heads in the same context give equal
heads. -/
theorem head_eq_of_response {k b b' : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1))
    (B' : BetaDiagram (b' + 1)) (hK : IsNorm K) (hB : IsNorm B) (hB' : IsNorm B')
    (hKc : K.Connected) (hBc : B.Connected) (hB'c : B'.Connected) {y : Lambda} (hy : y ≠ 0)
    (h : -((-1) ^ k * iota (splice B K hB hK).schur / (iota y * iota B.schur)) =
      -((-1) ^ k * iota (splice B' K hB' hK).schur / (iota y * iota B'.schur))) :
    b = b' ∧ HEq B B' := by
  have hι : Function.Injective (iota : Lambda → LamK) := IsFractionRing.injective Lambda LamK
  have hy' : iota y ≠ 0 := (map_ne_zero_iff _ hι).mpr hy
  have hz : iota B.schur ≠ 0 := (map_ne_zero_iff _ hι).mpr (BetaDiagram.schur_ne_zero B)
  have hz' : iota B'.schur ≠ 0 := (map_ne_zero_iff _ hι).mpr (BetaDiagram.schur_ne_zero B')
  have hsg : ((-1 : LamK) ^ k) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h1 := neg_injective h
  rw [div_eq_div_iff (mul_ne_zero hy' hz) (mul_ne_zero hy' hz')] at h1
  have h2 : iota (splice B K hB hK).schur * iota B'.schur =
      iota (splice B' K hB' hK).schur * iota B.schur := by
    apply mul_left_cancel₀ (mul_ne_zero hsg hy')
    linear_combination h1
  have h3 : (splice B K hB hK).schur * B'.schur = (splice B' K hB' hK).schur * B.schur := by
    apply hι
    rw [map_mul, map_mul]
    exact h2
  exact SamePrefix.head_decoder_pos K B B' hK hB hB' hKc hBc hB'c (by linear_combination (-1 : Lambda) * h3)

variable {p p' m b b' : ℕ} {I C : Fin (p + (m + (b + 1))) → ℤ} {I' C' : Fin (p' + (m + (b' + 1))) → ℤ}

/-- **Two positive blocks above the same lower forest with the same coefficient are equal.** -/
theorem block_eq_pos (h : Split I C) (h' : Split I' C') (hlI : lowerList I = lowerList I')
    (hlC : lowerList C = lowerList C') (hc : blockStart C = blockStart C')
    (hcoef : (srcR I C).coeff (blockStart C).toNat = (srcR I' C').coeff (blockStart C').toNat) :
    b = b' ∧ ∀ (j : ℕ) (hj : j < b + 1) (hj' : j < b' + 1),
      I ⟨p + j, by omega⟩ = I' ⟨p' + j, by omega⟩ ∧ C ⟨p + j, by omega⟩ = C' ⟨p' + j, by omega⟩ := by
  have hKK : h'.K = h.K := forestBoard_congr h'.lower_anti_I h'.lower_anti_C h'.lower_le
    h'.lower_pos h'.lower_lt_start h'.start_pos h.lower_anti_I h.lower_anti_C h.lower_le
    h.lower_pos h.lower_lt_start h.start_pos hlI.symm hlC.symm hc.symm
  have e1 := h.coeff' h.K rfl h.K_norm
  have e2 := h'.coeff' h.K hKK.symm h.K_norm
  rw [e1, e2, ← hlI, ← hlC] at hcoef
  have hy : (jtMatrix (lowerList I) (lowerList C)).det ≠ 0 :=
    jt_det_ne_zero h.lower_anti_I h.lower_anti_C h.lower_le
  obtain ⟨hbb, hHE⟩ := head_eq_of_response h.K h.B h'.B h.K_norm h.B_norm h'.B_norm h.K_connected
    h.B_connected h'.B_connected hy hcoef
  subst hbb
  have hBB := eq_of_heq hHE
  refine ⟨rfl, fun j hj hj' => ?_⟩
  have hr := congrFun (congrArg BetaDiagram.row hBB) ⟨j, hj⟩
  have hcl := congrFun (congrArg BetaDiagram.col hBB) ⟨j, hj⟩
  change blockList I ⟨j, hj⟩ - blockStart C = blockList I' ⟨j, hj⟩ - blockStart C' at hr
  change blockList C ⟨j, hj⟩ - blockStart C = blockList C' ⟨j, hj⟩ - blockStart C' at hcl
  refine ⟨?_, ?_⟩
  · simp only [blockList] at hr
    omega
  · simp only [blockList] at hcl
    omega


variable {p'' : ℕ} {I'' C'' : Fin (p'' + (m + (0 + 1))) → ℤ}

/-- **A positive block and a genuine unit above the same lower forest have different
coefficients.** -/
theorem block_unit_ne_pos (h : Split I C) (h' : USplit I'' C'') (hlI : lowerList I = lowerList I'')
    (hlC : lowerList C = lowerList C'') (hc : blockStart C = blockStart C'')
    (hcoef : (srcR I C).coeff (blockStart C).toNat =
      (srcR I'' C'').coeff (blockStart C'').toNat) : False := by
  have hι : Function.Injective (iota : Lambda → LamK) := IsFractionRing.injective Lambda LamK
  have e1 := h.coeff' h.K rfl h.K_norm
  have e2 := h'.coeff
  rw [e1, e2, ← hlI, ← hlC, ← hc] at hcoef
  have hy : (jtMatrix (lowerList I) (lowerList C)).det ≠ 0 :=
    jt_det_ne_zero h.lower_anti_I h.lower_anti_C h.lower_le
  have hy' : iota (jtMatrix (lowerList I) (lowerList C)).det ≠ 0 := (map_ne_zero_iff _ hι).mpr hy
  have hz : iota h.B.schur ≠ 0 := (map_ne_zero_iff _ hι).mpr (BetaDiagram.schur_ne_zero h.B)
  have hsg : ((-1 : LamK) ^ m) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hχ := forestBoard_chi h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
    h.lower_lt_start h.start_pos
  have hA := neg_injective hcoef
  rw [div_eq_iff (mul_ne_zero hy' hz)] at hA
  have hmap : iota ((-1 : Lambda) ^ m * (jtMatrix (lowerList I) (lowerList C)).det) =
      (-1) ^ m * iota (jtMatrix (lowerList I) (lowerList C)).det := by
    rw [map_mul, map_pow, map_neg, map_one]
  rw [hmap] at hχ
  have hsq : ((-1 : LamK) ^ m) * ((-1) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hmain : iota (splice h.B h.K h.B_norm h.K_norm).schur = iota (h.K.schur * h.B.schur) := by
    rw [map_mul]
    change _ = iota (forestBoard _ _ _ _ _ _ _ _).schur * _
    rw [← hχ]
    linear_combination ((-1 : LamK) ^ m) * hA -
      iota (splice h.B h.K h.B_norm h.K_norm).schur * hsq
  exact splice_ne_mul h.B h.K h.B_norm h.K_norm h.B_connected h.K_connected (hι hmain)

end Compare

end SkewRestorationBash
