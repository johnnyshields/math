-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AdjugateCoeffs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AdjugateCoeffs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AdjugateCoeffs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedSpecialize
import SkewRibbonRecognition.Comparison.SplAdjDiff

/-!
# Every flag entry of the neutral adjugate is `κ` times two coframe coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
(`𝒜_V(j,k) = κ G_k C_{M-j}`): at letters `h` with a singular full Jacobi-Trudi matrix and an
invertible proper block, the absolute adjugate entry of a profile `P` at the flags `j ≤ M`,
`k ≤ M` is `κ [G]_k [C]_{M-j}` with `G = coframeOf`, `C = leftCoframeOf`, a missing flag giving
the coefficient `0`.

* `absAdjSpec_eq_coframes`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Matrix Polynomial

variable {L : Type*} [Field L] [CharZero L] {n : ℕ}

theorem zeta_nonneg (P : Profile n) (i : Fin (n + 1)) : 0 ≤ P.zeta i := by
  have := P.zeta_strictAnti.antitone (Fin.le_last i)
  rw [P.zeta_last] at this; exact this

theorem colPos_pos (P : Profile n) (j : Fin n) : 0 < colPos (betaDiagramOf P) j := by
  unfold colPos
  have : P.zeta (Fin.last n) < P.zeta j.castSucc :=
    P.zeta_strictAnti (Fin.castSucc_lt_last j)
  simp only [betaDiagramOf]
  omega

theorem colPos_eq (P : Profile n) (j : Fin n) :
    colPos (betaDiagramOf P) j = (P.zeta j.castSucc).toNat := by
  unfold colPos; simp [betaDiagramOf, P.zeta_last]

theorem colPos_inj (P : Profile n) {j j' : Fin n}
    (h : colPos (betaDiagramOf P) j = colPos (betaDiagramOf P) j') : j = j' := by
  rw [colPos_eq, colPos_eq] at h
  have h1 := zeta_nonneg P j.castSucc
  have h2 := zeta_nonneg P j'.castSucc
  have : P.zeta j.castSucc = P.zeta j'.castSucc := by omega
  exact Fin.castSucc_injective _ (P.zeta_strictAnti.injective this)

/-- The extended right coframe entry of a column. -/
noncomputable def Gext (h : ℕ → L) (P : Profile n) : Fin (n + 1) → L :=
  Fin.lastCases (1 : L) (fun j => coframeVecOf h (betaDiagramOf P) j)

theorem coeff_coframeOf_present (P : Profile n) (h : ℕ → L) (c : Fin (n + 1)) :
    (coframeOf h (betaDiagramOf P)).coeff (P.zeta c).toNat = Gext h P c := by
  classical
  refine Fin.lastCases ?_ (fun j => ?_) c
  · simp only [Gext, Fin.lastCases_last, P.zeta_last, Int.toNat_zero]
    unfold coframeOf
    rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.finset_sum_coeff,
      Finset.sum_eq_zero, add_zero]
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := colPos_pos P j; omega)]
  · simp only [Gext, Fin.lastCases_castSucc]
    have hk : 0 < (P.zeta j.castSucc).toNat := by rw [← colPos_eq]; exact colPos_pos P j
    rw [coeff_coframeOf_pos _ h hk, Finset.sum_eq_single j]
    · rw [if_pos (colPos_eq P j).symm]
    · intro j' _ hne
      rw [if_neg]
      intro heq
      exact hne (colPos_inj P ((colPos_eq P j).trans heq).symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem coeff_coframeOf_absent (P : Profile n) (h : ℕ → L) (k : ℕ)
    (hy : ¬ ∃ c : Fin (n + 1), P.zeta c = k) : (coframeOf h (betaDiagramOf P)).coeff k = 0 := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd ⟨Fin.last n, by simp [P.zeta_last, h0]⟩ hy
    · exact h0
  rw [coeff_coframeOf_pos _ h hk]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  intro heq
  exact hy ⟨j.castSucc, by rw [colPos_eq] at heq; have := zeta_nonneg P j.castSucc; omega⟩

theorem leftExp_pos (P : Profile n) (i : Fin n) : 0 < leftExp (betaDiagramOf P) i := by
  unfold leftExp
  have : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  simp only [betaDiagramOf]
  omega

theorem leftExp_eq (P : Profile n) (i : Fin n) :
    leftExp (betaDiagramOf P) i = (P.xi 0 - P.xi i.succ).toNat := rfl

/-- The extended left coframe entry of a row. -/
noncomputable def Cext (h : ℕ → L) (P : Profile n) : Fin (n + 1) → L :=
  Fin.cases (1 : L) (fun i => leftVecOf h (betaDiagramOf P) i)

theorem leftExp_inj (P : Profile n) {i i' : Fin n}
    (h : leftExp (betaDiagramOf P) i = leftExp (betaDiagramOf P) i') : i = i' := by
  rw [leftExp_eq, leftExp_eq] at h
  have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  have h2 : P.xi i'.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i')
  have : P.xi i.succ = P.xi i'.succ := by omega
  exact Fin.succ_injective _ (P.xi_strictAnti.injective this)

theorem coeff_leftCoframeOf_present (P : Profile n) (h : ℕ → L) (r : Fin (n + 1)) :
    (leftCoframeOf h (betaDiagramOf P)).coeff (P.xi 0 - P.xi r).toNat = Cext h P r := by
  classical
  refine Fin.cases ?_ (fun i => ?_) r
  · simp only [Cext, Fin.cases_zero, sub_self, Int.toNat_zero]
    rw [coeff_leftCoframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [if_neg (by have := leftExp_pos P i; omega)]
  · simp only [Cext, Fin.cases_succ]
    have hk : 0 < (P.xi 0 - P.xi i.succ).toNat := by rw [← leftExp_eq]; exact leftExp_pos P i
    rw [coeff_leftCoframeOf_pos _ h hk, Finset.sum_eq_single i]
    · rw [if_pos (leftExp_eq P i).symm]
    · intro i' _ hne
      rw [if_neg]
      intro heq
      exact hne (leftExp_inj P ((leftExp_eq P i).trans heq).symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem coeff_leftCoframeOf_absent (P : Profile n) (h : ℕ → L) (k : ℕ)
    (hr : ¬ ∃ r : Fin (n + 1), (P.xi 0 - P.xi r).toNat = k) :
    (leftCoframeOf h (betaDiagramOf P)).coeff k = 0 := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd ⟨0, by simp [h0]⟩ hr
    · exact h0
  rw [coeff_leftCoframeOf_pos _ h hk]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro heq
  exact hr ⟨i.succ, by rw [← leftExp_eq]; exact heq.symm⟩

/-- **Every flag entry of the neutral adjugate is `κ` times two coframe coefficients.** -/
theorem absAdjSpec_eq_coframes (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) (j k : ℤ)
    (hj0 : 0 ≤ j) (hjM : j ≤ P.xi 0) (hk0 : 0 ≤ k) :
    absAdjSpec h P j k = (fullMatrixOf h (betaDiagramOf P)).adjugate (Fin.last n) 0 *
      (coframeOf h (betaDiagramOf P)).coeff k.toNat *
      (leftCoframeOf h (betaDiagramOf P)).coeff (P.xi 0 - j).toNat := by
  classical
  unfold absAdjSpec
  by_cases hx : ∃ i, P.xi i = j
  · by_cases hy : ∃ l, P.zeta l = k
    · rw [dif_pos hx, dif_pos hy, adjugate_eq_coframes h (betaDiagramOf P) hT hdet]
      have hyc := hy.choose_spec
      have hxc := hx.choose_spec
      have e1 := coeff_coframeOf_present P h hy.choose
      have e2 := coeff_leftCoframeOf_present P h hx.choose
      rw [show k.toNat = (P.zeta hy.choose).toNat by rw [hyc]]
      rw [show (P.xi 0 - j).toNat = (P.xi 0 - P.xi hx.choose).toNat by rw [hxc]]
      rw [e1, e2]
      rfl
    · rw [dif_pos hx, dif_neg hy, coeff_coframeOf_absent P h k.toNat (by
        rintro ⟨c, hc⟩; exact hy ⟨c, by omega⟩)]
      simp
  · rw [dif_neg hx, coeff_leftCoframeOf_absent P h (P.xi 0 - j).toNat (by
      rintro ⟨r, hr⟩
      exact hx ⟨r, by have := P.xi_strictAnti.antitone (Fin.zero_le r); omega⟩)]
    simp

end SkewRibbonRecognition
