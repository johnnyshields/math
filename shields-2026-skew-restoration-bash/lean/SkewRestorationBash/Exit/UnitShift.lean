/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailEndpoints
import SkewRestorationBash.Exit.SingleSpliceProfile
import SkewRestorationBash.Exit.SingleFaithfulBridge
import SkewRestorationBash.Exit.SingleEndGradient

/-!
# A unit on top of a weak forest

A genuine unit at the top label `x` of a weak proper forest `(I, C)` contributes the creation
column `u₀ = χ_{(I,C)}(x)`, the bordered Schur complement of the forest at its new top, and does
not change the other solves: `srcR (x ∷ I) (x ∷ C) = srcR I C - χ z^x`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

section Unit

variable {n : ℕ} {I C : Fin n → ℤ}

theorem strictAnti_cons {x : ℤ} {f : Fin n → ℤ} (hf : StrictAnti f) (hx : ∀ i, f i < x) :
    StrictAnti (Fin.cons (α := fun _ => ℤ) x f) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b => simpa using hx b
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b => simpa using hf (Fin.succ_lt_succ_iff.mp hab)

/-- The solve of a forest with a unit on top: the unit's creation entry is the bordered Schur
complement of the rest at the new top label. -/
theorem srcU_cons_unit (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    {x : ℤ} (hx : ∀ i, I i < x) :
    srcU (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C) =
      Fin.cons (srcF I C x) (srcU I C) := by
  have hI' : StrictAnti (Fin.cons (α := fun _ => ℤ) x I) := strictAnti_cons hI hx
  have hC' : StrictAnti (Fin.cons (α := fun _ => ℤ) x C) :=
    strictAnti_cons hC fun i => lt_of_le_of_lt (hle i) (hx i)
  have hle' : ∀ i, (Fin.cons (α := fun _ => ℤ) x C : Fin (n + 1) → ℤ) i ≤
      (Fin.cons (α := fun _ => ℤ) x I : Fin (n + 1) → ℤ) i := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa using hle i
  have hκ := jt_det_ne_zero hI' hC' hle'
  have hM := srcMat_unit _ _ hκ
  have hκ0 := jt_det_ne_zero hI hC hle
  have hM0 := srcMat_unit I C hκ0
  have hAu0 : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM0, Matrix.one_mulVec]
  have hsol : srcMat (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C) *ᵥ
      Fin.cons (srcF I C x) (srcU I C) =
      srcB (Fin.cons (α := fun _ => ℤ) x I) := by
    funext i
    induction i using Fin.cases with
    | zero =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        srcMat, jtMatrix, Matrix.map_apply, Matrix.of_apply, srcB, sub_self, hh_zero, map_one,
        one_mul]
      unfold srcF
      have : srcW C x ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ srcB I) = ∑ j, iota (hh (x - C j)) * srcU I C j := by
        simp [dotProduct, srcW, srcU]
      rw [this]
      ring
    | succ i =>
      have hz : iota (hh (I i - x)) = 0 := by
        rw [hh_of_neg (by have := hx i; omega), map_zero]
      have h1 := congrFun hAu0 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        srcMat, jtMatrix, Matrix.map_apply, Matrix.of_apply, srcB] at h1 ⊢
      rw [hz, zero_mul, zero_add]
      exact h1
  have hinv : srcU (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C) =
      (srcMat (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C))⁻¹ *ᵥ
        srcB (Fin.cons (α := fun _ => ℤ) x I) := rfl
  rw [hinv, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

/-- **A unit on top changes the lower coframe by `-χ z^x`.** -/
theorem srcR_cons_unit (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {x : ℤ} (hx : ∀ i, I i < x) :
    srcR (Fin.cons (α := fun _ => ℤ) x I) (Fin.cons (α := fun _ => ℤ) x C) =
      srcR I C - Polynomial.C (srcF I C x) * Polynomial.X ^ x.toNat := by
  unfold srcR
  rw [srcU_cons_unit hI hC hle hx, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring


/-- The bordered board of a weak forest: a new top row `c` above the rows, and the new column
`0` below the columns. -/
noncomputable def forestBoard (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    SkewCofactorIndependence.BetaDiagram (n + 1) where
  row i := if h : i.val = 0 then c else I ⟨i.val - 1, by omega⟩
  col i := if h : i.val < n then C ⟨i.val, h⟩ else 0
  row_strictAnti := by
    intro a b hab
    have hab' : a.val < b.val := hab
    simp only
    by_cases ha : a.val = 0
    · rw [dif_pos ha, dif_neg (by omega)]
      exact hc _
    · rw [dif_neg ha, dif_neg (by omega)]
      exact hI (show (⟨a.val - 1, by omega⟩ : Fin n) < ⟨b.val - 1, by omega⟩ from by
        simp only [Fin.mk_lt_mk]; omega)
  col_strictAnti := by
    intro a b hab
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    simp only
    by_cases hbn : b.val < n
    · rw [dif_pos hbn, dif_pos (by omega)]
      exact hC (show (⟨a.val, by omega⟩ : Fin n) < ⟨b.val, hbn⟩ from by
        simp only [Fin.mk_lt_mk]; omega)
    · rw [dif_neg hbn, dif_pos (by omega)]
      exact hpos _
  row_nonempty := by
    intro i
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]
      by_cases hn : i.val < n
      · rw [dif_pos hn]
        exact lt_of_le_of_lt (hle _) (lt_of_le_of_lt
          (show I ⟨i.val, hn⟩ ≤ I ⟨0, by omega⟩ from
            hI.antitone (by simp only [Fin.mk_le_mk]; omega)) (hc _))
      · rw [dif_neg hn]
        exact hc0
    · rw [dif_neg h0]
      by_cases hn : i.val < n
      · rw [dif_pos hn]
        have h1 := hC (show (⟨i.val - 1, by omega⟩ : Fin n) < ⟨i.val, hn⟩ from by
          simp only [Fin.mk_lt_mk]; omega)
        have h2 := hle ⟨i.val - 1, by omega⟩
        omega
      · rw [dif_neg hn]
        have h2 := hle ⟨i.val - 1, by omega⟩
        have h3 := hpos ⟨i.val - 1, by omega⟩
        omega

/-- **A weak forest with a new top row is the proper lists of a profile.**  Its top is `c`, its
proper rows are the rows and its proper columns are the columns. -/
theorem exists_profile_forest (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    ∃ P : Profile n, P.xi 0 = c ∧ wholeProperRowFlags P = I ∧ wholeProperColFlags P = C := by
  set U := forestBoard I C hI hC hle hpos hc hc0 with hU
  have hconn : U.Connected := by
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change (if h : i.val < n then C ⟨i.val, h⟩ else 0) ≤
      (if h : (i.val + 1) = 0 then c else I ⟨i.val + 1 - 1, by omega⟩)
    rw [dif_pos (by omega), dif_neg (by omega)]
    exact hle _
  have hlast : U.col (Fin.last n) = 0 := by
    change (if h : (Fin.last n).val < n then C ⟨(Fin.last n).val, h⟩ else 0) = 0
    rw [dif_neg (by simp)]
  obtain ⟨P, hx, hz⟩ := exists_profile_of_beta U hconn hlast
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hx]
    change (if h : (0 : Fin (n + 1)).val = 0 then c else I ⟨(0 : Fin (n + 1)).val - 1, by omega⟩) = c
    simp
  · funext i
    change P.xi i.succ = I i
    rw [hx]
    change (if h : (i.succ).val = 0 then c else I ⟨(i.succ).val - 1, by omega⟩) = I i
    rw [dif_neg (by simp)]
    simp
  · funext i
    change P.zeta i.castSucc = C i
    rw [hz]
    change (if h : (i.castSucc).val < n then C ⟨(i.castSucc).val, h⟩ else 0) = C i
    rw [dif_pos (by simp)]
    simp


open MvPolynomial in
/-- **The bordered Schur complement of a weak forest is a ratio of an irreducible whole to the
forest's determinant.**  With a new top label `c`, `χ_{(I,C)}(c) · (-1)^n κ = s_K` where `K` is the
connected completion of the forest at span `c`, `s_K` is irreducible, has positive degree in the
top raw `h_c`, while `κ` has none. -/
theorem forest_chi (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    ∃ (s : Lambda) (N : ℕ+), Irreducible s ∧ ((N : ℕ) : ℤ) = c ∧ 1 ≤ s.degreeOf N ∧
      (jtMatrix I C).det.degreeOf N = 0 ∧
      srcF I C c * iota ((-1) ^ n * (jtMatrix I C).det) = iota s := by
  obtain ⟨P, hx, hI', hC'⟩ := exists_profile_forest hI hC hle hpos hc hc0
  obtain ⟨N, hN⟩ : ∃ N : ℕ+, ((N : ℕ) : ℤ) = P.xi 0 := Bridge.exists_top_index P
  have hNc : ((N : ℕ) : ℤ) = c := hN.trans hx
  have hκ := jt_det_ne_zero hI hC hle
  have htop : pderiv N P.schur = (-1) ^ n *
      (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det :=
    SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
  rw [hI', hC'] at htop
  have hne : (-1 : Lambda) ^ n * (jtMatrix I C).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ
  have hdiv := profile_monic_whole_eq_div P N hN
  have hmw : profileMonicWhole P = srcF I C c := by
    unfold profileMonicWhole
    rw [hI', hC', hx]
  rw [hmw, htop] at hdiv
  have hirr : Irreducible P.schur := by
    rw [← Bridge.profileBetaDiagram_schur']
    exact SkewCofactorIndependence.BetaDiagram.schur_irreducible _
      (Bridge.profileBetaDiagram_connected P)
  refine ⟨P.schur, N, hirr, hNc, ?_, ?_, ?_⟩
  · exact Faithful.one_le_degreeOf_of_pderiv_ne_zero N (by rw [htop]; exact hne)
  · have hv := Bridge.kappa_vars_profile P
    rw [hI', hC'] at hv
    refine Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => ?_
    have hxt : (P.xi 0).toNat = (N : ℕ) := by omega
    rw [hxt] at hv
    exact Hprod.notMem_rawsBelow N (N : ℕ) le_rfl (hv hm)
  · rw [hdiv]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hne)

end Unit



end SkewRestorationBash
