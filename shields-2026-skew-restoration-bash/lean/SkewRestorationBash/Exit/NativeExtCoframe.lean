/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtProfile
import SkewRestorationBash.Exit.NativeFlagProfileMem

/-!
# The forward coframe of an exterior profile is its weak coframe

For the profile `P` of an exterior (`extProfile`), the forward coframe `profileForwardCoframe P` is a
weak coframe of the exterior in the sense of `IsWeakCoframe` over the field `LamK`, with the raws
`iotaLetters`: it is `1` at `0`, vanishes off the columns, and satisfies the row equation at every
row.  Hence every weak coframe of the exterior (below `k p`) equals it, because the proper matrix
of the profile is invertible.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand Matrix

theorem coeff_srcR {n : ℕ} (I C : Fin n → ℤ) (c : ℕ) :
    (srcR I C).coeff c = (if c = 0 then 1 else 0) -
      ∑ j : Fin n, if (C j).toNat = c then srcU I C j else 0 := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one]
  have : ∀ j : Fin n, (Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat).coeff c =
      if (C j).toNat = c then srcU I C j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : (C j).toNat = c
    · simp [h]
    · rw [if_neg (Ne.symm h), if_neg h]
  simp only [this]

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}



theorem iotaLetters_eq (a : ℤ) (ha : 0 ≤ a) : iota (hh a) = iotaLetters a.toNat := by
  unfold iotaLetters
  rw [Int.toNat_of_nonneg ha]

theorem conv_srcR_aux {n : ℕ} (C : Fin n → ℤ) (hC : ∀ j, 0 < C j) (U : Fin n → LamK) (r : ℕ) :
    ∑ c ∈ Finset.range (r + 1), iotaLetters (r - c) *
        ((if c = 0 then (1 : LamK) else 0) - ∑ j, if (C j).toNat = c then U j else 0) =
      iotaLetters r - ∑ j, iota (hh ((r : ℤ) - C j)) * U j := by
  classical
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc; simp [hc]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h0
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (C j).toNat < r + 1
    · rw [Finset.sum_eq_single (C j).toNat]
      · simp only [if_true]
        have hCj : (C j) = (((C j).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (hC j).le).symm
        have : ((r : ℤ) - C j) = (((r - (C j).toNat : ℕ)) : ℤ) := by
          have := Int.toNat_of_nonneg (hC j).le
          omega
        rw [this]
        rfl
      · intro c _ hc
        rw [if_neg (Ne.symm hc), mul_zero]
      · intro hn; exact absurd (Finset.mem_range.mpr hj) hn
    · rw [Finset.sum_eq_zero]
      · have : (r : ℤ) - C j < 0 := by
          have := Int.toNat_of_nonneg (hC j).le
          omega
        rw [hh_of_neg this, map_zero, zero_mul]
      · intro c hc
        have := Finset.mem_range.mp hc
        rw [if_neg (by omega), mul_zero]

/-- **The forward coframe of the exterior profile is a weak coframe of the exterior.** -/
theorem extProfile_isWeakCoframe (h : ExtOK p I C lab k) (hk : 0 < k) :
    IsWeakCoframe iotaLetters (extRows p I lab k) (extCols p C lab k) (k * p)
      (fun c => (profileForwardCoframe (extProfile h hk)).coeff c) := by
  classical
  set P := extProfile h hk with hP
  have hIpos : ∀ i : Fin (unionAt p k (rowsB I lab k)).card, 0 < wholeProperRowFlags P i := by
    intro i
    change 0 < P.xi i.succ
    exact P.xi_pos _
  have hCpos : ∀ i : Fin (unionAt p k (rowsB I lab k)).card, 0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  have hcoef : ∀ c, (profileForwardCoframe P).coeff c =
      (if c = 0 then 1 else 0) - ∑ j, if (wholeProperColFlags P j).toNat = c then
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0 :=
    fun c => coeff_srcR _ _ c
  refine ⟨?_, ?_, ?_⟩
  · simp only [hcoef, if_true]
    rw [Finset.sum_eq_zero, sub_zero]
    intro j _
    rw [if_neg]
    have := hCpos j
    omega
  · intro c hc hcn
    simp only [hcoef]
    have hc0 : c ≠ 0 := fun h0 => hcn (mem_extCols.mpr (Or.inl h0))
    rw [if_neg hc0, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    apply hcn
    have hcol : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
        P.zeta i.castSucc = (c : ℤ) := ⟨j, by
      change wholeProperColFlags P j = (c : ℤ)
      have := hCpos j
      omega⟩
    have hmem := (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ c (Nat.pos_of_ne_zero hc0)).mp hcol
    obtain ⟨m, hm, z, hz, hzc⟩ := mem_unionAt_iff.mp hmem
    refine mem_extCols.mpr (Or.inr ⟨m, hm, z, ?_, by omega⟩)
    unfold colsB at hz
    rw [if_pos hm] at hz
    exact hz
  · intro r hr hrN
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_extRows.mp hr
    have hrow : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
        P.xi i.succ = ((a * p + y : ℕ) : ℤ) := by
      refine (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ (a * p + y)).mpr ?_
      refine mem_unionAt_iff.mpr ⟨a, ha, y, ?_, by omega⟩
      unfold rowsB
      rw [if_pos ha]
      exact hy
    obtain ⟨i, hi⟩ := hrow
    have hdet : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
      kappa_ne_zero_profile P
    have hMu : srcMat (wholeProperRowFlags P) (wholeProperColFlags P) *ᵥ
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) =
        srcB (wholeProperRowFlags P) := by
      unfold srcU
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (srcMat_unit _ _ hdet), Matrix.one_mulVec]
    have hrowi := congrFun hMu i
    simp only [Matrix.mulVec, dotProduct, srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply,
      srcB] at hrowi
    have hI' : wholeProperRowFlags P i = ((a * p + y : ℕ) : ℤ) := hi
    simp only [hcoef]
    rw [conv_srcR_aux _ hCpos _ (a * p + y)]
    rw [sub_eq_zero]
    rw [hI'] at hrowi
    rw [hrowi, iotaLetters_eq _ (Nat.cast_nonneg _), Int.toNat_natCast]



/-- **Uniqueness of the weak coframe of an exterior.**  Every weak coframe of the exterior agrees
below `k p` with the forward coframe of its profile. -/
theorem extProfile_unique (h : ExtOK p I C lab k) (hk : 0 < k) (G : ℕ → LamK)
    (hG : IsWeakCoframe iotaLetters (extRows p I lab k) (extCols p C lab k) (k * p) G)
    (c : ℕ) (hc : c < k * p) :
    G c = (profileForwardCoframe (extProfile h hk)).coeff c := by
  classical
  set P := extProfile h hk with hP
  have hCpos : ∀ i : Fin (unionAt p k (rowsB I lab k)).card, 0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  have hCinj : Function.Injective (wholeProperColFlags P) := by
    intro a b hab
    have := P.zeta_strictAnti.injective hab
    exact Fin.castSucc_injective _ this
  have hcoef : ∀ c, (profileForwardCoframe P).coeff c =
      (if c = 0 then 1 else 0) - ∑ j, if (wholeProperColFlags P j).toNat = c then
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0 :=
    fun c => coeff_srcR _ _ c
  -- the weak coframe in terms of the entries at the columns
  set V : Fin (unionAt p k (rowsB I lab k)).card → LamK :=
    fun j => - G (wholeProperColFlags P j).toNat with hV
  have hGform : ∀ c, c < k * p → G c = (if c = 0 then 1 else 0) -
      ∑ j, if (wholeProperColFlags P j).toNat = c then V j else 0 := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      rw [if_pos rfl, hG.zero, Finset.sum_eq_zero, sub_zero]
      intro j _
      rw [if_neg]
      have := hCpos j
      omega
    · rw [if_neg hc0, zero_sub]
      by_cases hcol : ∃ j, (wholeProperColFlags P j).toNat = c
      · obtain ⟨j0, hj0⟩ := hcol
        rw [Finset.sum_eq_single j0]
        · rw [if_pos hj0, hV]
          simp only [hj0, neg_neg]
        · intro j _ hj
          rw [if_neg]
          intro h'
          exact hj (hCinj (by
            have := hCpos j; have := hCpos j0; omega))
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · push_neg at hcol
        rw [Finset.sum_eq_zero (fun j _ => by rw [if_neg (hcol j)]), neg_zero]
        apply hG.supp c hc
        intro hcn
        rcases mem_extCols.mp hcn with h0 | ⟨m, hm, z, hz, hzc⟩
        · exact hc0 h0
        have hmem : c ∈ unionAt p k (colsB C lab k) :=
          mem_unionAt_iff.mpr ⟨m, hm, z, by unfold colsB; rw [if_pos hm]; exact hz, by omega⟩
        obtain ⟨i, hi⟩ :=
          (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ c (Nat.pos_of_ne_zero hc0)).mpr hmem
        have hi' : P.zeta i.castSucc = (c : ℤ) := hi
        exact hcol i (by
          change (P.zeta i.castSucc).toNat = c
          omega)
  have hVsol : srcMat (wholeProperRowFlags P) (wholeProperColFlags P) *ᵥ V =
      srcB (wholeProperRowFlags P) := by
    funext i
    have hpos : 0 < wholeProperRowFlags P i := (P.xi_pos i.succ)
    have e1 : ((wholeProperRowFlags P i).toNat : ℤ) = wholeProperRowFlags P i :=
      Int.toNat_of_nonneg hpos.le
    have hrow : (wholeProperRowFlags P i).toNat ∈ unionAt p k (rowsB I lab k) :=
      (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ _).mp ⟨i, by
        change P.xi i.succ = _
        rw [e1]; rfl⟩
    obtain ⟨m, hm, z, hz, hzr⟩ := mem_unionAt_iff.mp hrow
    have hrN : (wholeProperRowFlags P i).toNat < k * p := mem_unionAt_lt (rowsB_subset h) hrow
    have hrE : (wholeProperRowFlags P i).toNat ∈ extRows p I lab k := by
      refine mem_extRows.mpr ⟨m, hm, z, ?_, by omega⟩
      unfold rowsB at hz; rw [if_pos hm] at hz; exact hz
    have heq := hG.eqn _ hrE hrN
    have hform : ∀ c ∈ Finset.range ((wholeProperRowFlags P i).toNat + 1),
        iotaLetters ((wholeProperRowFlags P i).toNat - c) * G c =
          iotaLetters ((wholeProperRowFlags P i).toNat - c) * ((if c = 0 then 1 else 0) -
            ∑ j, if (wholeProperColFlags P j).toNat = c then V j else 0) := by
      intro c hcm
      rw [hGform c (by have := Finset.mem_range.mp hcm; omega)]
    rw [Finset.sum_congr rfl hform, conv_srcR_aux _ hCpos _ _] at heq
    simp only [Matrix.mulVec, dotProduct, srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply,
      srcB]
    rw [e1, ← iotaLetters_eq _ hpos.le] at heq
    have := sub_eq_zero.mp heq
    exact this.symm
  have hdet : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
    kappa_ne_zero_profile P
  have hVU : V = srcU (wholeProperRowFlags P) (wholeProperColFlags P) := by
    unfold srcU
    rw [← hVsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (srcMat_unit _ _ hdet),
      Matrix.one_mulVec]
  rw [hGform c hc, hcoef c, hVU]

end Recurrence

end SkewRestorationBash
