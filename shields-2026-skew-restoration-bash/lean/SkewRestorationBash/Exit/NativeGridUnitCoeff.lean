/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleUnitCount

/-!
# The coefficient of the forward coframe at a genuine unit, and at an empty grid seat

For a profile whose proper rows and columns have square cuts before `L` and before `L + 1`:

* if a proper row has the value `L` (a genuine unit at the seat), the coefficient of `z^L` of the
  forward coframe is `-χ_K` with `χ_K = h_L - ∑_j h_{L - c_j} u_j` the Schur complement of the
  lower part (`forward_coeff_at_unit`);
* if no proper row has the value `L`, no proper column has it either, and the coefficient of `z^L`
  vanishes (`forward_coeff_no_unit`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open Matrix SkewGluing SkewRibbonPeriod.Response Hprod MvPolynomial Bridge

/-- The unit entry of the solve is the Schur complement `h_L - ∑ h_{L - c_j} u_j` of the lower
part. -/
theorem unit_u_value {k : ℕ} (I C : Fin (1 + k) → ℤ) (L : ℕ+)
    (hdet : (jtMatrix I C).det ≠ 0) (hI0 : I 0 = ((L : ℕ) : ℤ)) (hC0 : C 0 = ((L : ℕ) : ℤ))
    (hI : ∀ i : Fin k, I (Fin.natAdd 1 i) < ((L : ℕ) : ℤ))
    (hC : ∀ i : Fin k, 0 < C (Fin.natAdd 1 i)) (hClt : ∀ i : Fin k, C (Fin.natAdd 1 i) < ((L : ℕ) : ℤ)) :
    srcU I C 0 = iota (hh ((L : ℕ) : ℤ)) -
      ∑ j : Fin k, iota (hh (((L : ℕ) : ℤ) - C (Fin.natAdd 1 j))) *
        srcU (fun i : Fin k => I (Fin.natAdd 1 i)) (fun i : Fin k => C (Fin.natAdd 1 i)) j := by
  classical
  have hz : ∀ (i : Fin k) (j : Fin 1), I (Fin.natAdd 1 i) - C (Fin.castAdd k j) < 0 := by
    intro i j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    have := hI i
    have h0 : C (Fin.castAdd k (0 : Fin 1)) = ((L : ℕ) : ℤ) := hC0
    omega
  have hdet2 := det_trailing_ne_zero I C hz hdet
  have hutr : ∀ i : Fin k, InVars (rawsBelow L) (srcU (fun i : Fin k => I (Fin.natAdd 1 i))
      (fun i : Fin k => C (Fin.natAdd 1 i)) i) := fun i =>
    srcU_inVars _ _ _ hdet2
      (fun a b => hh_vars_rawsBelow _ _ (by have := hI a; have := hC b; omega))
      (fun a => hh_vars_rawsBelow _ _ (hI a)) i
  have hMu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (srcMat_unit I C hdet), Matrix.one_mulVec]
  have hrow := congrFun hMu 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at hrow
  have h00 : srcMat I C 0 (Fin.castAdd k (0 : Fin 1)) = 1 := by
    change iota (hh (I 0 - C (Fin.castAdd k (0 : Fin 1)))) = 1
    have : C (Fin.castAdd k (0 : Fin 1)) = ((L : ℕ) : ℤ) := hC0
    rw [this, hI0, sub_self, hh_zero, map_one]
  have hu0 : srcU I C 0 = iota (hh ((L : ℕ) : ℤ)) -
      ∑ j : Fin k, iota (hh (((L : ℕ) : ℤ) - C (Fin.natAdd 1 j))) *
        srcU (fun i : Fin k => I (Fin.natAdd 1 i)) (fun i : Fin k => C (Fin.natAdd 1 i)) j := by
    have hb0 : srcB I 0 = iota (hh ((L : ℕ) : ℤ)) := by
      change iota (hh (I 0)) = _
      rw [hI0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrow
    rw [hb0] at hrow
    have e1 : srcU I C (Fin.castAdd k (0 : Fin 1)) = srcU I C 0 := rfl
    rw [h00, one_mul] at hrow
    have e2 : ∀ j : Fin k, srcMat I C 0 (Fin.natAdd 1 j) * srcU I C (Fin.natAdd 1 j) =
        iota (hh (((L : ℕ) : ℤ) - C (Fin.natAdd 1 j))) *
          srcU (fun i : Fin k => I (Fin.natAdd 1 i)) (fun i : Fin k => C (Fin.natAdd 1 i)) j :=
      fun j => by
        rw [srcU_trailing I C hdet hdet2 hz j]
        change iota (hh (I 0 - C (Fin.natAdd 1 j))) * _ = _
        rw [hI0]
    simp only [e2] at hrow
    show srcU I C (Fin.castAdd k (0 : Fin 1)) = _
    linear_combination hrow
  exact hu0

open SkewCoframeRigidity SkewCofactorIndependence in
/-- **The coefficient at a genuine unit** is `-χ_K`, minus the Schur complement of the lower part. -/
theorem forward_coeff_at_unit {r : ℕ} (A : Profile r) (L : ℕ+)
    (hcut0 : ∀ i : Fin r, A.xi i.succ < ((L : ℕ) : ℤ) ↔ A.zeta i.castSucc < ((L : ℕ) : ℤ))
    (hcut1 : ∀ i : Fin r, A.xi i.succ < ((L : ℕ) : ℤ) + 1 ↔
      A.zeta i.castSucc < ((L : ℕ) : ℤ) + 1)
    (hex : ∃ i : Fin r, A.xi i.succ = ((L : ℕ) : ℤ)) :
    ∃ (pr k : ℕ) (hk : pr + (1 + k) = r),
      (profileForwardCoframe A).coeff L =
        -(iota (hh ((L : ℕ) : ℤ)) -
          ∑ j : Fin k, iota (hh (((L : ℕ) : ℤ) -
              A.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 j))).castSucc)) *
            srcU (fun i : Fin k => A.xi (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).succ)
              (fun i : Fin k => A.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc) j) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨pr, hpr, hpI⟩ := prefix_of_anti (fun i : Fin r => A.xi i.succ)
    (A.xi_strictAnti.comp_strictMono Fin.strictMono_succ) (((L : ℕ) : ℤ) + 1)
  have hpC : ∀ i : Fin r, (i : ℕ) < pr ↔ (((L : ℕ) : ℤ) + 1) ≤ A.zeta i.castSucc := fun i =>
    (hpI i).trans (by have := hcut1 i; omega)
  have hi0pr : pr ≤ (i0 : ℕ) := by
    by_contra h
    have := (hpI i0).mp (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, pr + (1 + k) = r := ⟨r - pr - 1, by have := i0.isLt; omega⟩
  have hprr : pr < r := by omega
  refine ⟨pr, k, hk, ?_⟩
  have hrowpr : A.xi (⟨pr, hprr⟩ : Fin r).succ = ((L : ℕ) : ℤ) := by
    have h1 : ¬ (((L : ℕ) : ℤ) + 1 ≤ A.xi (⟨pr, hprr⟩ : Fin r).succ) := fun h => by
      have := (hpI ⟨pr, hprr⟩).mpr h; simp at this
    have h2 := A.xi_strictAnti.antitone (show (⟨pr, hprr⟩ : Fin r).succ ≤ i0.succ from by
      rw [Fin.succ_le_succ_iff]; exact Fin.mk_le_of_le_val hi0pr)
    omega
  have hcolpr : A.zeta (⟨pr, hprr⟩ : Fin r).castSucc = ((L : ℕ) : ℤ) := by
    have h1 := (hcut0 ⟨pr, hprr⟩).not
    have h2 := (hcut1 ⟨pr, hprr⟩)
    have h3 : ¬ (((L : ℕ) : ℤ) + 1 ≤ A.zeta (⟨pr, hprr⟩ : Fin r).castSucc) := fun h =>
      by have := (hpC ⟨pr, hprr⟩).mpr h; simp at this
    omega
  have e1 := srcR_equiv (finCongr hk) (wholeProperRowFlags A) (wholeProperColFlags A)
  have hcf : profileForwardCoframe A =
      srcR (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
        (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc) := e1.symm
  rw [hcf]
  have hdet : (jtMatrix (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
      (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc)).det ≠ 0 := by
    have hjt : jtMatrix (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
        (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc) =
        (jtMatrix (wholeProperRowFlags A) (wholeProperColFlags A)).submatrix (finCongr hk)
          (finCongr hk) := by
      ext i j; simp [jtMatrix, wholeProperRowFlags, wholeProperColFlags]
    rw [hjt, Matrix.det_submatrix_equiv_self]
    exact SkewRibbonPeriod.kappa_ne_zero_profile _
  have hlt : ∀ i : Fin (pr + (1 + k)), (i : ℕ) < pr ↔
      (((L : ℕ) : ℤ) + 1) ≤ A.xi (Fin.cast hk i).succ := fun i => hpI (Fin.cast hk i)
  have hltC : ∀ i : Fin (pr + (1 + k)), (i : ℕ) < pr ↔
      (((L : ℕ) : ℤ) + 1) ≤ A.zeta (Fin.cast hk i).castSucc := fun i => hpC (Fin.cast hk i)
  have hz : ∀ (i : Fin (1 + k)) (jj : Fin pr),
      A.xi (Fin.cast hk (Fin.natAdd pr i)).succ -
        A.zeta (Fin.cast hk (Fin.castAdd (1 + k) jj)).castSucc < 0 := fun i jj => by
    have h1 : ¬ (((L : ℕ) : ℤ) + 1 ≤ A.xi (Fin.cast hk (Fin.natAdd pr i)).succ) :=
      fun hh => by have := (hlt _).mpr hh; simp at this
    have h2 := (hltC (Fin.castAdd _ jj)).mp (by simp)
    omega
  have hcoeff := srcR_trailing_coeff
    (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
    (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc) hdet
    (det_trailing_ne_zero (p := pr) (q := 1 + k)
      (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
      (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc) hz hdet) hz (L : ℕ) (fun jj => by
      have h2 := (hltC (Fin.castAdd _ jj)).mp (by simp)
      omega)
  rw [hcoeff]
  have hidx0 : Fin.cast hk (Fin.natAdd pr (0 : Fin (1 + k))) = (⟨pr, hprr⟩ : Fin r) := by
    apply Fin.ext; simp
  have hlater : ∀ i : Fin k, (⟨pr, hprr⟩ : Fin r) <
      Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i)) := fun i => by
    rw [Fin.lt_def]; simp
  have hT : ∀ i : Fin k, A.xi (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).succ <
      ((L : ℕ) : ℤ) := fun i => by
    have := A.xi_strictAnti (Fin.succ_lt_succ_iff.mpr (hlater i))
    omega
  have hTc : ∀ i : Fin k, A.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc <
      ((L : ℕ) : ℤ) := fun i => by
    have := A.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr (hlater i))
    omega
  have hTpos : ∀ i : Fin k, 0 < A.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc :=
    fun i => by
      have := A.zeta_strictAnti (Fin.castSucc_lt_last (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))))
      have := A.zeta_last
      omega
  have hdetT := det_trailing_ne_zero (p := pr) (q := 1 + k)
    (fun i : Fin (pr + (1 + k)) => A.xi (Fin.cast hk i).succ)
    (fun i : Fin (pr + (1 + k)) => A.zeta (Fin.cast hk i).castSucc) hz hdet
  have hV := unit_u_value (k := k)
    (fun i : Fin (1 + k) => A.xi (Fin.cast hk (Fin.natAdd pr i)).succ)
    (fun i : Fin (1 + k) => A.zeta (Fin.cast hk (Fin.natAdd pr i)).castSucc) L hdetT
    (by simp only [hidx0]; exact hrowpr) (by simp only [hidx0]; exact hcolpr) hT hTpos hTc

  have hcol := srcR_coeff_col
    (fun i : Fin (1 + k) => A.xi (Fin.cast hk (Fin.natAdd pr i)).succ)
    (fun i : Fin (1 + k) => A.zeta (Fin.cast hk (Fin.natAdd pr i)).castSucc)
    (A.zeta_strictAnti.injective.comp (fun a b hab => by
      have := Fin.castSucc_injective _ hab
      apply Fin.ext
      have := congrArg Fin.val this
      simpa using this))
    (fun i => by
      have := A.zeta_strictAnti (Fin.castSucc_lt_last (Fin.cast hk (Fin.natAdd pr i)))
      have := A.zeta_last
      exact by omega) 0
  have hL0 : (A.zeta (Fin.cast hk (Fin.natAdd pr (0 : Fin (1 + k)))).castSucc).toNat = (L : ℕ) := by
    simp only [hidx0, hcolpr]; simp
  rw [hL0] at hcol
  rw [hcol, hV]

open SkewCoframeRigidity SkewCofactorIndependence in
/-- **No unit and no column at the seat:** if no proper row has the value `L`, the coefficient of
`z^L` of the forward coframe vanishes. -/
theorem forward_coeff_no_unit {r : ℕ} (A : Profile r) (L : ℕ+)
    (hcut0 : ∀ i : Fin r, A.xi i.succ < ((L : ℕ) : ℤ) ↔ A.zeta i.castSucc < ((L : ℕ) : ℤ))
    (hcut1 : ∀ i : Fin r, A.xi i.succ < ((L : ℕ) : ℤ) + 1 ↔
      A.zeta i.castSucc < ((L : ℕ) : ℤ) + 1)
    (hno : ∀ i : Fin r, A.xi i.succ ≠ ((L : ℕ) : ℤ)) :
    (profileForwardCoframe A).coeff L = 0 := by
  unfold profileForwardCoframe srcR
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one,
    if_neg (by exact_mod_cast L.ne_zero)]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg]
  intro h
  have hz : A.zeta j.castSucc = ((L : ℕ) : ℤ) := by
    have hpos : 0 < A.zeta j.castSucc := by
      have h1 := A.zeta_strictAnti (Fin.castSucc_lt_last j)
      have := A.zeta_last
      omega
    change (L : ℕ) = (A.zeta j.castSucc).toNat at h
    omega
  have h0 := hcut0 j
  have h1 := hcut1 j
  apply hno j
  have : ¬ A.xi j.succ < ((L : ℕ) : ℤ) := fun hh => by have := h0.mp hh; omega
  have h3 : A.xi j.succ < ((L : ℕ) : ℤ) + 1 := h1.mpr (by omega)
  omega

end HeadCoeff

end SkewRestorationBash
