/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyMotion.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyColumn
import SkewRestorationClock.Operators.Variation

/-!
# The motion of the border vector of a component

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:copy`): "By `eq:motion` and `eq:period-motion` the difference of intrinsic
proper projections on this row equals the difference of strip projections", and `eq:motion`
(`lem:paired`): `∂_f log U = -P f`.

For the padded inverse `L` of a square `M[I, C]` over a field with a derivation `D`, the border
vector `U = e_a - L M[·, a]` moves as `D U = -L (D M) U` (`borderU_motion`).  For the proper block
inverse `compInv` of a component `[g, y]` of the `t = 0` strip inverse and the variation
`D M = M F` of the Toeplitz block (`F` the Toeplitz matrix of `f`):

* `vecSeries`: the vector of a block (indexed from `g`) as a power series.
* `sum_toep_vec`: the left Toeplitz gauge acts on it by multiplication of series.
* `intrinsic_motion`: `coeff_m (D U_A / U_A) = -P_A(g + m, g + κ)` for `f = X^κ`, where
  `P_A = T(1/U_A) L_A T(𝓗 U_A)` is the intrinsic proper projection of the component.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

section Abstract

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The motion of the border vector**: `D U = -L (D M) U`. -/
theorem borderU_motion (D : Derivation ℤ K K) {M L : Matrix n n K} {C I : Finset n}
    (hL : IsPaddedInverse M L C I) (a : n) :
    (fun c => D (borderU M L a c)) = -(L *ᵥ (matD D M *ᵥ borderU M L a)) := by
  have hdL := hL.matD_eq D
  have hcol : (fun i => M i a) = M *ᵥ (Pi.single a (1 : K) : n → K) := by
    funext i; simp [Matrix.mulVec_single_one]
  have h1 : (fun c => D (borderU M L a c)) =
      (fun c => D ((Pi.single a (1 : K) : n → K) c)) -
        fun c => D ((L *ᵥ fun i => M i a) c) := by
    funext c; simp [borderU]
  have hs : (fun c => D ((Pi.single a (1 : K) : n → K) c)) = 0 := by
    funext c
    by_cases h : c = a
    · subst h; simp
    · simp [Pi.single_apply, h]
  have h2 := matD_mulVec D L (fun i => M i a)
  have h3 : (fun i => D (M i a)) = matD D M *ᵥ (Pi.single a (1 : K) : n → K) := by
    funext i; simp [Matrix.mulVec_single_one, matD_apply]
  rw [h1, hs, h2, hdL, h3]
  have hU : borderU M L a = (Pi.single a (1 : K) : n → K) - L *ᵥ (M *ᵥ Pi.single a 1) := by
    rw [← hcol]; rfl
  rw [hU]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg,
    Matrix.mul_assoc, zero_sub]
  rw [hcol]
  abel

end Abstract

section Toep

variable {K : Type*} [Field K] {p : ℕ}

theorem toep_apply (g : K⟦X⟧) (i c : Fin p) :
    toep p g i c = if (c : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - c) g else 0 :=
  constM_phaseMat g i c

/-- The vector `w`, read from position `g`, as a power series: the coefficient of `X^m` is
`w (g + m)`. -/
noncomputable def vecSeries (w : Fin p → K) (g : Fin p) : K⟦X⟧ :=
  PowerSeries.mk fun m => if hm : (g : ℕ) + m < p then w ⟨g + m, hm⟩ else 0

theorem coeff_vecSeries (w : Fin p → K) (g : Fin p) {m : ℕ} (hm : (g : ℕ) + m < p) :
    coeff m (vecSeries w g) = w ⟨g + m, hm⟩ := by
  simp only [vecSeries, coeff_mk, dif_pos hm]

/-- **The left Toeplitz gauge acts on a block vector by multiplication of series.** -/
theorem sum_toep_vec (u : K⟦X⟧) (w : Fin p → K) (g : Fin p) (hw : ∀ x, x < g → w x = 0)
    {i : Fin p} (hi : g ≤ i) :
    ∑ x' : Fin p, toep p u i x' * w x' = coeff ((i : ℕ) - g) (u * vecSeries w g) := by
  have hgi := Fin.le_def.mp hi
  have h1 : ∑ x' : Fin p, toep p u i x' * w x' = ∑ x' ∈ Icc g i, toep p u i x' * w x' := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x' _ hx'
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx'
    rcases hx' with hlt | hlt
    · rw [hw x' hlt, mul_zero]
    · rw [toep_apply, if_neg (by simp only [Fin.lt_def] at hlt; omega), zero_mul]
  rw [h1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine Finset.sum_bij
    (fun k hk => (⟨(g : ℕ) + ((i : ℕ) - g - k), by have := i.2; have := Finset.mem_range.mp hk; omega⟩ : Fin p))
    ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  · intro k hk k' hk' hkk
    have := Finset.mem_range.mp hk
    have := Finset.mem_range.mp hk'
    have := congrArg Fin.val hkk
    simp only at this
    omega
  · intro x' hx'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx'
    have h1' := Fin.le_def.mp h1
    have h2' := Fin.le_def.mp h2
    refine ⟨(i : ℕ) - x', Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    simp only
    omega
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [coeff_vecSeries w g (by have := i.2; omega), toep_apply,
      if_pos (by simp only [Fin.val_mk]; omega)]
    simp only [Fin.val_mk]
    congr 3
    omega

end Toep

section Intrinsic

variable {K : Type*} [Field K] {p : ℕ}

/-- A variation of the letters acts on the Toeplitz block as the Toeplitz block of `H f`. -/
theorem matD_toep (D : Derivation ℤ K K) {H f : K⟦X⟧} (hvar : IsVariation D p H f) :
    matD D (toep p H) = toep p (H * f) := by
  ext i c
  rw [matD_apply, toep_apply, toep_apply]
  by_cases hc : (c : ℕ) ≤ i
  · rw [if_pos hc, if_pos hc, ← coeff_serD, hvar _ (by have := i.2; omega)]
  · rw [if_neg hc, if_neg hc, map_zero]

/-- The border vector `U_A` of the component `[g, y]` as a power series in the local degree. -/
noncomputable def compU (H : K⟦X⟧) (L : Matrix (Fin p) (Fin p) K) (g y : Fin p) : K⟦X⟧ :=
  vecSeries (borderU (toep p H) (compInv L g y) g) g

variable {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)} {g y : Fin p}

theorem coeff_compU_zero (h : CompData (toep p H) L C I g y) : coeff 0 (compU H L g y) = 1 := by
  have hg : (g : ℕ) + 0 < p := by have := g.2; omega
  rw [compU, coeff_vecSeries _ _ hg]
  have : (⟨(g : ℕ) + 0, hg⟩ : Fin p) = g := Fin.ext (by simp)
  rw [this, h.compInv_borderU h.g_mem]
  exact div_self h.ne

theorem CompData.borderU_eq_zero_of_lt (h : CompData (toep p H) L C I g y) {x : Fin p} (hx : x < g) :
    borderU (toep p H) (compInv L g y) g x = 0 :=
  h.compInv_borderU_of_not_mem (fun hm => by
    have := (Finset.mem_Icc.mp hm).1
    exact absurd hx (not_lt.mpr this))

/-- **The intrinsic motion of a component**: for `D (toep H) = toep (H X^κ)`, the logarithmic
derivative of `U_A` is minus the column `κ` of the intrinsic proper projection
`P_A = T(1/U_A) L_A T(H U_A)`. -/
theorem CompData.intrinsic_motion (h : CompData (toep p H) L C I g y) (D : Derivation ℤ K K)
    {κ : ℕ} (hvar : IsVariation D p H ((X : K⟦X⟧) ^ κ)) {m : ℕ} (hm : (g : ℕ) + m < p)
    (hκ : (g : ℕ) + κ < p) :
    coeff m (serD D (compU H L g y) * (compU H L g y)⁻¹) =
      -((toep p (compU H L g y)⁻¹ * compInv L g y * toep p (H * compU H L g y))
        ⟨g + m, hm⟩ ⟨g + κ, hκ⟩) := by
  have hpad := h.compInv_isPaddedInverse
  have hmot := borderU_motion D hpad g
  have hUlt : ∀ x : Fin p, x < g → borderU (toep p H) (compInv L g y) g x = 0 :=
    fun x hx => h.borderU_eq_zero_of_lt hx
  have hDlt : ∀ x : Fin p, x < g → D (borderU (toep p H) (compInv L g y) g x) = 0 :=
    fun x hx => by rw [hUlt x hx, map_zero]
  have hDser : serD D (compU H L g y) =
      vecSeries (fun c => D (borderU (toep p H) (compInv L g y) g c)) g := by
    ext m'
    simp only [coeff_serD, compU, vecSeries, coeff_mk]
    split_ifs
    · rfl
    · exact map_zero D
  have hv : ∀ i : Fin p, g ≤ i →
      (matD D (toep p H) *ᵥ borderU (toep p H) (compInv L g y) g) i =
        toep p (H * compU H L g y) i ⟨g + κ, hκ⟩ := by
    intro i hi
    rw [matD_toep D hvar]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_toep_vec (H * X ^ κ) _ g hUlt hi, toep_apply]
    have e : H * X ^ κ * vecSeries (borderU (toep p H) (compInv L g y) g) g =
        X ^ κ * (H * compU H L g y) := by
      rw [compU]; ring
    rw [e, PowerSeries.coeff_X_pow_mul']
    have hgi := Fin.le_def.mp hi
    by_cases hki : κ ≤ (i : ℕ) - g
    · have hc : ((⟨g + κ, hκ⟩ : Fin p) : ℕ) ≤ (i : ℕ) := by
        show (g : ℕ) + κ ≤ (i : ℕ); omega
      rw [if_pos hki, if_pos hc]
      have e2 : (i : ℕ) - g - κ = (i : ℕ) - ((g : ℕ) + κ) := by omega
      rw [e2]
    · have hc : ¬ ((⟨g + κ, hκ⟩ : Fin p) : ℕ) ≤ (i : ℕ) := by
        show ¬ ((g : ℕ) + κ ≤ (i : ℕ)); omega
      rw [if_neg hki, if_neg hc]
  have hterm : ∀ x' k : Fin p, compInv L g y x' k *
      (matD D (toep p H) *ᵥ borderU (toep p H) (compInv L g y) g) k =
      compInv L g y x' k * toep p (H * compU H L g y) k ⟨g + κ, hκ⟩ := by
    intro x' k
    by_cases hk : k ∈ Icc g y
    · rw [hv k (Finset.mem_Icc.mp hk).1]
    · rw [compInv_apply_of_not_mem_right hk, zero_mul, zero_mul]
  have hxg : ((⟨g + m, hm⟩ : Fin p) : ℕ) - g = m := by simp
  have key := sum_toep_vec (compU H L g y)⁻¹
    (fun c => D (borderU (toep p H) (compInv L g y) g c)) g hDlt
    (i := ⟨g + m, hm⟩) (Fin.mk_le_mk.mpr (by omega))
  rw [hxg, ← hDser] at key
  rw [mul_comm, ← key, Matrix.mul_assoc, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hx' : D (borderU (toep p H) (compInv L g y) g x') =
      -((compInv L g y *ᵥ (matD D (toep p H) *ᵥ borderU (toep p H) (compInv L g y) g)) x') := by
    have := congrFun hmot x'
    simpa using this
  have hLAv : (compInv L g y *ᵥ (matD D (toep p H) *ᵥ borderU (toep p H) (compInv L g y) g)) x' =
      (compInv L g y * toep p (H * compU H L g y)) x' ⟨g + κ, hκ⟩ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => hterm x' k
  rw [hx', hLAv]
  ring

end Intrinsic

end SkewRestorationClock.Domino
