/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyAssemble.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyRatio
import SkewRestorationClock.Domino.CopySplit

/-!
# The copy identity from two readings with a common component

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:copy`): `Z^{[h]}(γ + n) = Z^{[h]}(n)` for `0 < n < U - h`.

Let `S, S'` be two readings whose `t = 0` inverses have the same component `[g, y]` (`CompData`),
`Z` the difference of the two matrices `constM (indOp · S₁ S₂)`, and suppose `Z` has no entry of
reach above `hh` with `hh < y - g`.  Then for `0 < n` and `n + hh < y - g`
`Z (g + n, g + n + hh) = Z (n, n + hh)` (`copy_identity`).  The proof:

1. the block of each matrix on `[g, y]` is the intrinsic part plus the rank one term
   `C(x, y) C(g, z) / C(g, y)` (`CompData.block_split`), and the rank one terms cancel because the
   three factors have reach above `hh` (`Z` vanishes there);
2. the intrinsic part is `T(R) P_A T(R⁻¹ W⁻¹)` with the intrinsic proper projection `P_A`
   (`indOp_split`), the ratios `R = U_A / û` of the two readings agreeing through degree
   `y - g - hh - 1` up to a constant (`compRatio_agree`), so that the difference of the intrinsic
   parts is `T(R') (P_A - P_A') T(R'⁻¹ W⁻¹)`;
3. `P_A - P_A'` equals the difference of the strip projections at rows `1, …, n` (`motion_agree`),
   which is `Z T(W)`, supported on the single entry `(n, n + hh)` in the relevant window.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

section Series

variable {K : Type*} [Field K]

theorem coeff_mul_agree {a b : K⟦X⟧} (w : K⟦X⟧) {e : K} {d : ℕ}
    (hag : ∀ m, m ≤ d → coeff m a = e * coeff m b) :
    ∀ m, m ≤ d → coeff m (a * w) = e * coeff m (b * w) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hag ij.1 (by omega)]
  ring

theorem coeff_inv_agree {r₁ r₃ : K⟦X⟧} (h1 : constantCoeff r₁ ≠ 0) (h3 : constantCoeff r₃ ≠ 0)
    {c : K} (hc : c ≠ 0) {d : ℕ} (hag : ∀ m, m ≤ d → coeff m r₁ = c * coeff m r₃) :
    ∀ m, m ≤ d → coeff m r₁⁻¹ = c⁻¹ * coeff m r₃⁻¹ := by
  intro m hm
  have hdiv : (X : K⟦X⟧) ^ (d + 1) ∣ r₁ - C c * r₃ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_C_mul, hag n (by omega), sub_self]
  obtain ⟨e, he⟩ := hdiv
  have hr1 : r₁ = C c * r₃ + X ^ (d + 1) * e := by linear_combination he
  have E1 : r₁ * r₁⁻¹ = 1 := PowerSeries.mul_inv_cancel r₁ h1
  have E2 : r₃ * r₃⁻¹ = 1 := PowerSeries.mul_inv_cancel r₃ h3
  have E3 : C c * C c⁻¹ = (1 : K⟦X⟧) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hinv : r₁⁻¹ = C c⁻¹ * r₃⁻¹ + X ^ (d + 1) * (-(r₁⁻¹ * r₃⁻¹ * C c⁻¹ * e)) := by
    linear_combination (r₃⁻¹ * C c⁻¹) * E1 - (r₁⁻¹ * C c * C c⁻¹) * E2 - r₁⁻¹ * E3 -
      (r₁⁻¹ * r₃⁻¹ * C c⁻¹) * hr1
  rw [hinv, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero, coeff_C_mul]

theorem inv_quot {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    (a * b⁻¹)⁻¹ = a⁻¹ * b := by
  have hb' : constantCoeff b⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hb
  have e1 : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel a ha
  have e2 : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel b hb
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [map_mul]; exact mul_ne_zero ha hb')]
  linear_combination (b * b⁻¹) * e1 + e2

end Series

section Matrices

variable {K : Type*} [Field K] {n : ℕ}

theorem mul3_apply (A B C : Matrix (Fin n) (Fin n) K) (i l : Fin n) :
    (A * B * C) i l = ∑ j, ∑ k, A i j * B j k * C k l := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem sum_collapse2 (F : Fin n → Fin n → K) (x z : Fin n)
    (h : ∀ x' k', (x', k') ≠ (x, z) → F x' k' = 0) :
    ∑ x', ∑ k', F x' k' = F x z := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single z]
    · intro k' _ hk'
      exact h x k' (by simp [hk'])
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun k' _ => h x' k' (by simp [hx'])
  · intro hx; exact absurd (Finset.mem_univ x) hx

end Matrices

variable {p : ℕ}

theorem toep_inv_mul (g : LambdaField⟦X⟧) (hg : constantCoeff g ≠ 0) :
    toep p g⁻¹ * toep p g = 1 := by
  rw [← toep_mul, PowerSeries.inv_mul_cancel g hg, toep_one]

theorem constM_indOp_eq (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constM (indOp S S₁ S₂) = constM (cycProj S.L jtSeries S.û) * toep p (normW S₁ S₂)⁻¹ := by
  unfold indOp toep
  rw [constM_mul]

theorem strip_proj_eq (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constM (cycProj S.L jtSeries S.û) = constM (indOp S S₁ S₂) * toep p (normW S₁ S₂) := by
  rw [constM_indOp_eq, Matrix.mul_assoc, toep_inv_mul _ (normW_const_ne hp S₁ S₂),
    Matrix.mul_one]

/-- The intrinsic part of a reading through the ratio: `A L_A B = T(R) P_A T(R⁻¹ W⁻¹)`. -/
theorem indOp_split (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries)
    {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) :
    toep p (S.û)⁻¹ * compInv (constM S.L) g y *
        (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) =
      toep p (compRatio S g y) * compProj S g y *
        toep p ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹) := by
  have hU1 : constantCoeff (compU jtSeries (constM S.L) g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero h]; exact one_ne_zero
  have hu := S.û_const_ne hp
  have hr : compRatio S g y = compU jtSeries (constM S.L) g y * (S.û)⁻¹ := rfl
  have hcan := PowerSeries.mul_inv_cancel (compU jtSeries (constM S.L) g y) hU1
  have e1 : (S.û)⁻¹ = compRatio S g y * (compU jtSeries (constM S.L) g y)⁻¹ := by
    rw [hr]; linear_combination (-(S.û)⁻¹) * hcan
  have e2 : (compRatio S g y)⁻¹ = (compU jtSeries (constM S.L) g y)⁻¹ * S.û := by
    rw [hr, inv_quot hU1 hu]
  have e3 : jtSeries * S.û * (normW S₁ S₂)⁻¹ =
      (jtSeries * compU jtSeries (constM S.L) g y) *
        ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹) := by
    rw [e2]; linear_combination (-(jtSeries * S.û * (normW S₁ S₂)⁻¹)) * hcan
  have hB : toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹ =
      toep p (jtSeries * compU jtSeries (constM S.L) g y) *
        toep p ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹) := by
    rw [← toep_mul, ← toep_mul, e3]
  rw [hB]
  have hA : toep p (S.û)⁻¹ = toep p (compRatio S g y) *
      toep p (compU jtSeries (constM S.L) g y)⁻¹ := by
    rw [← toep_mul, ← e1]
  rw [hA]
  unfold compProj
  simp only [Matrix.mul_assoc]

theorem compProj_row (S : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) {x' : Fin p} (hx' : x' ≤ g)
    (k : Fin p) : compProj S g y x' k = 0 := by
  unfold compProj
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun a _ => by
    rw [lower_mul_zero_row (isLower_toep _) hx' (fun a ha b => h.compInv_row_le ha b) a, zero_mul]

theorem compProj_col (S : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) {k : Fin p} (hk : y ≤ k)
    (x' : Fin p) : compProj S g y x' k = 0 := by
  unfold compProj
  exact mul_lower_zero_col (isLower_toep _) hk (fun a b hb => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [h.compInv_col_ge hb c, mul_zero]) x'

/-- The strip projection difference is `Z T(W)`. -/
theorem Dmat_eq (hp : 0 < p) (S S' S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constM (cycProj S.L jtSeries S.û) - constM (cycProj S'.L jtSeries S'.û) =
      (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂)) * toep p (normW S₁ S₂) := by
  rw [strip_proj_eq hp S S₁ S₂, strip_proj_eq hp S' S₁ S₂, Matrix.sub_mul]

theorem Dmat_vanish (hp : 0 < p) (S S' S₁ S₂ : AnyStrip LambdaField p jtSeries) {hh : ℕ}
    (hZ : ∀ x k : Fin p, (x : ℕ) + hh < (k : ℕ) →
      constM (indOp S S₁ S₂) x k = constM (indOp S' S₁ S₂) x k) {m' κ' : Fin p}
    (hm : (m' : ℕ) + hh < (κ' : ℕ)) :
    (constM (cycProj S.L jtSeries S.û) - constM (cycProj S'.L jtSeries S'.û)) m' κ' = 0 := by
  rw [Dmat_eq hp S S' S₁ S₂, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ (m' : ℕ) + hh
  · rw [isLower_toep _ k κ' (by simp only [Fin.lt_def]; omega), mul_zero]
  · rw [Matrix.sub_apply, hZ m' k (by omega), sub_self, zero_mul]

theorem Dmat_corner (hp : 0 < p) (S S' S₁ S₂ : AnyStrip LambdaField p jtSeries) {hh : ℕ}
    (hZ : ∀ x k : Fin p, (x : ℕ) + hh < (k : ℕ) →
      constM (indOp S S₁ S₂) x k = constM (indOp S' S₁ S₂) x k) {m' κ' : Fin p}
    (hm : (κ' : ℕ) = (m' : ℕ) + hh) :
    (constM (cycProj S.L jtSeries S.û) - constM (cycProj S'.L jtSeries S'.û)) m' κ' =
      (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂)) m' κ' *
        constantCoeff (normW S₁ S₂) := by
  rw [Dmat_eq hp S S' S₁ S₂, Matrix.mul_apply, Finset.sum_eq_single κ']
  · rw [toep_diag]
  · intro k _ hk
    by_cases hlt : (k : ℕ) < κ'
    · rw [isLower_toep _ k κ' (by simpa only [Fin.lt_def] using hlt), mul_zero]
    · have hgt : (m' : ℕ) + hh < k := by
        have : (κ' : ℕ) ≠ k := fun e => hk (Fin.ext e.symm)
        omega
      rw [Matrix.sub_apply, hZ m' k hgt, sub_self, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The intrinsic projection difference is the strip projection difference** at the rows
`1, …, d` and the columns `κ ≥ 1`, for two readings whose ratios agree through degree `d`. -/
theorem proj_diff (hp : 0 < p) {S S' : AnyStrip LambdaField p jtSeries}
    {C I C' I' : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y)
    (h' : CompData (toep p jtSeries) (constM S'.L) C' I' g y)
    (hder : ∀ k, 1 ≤ k → ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      IsVariation D (2 * p) jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {c : LambdaField} (hc : c ≠ 0) {d : ℕ}
    (hag : ∀ m, m ≤ d → coeff m (compRatio S g y) = c * coeff m (compRatio S' g y))
    {m κ : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) (hκ1 : 1 ≤ κ) (hm : (g : ℕ) + m < p)
    (hκ : (g : ℕ) + κ < p) :
    compProj S g y ⟨g + m, hm⟩ ⟨g + κ, hκ⟩ - compProj S' g y ⟨g + m, hm⟩ ⟨g + κ, hκ⟩ =
      constM (cycProj S.L jtSeries S.û) ⟨m, by omega⟩ ⟨κ, by omega⟩ -
        constM (cycProj S'.L jtSeries S'.û) ⟨m, by omega⟩ ⟨κ, by omega⟩ := by
  obtain ⟨D, hD⟩ := hder κ hκ1
  have := motion_agree hp h h' D (κ := κ) (fun n hn => hD n (by omega)) hc hag hm1 hmd hm hκ
  linear_combination -this

/-- **The copy identity** (`eq:copy`) for two readings with a common component `[g, y]`. -/
theorem copy_identity (hp : 0 < p) {S S' S₁ S₂ : AnyStrip LambdaField p jtSeries}
    {C I C' I' : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y)
    (h' : CompData (toep p jtSeries) (constM S'.L) C' I' g y) {hh : ℕ}
    (hZ : ∀ x k : Fin p, (x : ℕ) + hh < (k : ℕ) →
      constM (indOp S S₁ S₂) x k = constM (indOp S' S₁ S₂) x k)
    (hder : ∀ k, 1 ≤ k → ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      IsVariation D (2 * p) jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {n : ℕ} (hn0 : 0 < n) (hn : n + hh < (y : ℕ) - g) :
    (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂))
        ⟨g + n, by have := y.2; omega⟩ ⟨g + (n + hh), by have := y.2; omega⟩ =
      (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂))
        ⟨n, by have := y.2; omega⟩ ⟨n + hh, by have := y.2; omega⟩ := by
  classical
  have hW := normW_const_ne hp S₁ S₂
  have hgy : (g : ℕ) ≤ y := Fin.le_def.mp h.hgy
  have hyp := y.2
  set x : Fin p := ⟨g + n, by omega⟩ with hx
  set z : Fin p := ⟨g + (n + hh), by omega⟩ with hz
  have hxI : x ∈ Icc g y := Finset.mem_Icc.mpr
    ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  have hzI : z ∈ Icc g y := Finset.mem_Icc.mpr
    ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  -- the block splits into the intrinsic part and the rank one term
  have hCS := constM_indOp S S₁ S₂
  have hCS' := constM_indOp S' S₁ S₂
  have sp := h.block_split (A := toep p (S.û)⁻¹)
    (B := toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) (isLower_toep _)
    (isLower_mul (isLower_toep _) (isLower_toep _))
    (by rw [← hCS]; exact indOp_corner_ne hp S S₁ S₂ h) hxI hzI
  have sp' := h'.block_split (A := toep p (S'.û)⁻¹)
    (B := toep p (jtSeries * S'.û) * toep p (normW S₁ S₂)⁻¹) (isLower_toep _)
    (isLower_mul (isLower_toep _) (isLower_toep _))
    (by rw [← hCS']; exact indOp_corner_ne hp S' S₁ S₂ h') hxI hzI
  rw [← hCS] at sp
  rw [← hCS'] at sp'
  have hb1 : constM (indOp S S₁ S₂) x y = constM (indOp S' S₁ S₂) x y :=
    hZ x y (by simp only [hx]; omega)
  have hb2 : constM (indOp S S₁ S₂) g z = constM (indOp S' S₁ S₂) g z :=
    hZ g z (by simp only [hz]; omega)
  have hb3 : constM (indOp S S₁ S₂) g y = constM (indOp S' S₁ S₂) g y :=
    hZ g y (by omega)
  have step_a : (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂)) x z =
      (toep p (S.û)⁻¹ * compInv (constM S.L) g y *
        (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹)) x z -
      (toep p (S'.û)⁻¹ * compInv (constM S'.L) g y *
        (toep p (jtSeries * S'.û) * toep p (normW S₁ S₂)⁻¹)) x z := by
    rw [Matrix.sub_apply, sp, sp', hb1, hb2, hb3]
    ring
  rw [indOp_split hp S S₁ S₂ h, indOp_split hp S' S₁ S₂ h'] at step_a
  -- ratios agree up to a constant
  set d : ℕ := (y : ℕ) - g - hh - 1 with hd
  have hagr := compRatio_agree hp S S' S₁ S₂ h h' (d := d) (by omega)
    (fun m hm hmp => hZ ⟨g + m, hmp⟩ y (by simp only; omega))
  set c := constantCoeff S'.û / constantCoeff S.û with hc
  have hc0 : c ≠ 0 := div_ne_zero (S'.û_const_ne hp) (S.û_const_ne hp)
  have hrc := constantCoeff_compRatio hp S h
  have hrc' := constantCoeff_compRatio hp S' h'
  have hinvag := coeff_inv_agree hrc hrc' hc0 hagr
  have hsag := coeff_mul_agree (normW S₁ S₂)⁻¹ hinvag
  -- the difference of the intrinsic parts
  set r' := compRatio S' g y with hr'
  set P := compProj S g y with hP
  set P' := compProj S' g y with hP'
  have hterm : ∀ x' k' : Fin p,
      toep p (compRatio S g y) x x' * P x' k' *
          toep p ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹) k' z -
        toep p r' x x' * P' x' k' * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) k' z =
      toep p r' x x' * (P - P') x' k' * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) k' z := by
    intro x' k'
    rw [Matrix.sub_apply]
    by_cases h1 : x < x'
    · rw [toep_apply, toep_apply (compRatio S' g y), if_neg (by simpa only [Fin.lt_def, not_le] using h1),
        if_neg (by simpa only [Fin.lt_def, not_le] using h1)]
      ring
    by_cases h2 : k' < z
    · rw [toep_apply (((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹)),
        toep_apply (r'⁻¹ * (normW S₁ S₂)⁻¹),
        if_neg (by simpa only [Fin.lt_def, not_le] using h2),
        if_neg (by simpa only [Fin.lt_def, not_le] using h2)]
      ring
    by_cases h3 : x' ≤ g
    · rw [hP, hP', compProj_row S h h3, compProj_row S' h' h3]; ring
    by_cases h4 : y ≤ k'
    · rw [hP, hP', compProj_col S h h4, compProj_col S' h' h4]; ring
    -- the interior range
    push Not at h1 h2 h3 h4
    have hx'x := Fin.le_def.mp h1
    have hx'g := Fin.lt_def.mp h3
    have hk'z := Fin.le_def.mp h2
    have hk'y := Fin.lt_def.mp h4
    have hxv : (x : ℕ) = g + n := rfl
    have hzv : (z : ℕ) = g + (n + hh) := rfl
    have e1 : toep p (compRatio S g y) x x' = c * toep p r' x x' := by
      rw [toep_apply, toep_apply, if_pos hx'x, if_pos hx'x]
      exact hagr _ (by omega)
    have e2 : toep p ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹) k' z =
        c⁻¹ * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) k' z := by
      rw [toep_apply, toep_apply, if_pos hk'z, if_pos hk'z]
      exact hsag _ (by omega)
    rw [e1, e2]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
    linear_combination (toep p r' x x' * P x' k' * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) k' z) * hcc
  have step_b : (toep p (compRatio S g y) * P * toep p ((compRatio S g y)⁻¹ * (normW S₁ S₂)⁻¹)) x z -
      (toep p r' * P' * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹)) x z =
      (toep p r' * (P - P') * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹)) x z := by
    rw [mul3_apply, mul3_apply, mul3_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k' _ => hterm x' k'
  rw [step_b] at step_a
  -- the strip projection difference at the window
  have hxv : (x : ℕ) = g + n := rfl
  have hzv : (z : ℕ) = g + (n + hh) := rfl
  have hdiffn : (P - P') x z =
      (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂))
        ⟨n, by have := y.2; omega⟩ ⟨n + hh, by have := y.2; omega⟩ *
          constantCoeff (normW S₁ S₂) := by
    have := proj_diff hp h h' hder hc0 hagr (m := n) (κ := n + hh) hn0 (by omega) (by omega)
      (by omega) (by omega)
    rw [Matrix.sub_apply, hP, hP', hx, hz, this]
    exact Dmat_corner hp S S' S₁ S₂ hZ (by simp)
  have hF : ∀ x' k' : Fin p, (x', k') ≠ (x, z) →
      toep p r' x x' * (P - P') x' k' * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) k' z = 0 := by
    intro x' k' hne
    by_cases h1 : x < x'
    · rw [toep_apply, if_neg (by simpa only [Fin.lt_def, not_le] using h1)]; ring
    by_cases h2 : k' < z
    · rw [toep_apply (r'⁻¹ * (normW S₁ S₂)⁻¹), if_neg (by simpa only [Fin.lt_def, not_le] using h2)]
      ring
    by_cases h3 : x' ≤ g
    · rw [Matrix.sub_apply, hP, hP', compProj_row S h h3, compProj_row S' h' h3]; ring
    by_cases h4 : y ≤ k'
    · rw [Matrix.sub_apply, hP, hP', compProj_col S h h4, compProj_col S' h' h4]; ring
    push Not at h1 h2 h3 h4
    have hx'x := Fin.le_def.mp h1
    have hx'g := Fin.lt_def.mp h3
    have hk'z := Fin.le_def.mp h2
    have hk'y := Fin.lt_def.mp h4
    obtain ⟨xv, hxvlt⟩ := x'
    obtain ⟨kv, hkvlt⟩ := k'
    simp only at hx'x hx'g hk'z hk'y
    obtain ⟨m', rfl⟩ : ∃ m', xv = g + m' := ⟨xv - g, by omega⟩
    obtain ⟨κ', rfl⟩ : ∃ κ', kv = g + κ' := ⟨kv - g, by omega⟩
    have hpd := proj_diff hp h h' hder hc0 hagr (m := m') (κ := κ') (by omega) (by omega)
      (by omega) hxvlt hkvlt
    have hvan : constM (cycProj S.L jtSeries S.û) ⟨m', by omega⟩ ⟨κ', by omega⟩ -
        constM (cycProj S'.L jtSeries S'.û) ⟨m', by omega⟩ ⟨κ', by omega⟩ = 0 := by
      have := Dmat_vanish hp S S' S₁ S₂ hZ (m' := ⟨m', by omega⟩) (κ' := ⟨κ', by omega⟩) (by
        simp only
        by_contra hcon
        apply hne
        have hm'n : m' = n := by omega
        have hκ'j : κ' = n + hh := by omega
        subst hm'n hκ'j
        rfl)
      rwa [Matrix.sub_apply] at this
    have h0 : compProj S g y ⟨g + m', hxvlt⟩ ⟨g + κ', hkvlt⟩ -
        compProj S' g y ⟨g + m', hxvlt⟩ ⟨g + κ', hkvlt⟩ = 0 := by rw [hpd]; exact hvan
    rw [Matrix.sub_apply, hP, hP', h0]
    ring
  have hcol : toep p r' x x * (P - P') x z * toep p (r'⁻¹ * (normW S₁ S₂)⁻¹) z z =
      (constM (indOp S S₁ S₂) - constM (indOp S' S₁ S₂))
        ⟨n, by have := y.2; omega⟩ ⟨n + hh, by have := y.2; omega⟩ := by
    rw [hdiffn, toep_diag, toep_diag, map_mul, PowerSeries.constantCoeff_inv,
      PowerSeries.constantCoeff_inv]
    have := hrc'
    field_simp
  rw [step_a, mul3_apply, sum_collapse2 _ x z hF, hcol]

end SkewRestorationClock.Domino
