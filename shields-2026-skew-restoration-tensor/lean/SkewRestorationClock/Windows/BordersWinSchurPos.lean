/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSchurPos.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinOccSchur
import Mathlib.Algebra.Order.Rearrangement

/-!
# The sign of a skew Schur function

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the occurrences of the large prime `f` in the source and the mate have the same
Schur function, not its negative.

`hEval t` is the evaluation `h_k ↦ t^{k²}`.  For a profile `P`, the Jacobi--Trudi determinant of
`P.schur` evaluates to a positive number for every small `t > 0` (`hEval_schur_pos`): the
diagonal term `∏ h_{r_i}` is `t^{Σ r_i²}`, and every other permutation has exponent at least one
larger, by the strict rearrangement inequality for the two strictly decreasing lists `ξ` and
`ζ`.  Consequently two Schur functions that are integer multiples `ε₁ f`, `ε₂ f` of one element
have `ε₁ = ε₂` (`schur_sign_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing MvPolynomial Matrix Finset

/-- The evaluation `h_k ↦ t^{k²}`. -/
noncomputable def hEval (t : ℝ) : Lambda →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval fun k : ℕ+ => t ^ ((k : ℕ) ^ 2)

/-- The evaluation of a Jacobi--Trudi entry. -/
theorem hEval_hh (t : ℝ) (m : ℤ) :
    hEval t (hh m) = if m < 0 then 0 else t ^ (m.natAbs ^ 2) := by
  by_cases hm : m < 0
  · simp [hm]
  · simp only [hm, ite_false]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg (not_lt.1 hm)).symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hEval]
    · have := hh_pnat ⟨k, hk⟩
      simp only [PNat.mk_coe] at this
      rw [this]
      simp only [hEval]
      exact MvPolynomial.aeval_X _ _

section Dominant

variable {m : ℕ}

/-- A determinant whose diagonal term `t^E` dominates every other term by one more power of `t`
is positive for small `t`. -/
theorem det_pos_of_dominant (M : Matrix (Fin m) (Fin m) ℝ) (E : ℕ) {t : ℝ} (ht : 0 < t)
    (ht1 : t * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) < 1) (hid : ∏ i, M i i = t ^ E)
    (hrest : ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 → |∏ i, M (σ i) i| ≤ t ^ (E + 1)) :
    0 < M.det := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
  have h1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin m))) • ∏ i, M ((1 : Equiv.Perm (Fin m)) i) i
      = t ^ E := by
    simp [hid]
  rw [h1]
  have hlow : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1,
      -(t ^ (E + 1)) ≤ Equiv.Perm.sign σ • ∏ i, M (σ i) i := by
    intro σ hσ
    have hne := (Finset.mem_erase.1 hσ).1
    have hr := hrest σ hne
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (1 : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have habs : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, M (σ i) i| ≤ t ^ (E + 1) := by
      rw [abs_mul]
      have : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [this, one_mul]; exact hr
    exact (neg_le_of_abs_le habs)
  have hsum := Finset.card_nsmul_le_sum _ _ _ hlow
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1).card ≤
      Fintype.card (Equiv.Perm (Fin m)) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have hpow : 0 < t ^ E := pow_pos ht E
  have hE1 : t ^ (E + 1) = t ^ E * t := pow_succ _ _
  have hc : (((Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by exact_mod_cast hcard
  have hnn : 0 ≤ t ^ (E + 1) := by positivity
  rw [nsmul_eq_mul] at hsum
  have h3 : -((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * t ^ (E + 1)) ≤
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1,
        Equiv.Perm.sign σ • ∏ i, M (σ i) i := by
    have : ((((Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1).card : ℝ)) * (-(t ^ (E + 1)))
        ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1,
          Equiv.Perm.sign σ • ∏ i, M (σ i) i := hsum
    nlinarith
  have h4 : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * t ^ (E + 1) < t ^ E := by
    rw [hE1]; nlinarith
  linarith

end Dominant

section Rearrange

/-- **Strict rearrangement for two strictly decreasing lists**: the diagonal pairing is the unique
minimizer of `∑ (ξ_{σ i} - ζ_i)²`. -/
theorem sum_sq_perm_gt {k : ℕ} (ξ ζ : Fin k → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
    ∑ i, (ξ i - ζ i) ^ 2 < ∑ i, (ξ (σ i) - ζ i) ^ 2 := by
  have hmono : Monovary ξ ζ := fun i j h => by
    have : j < i := hζ.lt_iff_gt.1 h
    exact (hξ this).le
  have hlt : ∑ i, ξ (σ i) * ζ i < ∑ i, ξ i * ζ i := by
    rw [hmono.sum_comp_perm_mul_lt_sum_mul_iff]
    intro hm
    apply hσ
    have hmo : Monotone σ := by
      intro j i hji
      rcases hji.lt_or_eq with h | h
      · have h1 : ζ i < ζ j := hζ h
        have := hm h1
        exact (hξ.le_iff_ge.1 this)
      · rw [h]
    have hsm : StrictMono σ := hmo.strictMono_of_injective σ.injective
    have hid : (σ : Fin k → Fin k) = id := hsm.eq_id
    ext i
    exact congrArg Fin.val (congrFun hid i)
  have e1 : ∑ i, (ξ (σ i)) ^ 2 = ∑ i, (ξ i) ^ 2 :=
    Equiv.sum_comp σ (fun i => (ξ i) ^ 2)
  have e2 : ∀ f : Fin k → ℤ, ∑ i, (f i - ζ i) ^ 2 = ∑ i, (f i) ^ 2 - 2 * ∑ i, f i * ζ i +
      ∑ i, (ζ i) ^ 2 := by
    intro f
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2 ξ, e2 (fun i => ξ (σ i)), e1]
  linarith

end Rearrange

section Positive

variable {n : ℕ}

/-- **The Jacobi--Trudi determinant of a profile is positive under `h_k ↦ t^{k²}` for every small
`t > 0`.** -/
theorem hEval_schur_pos (P : Profile n) :
    ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 → 0 < hEval t P.schur := by
  set C : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) with hC
  have hC1 : 1 ≤ C := by
    rw [hC]; exact_mod_cast Fintype.card_pos
  refine ⟨1 / (C + 1), by positivity, fun t ht ht0 => ?_⟩
  have htC : t * C < 1 := by
    rw [lt_div_iff₀ (by positivity)] at ht0
    linarith
  have ht1 : t ≤ 1 := by nlinarith
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => hEval t (hh (P.xi i - P.zeta j))
  have hdet : hEval t P.schur = M.det := by
    unfold Profile.schur
    exact RingHom.map_det (hEval t).toRingHom _
  rw [hdet]
  let E : ℕ := ∑ i, ((P.xi i - P.zeta i).natAbs) ^ 2
  have hM : ∀ i j, M i j = if P.xi i - P.zeta j < 0 then 0
      else t ^ ((P.xi i - P.zeta j).natAbs ^ 2) := fun i j => hEval_hh t _
  refine det_pos_of_dominant M E ht htC ?_ ?_
  · rw [Finset.prod_congr rfl (fun i _ => (hM i i).trans (if_neg (by
      rw [P.xi_sub_zeta i]; exact not_lt.2 (by exact_mod_cast Nat.zero_le _))))]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  · intro σ hσ
    rw [Finset.abs_prod]
    set E' : ℕ := ∑ i, ((P.xi (σ i) - P.zeta i).natAbs) ^ 2 with hE'
    have hle : ∏ i, |M (σ i) i| ≤ t ^ E' := by
      rw [hE', ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
      rw [hM]
      split_ifs
      · simp; positivity
      · rw [abs_of_nonneg (by positivity)]
    have hgt := sum_sq_perm_gt P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti σ hσ
    have hEE : E + 1 ≤ E' := by
      have h1 : ((E : ℕ) : ℤ) = ∑ i, (P.xi i - P.zeta i) ^ 2 := by
        simp only [E]; push_cast
        exact Finset.sum_congr rfl fun i _ => sq_abs _
      have h2 : ((E' : ℕ) : ℤ) = ∑ i, (P.xi (σ i) - P.zeta i) ^ 2 := by
        simp only [hE']; push_cast
        exact Finset.sum_congr rfl fun i _ => sq_abs _
      omega
    exact hle.trans (pow_le_pow_of_le_one ht.le ht1 hEE)

/-- **Two profile Schur functions that are integer multiples of one element have equal signs.** -/
theorem schur_sign_eq {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂) {f : Lambda} {ε₁ ε₂ : ℤˣ}
    (h₁ : P₁.schur = ((ε₁ : ℤ) : Lambda) * f) (h₂ : P₂.schur = ((ε₂ : ℤ) : Lambda) * f) :
    ε₁ = ε₂ := by
  obtain ⟨a, ha, ha'⟩ := hEval_schur_pos P₁
  obtain ⟨b, hb, hb'⟩ := hEval_schur_pos P₂
  set t : ℝ := min a b / 2 with ht
  have hm : 0 < min a b := lt_min ha hb
  have ht0 : 0 < t := by positivity
  have p₁ := ha' t ht0 (by have := min_le_left a b; rw [ht]; linarith)
  have p₂ := hb' t ht0 (by have := min_le_right a b; rw [ht]; linarith)
  rw [h₁, map_mul, map_intCast] at p₁
  rw [h₂, map_mul, map_intCast] at p₂
  rcases Int.units_eq_one_or ε₁ with e₁ | e₁ <;> rcases Int.units_eq_one_or ε₂ with e₂ | e₂ <;>
    simp only [e₁, e₂] at p₁ p₂ ⊢
  all_goals first | rfl | (exfalso; push_cast at p₁ p₂; linarith)

/-- **The occurrences of `f` in two profiles have equal Schur functions.** -/
theorem cellSchur_comp_occ_eq {n₁ n₂ : ℕ} {f : Lambda} {s : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) {k₁ k₂ : ℕ}
    (h₁ : k₁ < O₁.r) (h₂ : k₂ < O₂.r) :
    cellSchur (compProfile (O₁.flags.comp k₁ h₁)).cells =
      cellSchur (compProfile (O₂.flags.comp k₂ h₂)).cells := by
  obtain ⟨ε₁, e₁⟩ := compProfile_schur_occ O₁ h₁
  obtain ⟨ε₂, e₂⟩ := compProfile_schur_occ O₂ h₂
  have := schur_sign_eq _ _ e₁ e₂
  subst this
  rw [cellSchur_cells, cellSchur_cells, e₁, e₂]

end Positive

end SkewRestorationClock.Windows
