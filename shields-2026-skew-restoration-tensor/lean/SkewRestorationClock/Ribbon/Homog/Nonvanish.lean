/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/Nonvanish.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.Expansion
import SkewGluing.RowInvariants

/-!
# Positive blocks are invertible at `ν = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold` at span zero: "Positive whole blocks stay invertible generically at
`ν = 0`").

`hh0 j` is `h_j` for `j ≥ 1` and `0` for `j ≤ 0`: the letter `h_j` with `h_0 = 0`, the value of
`hhN j` at `ν = 0` (`zeroN_hhN`).  For two strictly increasing integer lists `r`, `c` with
`c_i < r_i`, the determinant of `(hh0 (r_i - c_j))` is nonzero: the diagonal monomial
`∏ h_{r_i - c_i}` has coefficient one (the rearrangement inequality for `∑ (r_i - c_σ(i))²` rules
out every other permutation, as in `det_jtMatrix_ne_zero`).  Hence the determinant of a nonzero
positive block of `hhMatN` is not divisible by `ν` (`not_nu_dvd_det_hhMatN`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing

/-- `h_j` with `h_0 = 0`: the letter `h_j` for `j ≥ 1`, and `0` for `j ≤ 0`. -/
noncomputable def hh0 (j : ℤ) : Lambda := if j ≤ 0 then 0 else hh j

theorem hh0_of_nonpos {j : ℤ} (hj : j ≤ 0) : hh0 j = 0 := by simp [hh0, hj]

theorem hh0_of_pos {j : ℤ} (hj : 0 < j) : hh0 j = hh j := by simp [hh0, not_le.mpr hj]

/-- The value of `hhN j` at `ν = 0` is `hh0 j`. -/
theorem zeroN_hhN (j : ℤ) : zeroN (hhN j) = hh0 j := by
  by_cases hj : j < 0
  · simp [hhN, hj, hh0_of_nonpos hj.le]
  · rcases (not_lt.mp hj).eq_or_lt with h0 | hpos
    · subst h0
      rw [hhN_zero, hh0_of_nonpos le_rfl]
      have : zeroN (X 0) = 0 := by
        simp [zeroN, splitN_X_zero, Polynomial.constantCoeff_apply]
      exact this
    · rw [hhN_of_nonneg hpos.le, hh0_of_pos hpos]
      have hn : 0 < j.toNat := by omega
      have : zeroN (X j.toNat) = X ⟨j.toNat, hn⟩ := by
        simp [zeroN, splitN_X_pos _ hn, Polynomial.constantCoeff_apply]
      rw [this]
      simp only [hh, not_lt.mpr hpos.le, ite_false, hPos, hn, dite_eq_left]

theorem prod_hh0_eq {k : ℕ} (x : Fin k → ℤ) :
    ∏ i, hh0 (x i) =
      if ∀ i, 0 < x i then monomial (∑ i, hExp (x i).toNat) 1 else 0 := by
  by_cases h : ∀ i, 0 < x i
  · rw [ite_eq_left h, monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hh0_of_pos (h i), hh_eq_monomial (h i).le]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hh0_of_nonpos hi)

theorem coeff_det_hh0 {k : ℕ} (r c : Fin k → ℤ) (m : ℕ+ →₀ ℕ) :
    (Matrix.of fun i j : Fin k => hh0 (r i - c j)).det.coeff m =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        (if (∀ i, 0 < r (σ i) - c i) ∧ (∑ i, hExp (r (σ i) - c i).toNat) = m
          then (1 : ℚ) else 0) := by
  rw [Matrix.det_apply, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def]
  rw [coeff_smul, prod_hh0_eq]
  congr 1
  by_cases h : ∀ i, 0 < r (σ i) - c i
  · rw [ite_eq_left h, coeff_monomial]
    by_cases hm : (∑ i, hExp (r (σ i) - c i).toNat) = m
    · rw [ite_eq_left hm, ite_eq_left ⟨h, hm⟩]
    · rw [ite_eq_right hm, ite_eq_right (fun e => hm e.2)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.1)]
    simp

/-- **Positive blocks are invertible at `ν = 0`.**  For strictly increasing `r`, `c` with
`c_i < r_i`, the determinant of `(h_{r_i - c_j})` with `h_0 = 0` is nonzero: the diagonal monomial
has coefficient one. -/
theorem det_hh0_ne_zero {k : ℕ} (r c : Fin k → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (hrc : ∀ i, c i < r i) : (Matrix.of fun i j : Fin k => hh0 (r i - c j)).det ≠ 0 := by
  intro h0
  have hξ : StrictAnti fun i => -r i := fun i j hij => by have := hr hij; simp only; omega
  have hζ : StrictAnti fun i => -c i := fun i j hij => by have := hc hij; simp only; omega
  have hdiag : ∀ i, 0 ≤ r i - c i := fun i => by have := hrc i; omega
  have hW : ((SkewGluing.sqWeight (∑ i, hExp (r i - c i).toNat) : ℕ) : ℤ) =
      ∑ i, (r i - c i) ^ 2 := sqWeight_sum_hExp hdiag
  have hcoef := coeff_det_hh0 r c (∑ i, hExp (r i - c i).toNat)
  rw [h0, AddMonoidAlgebra.coeff_zero, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))] at hcoef
  · have hall : ∀ i, 0 < r ((1 : Equiv.Perm (Fin k)) i) - c i := fun i => by
      have := hrc i; simp only [Equiv.Perm.coe_one, id]; omega
    rw [ite_eq_left ⟨hall, rfl⟩] at hcoef
    simp at hcoef
  · intro σ _ hσ
    rw [ite_eq_right, smul_zero]
    rintro ⟨hnn, hm⟩
    have h1 := sqWeight_sum_hExp (fun i => (hnn i).le)
    rw [hm, hW] at h1
    have := sum_sq_lt hξ hζ hσ
    have e : ∀ i, (-r i - -c i) ^ 2 = (r i - c i) ^ 2 := fun i => by ring
    have e' : ∀ i, (-r (σ i) - -c i) ^ 2 = (r (σ i) - c i) ^ 2 := fun i => by ring
    simp only [e, e'] at this
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The same for a finite linearly ordered index type. -/
theorem det_hh0_subtype_ne_zero {β : Type*} [Fintype β] [LinearOrder β] (r c : β → ℤ)
    (hr : StrictMono r) (hc : StrictMono c) (hrc : ∀ b, c b < r b) :
    (Matrix.of fun a b : β => hh0 (r a - c b)).det ≠ 0 := by
  classical
  let φ := monoEquivOfFin β (k := Fintype.card β) rfl
  have h := det_hh0_ne_zero (fun i => r (φ i)) (fun i => c (φ i)) (hr.comp φ.strictMono)
    (hc.comp φ.strictMono) (fun i => hrc _)
  have e : (Matrix.of fun i j : Fin (Fintype.card β) => hh0 (r (φ i) - c (φ j))) =
      (Matrix.of fun a b : β => hh0 (r a - c b)).submatrix φ φ := rfl
  rw [e] at h
  have h2 := Matrix.det_submatrix_equiv_self φ.toEquiv (Matrix.of fun a b : β => hh0 (r a - c b))
  exact h2 ▸ h

/-- The diagonal condition of a positive block: `c_0 < r_0` and `c_{t+1} ≤ r_t`. -/
theorem lt_of_block {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r)
    (h0 : c 0 < r 0) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) :
    ∀ i, c i < r i := by
  intro i
  refine Fin.cases h0 (fun t => ?_) i
  have := hr (Fin.castSucc_lt_succ (i := t))
  have := hint t
  omega

/-- **The `ν = 0` value of a positive block.**  Strictly increasing `r`, `c` with `c_0 < r_0` and
`c_{t+1} ≤ r_t`: `det (hh0 (r_i - c_j)) ≠ 0`. -/
theorem det_hh0_block_ne_zero {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (h0 : c 0 < r 0) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) :
    (Matrix.of fun i j : Fin (n + 1) => hh0 (r i - c j)).det ≠ 0 :=
  det_hh0_ne_zero r c hr hc (lt_of_block r c hr h0 hint)

/-- The value of the determinant of `hhMatN` at `ν = 0` is the determinant with `h_0 = 0`. -/
theorem zeroN_det_hhMatN {α : Type*} [Fintype α] [DecidableEq α] (rv cv : α → ℕ) :
    zeroN (hhMatN rv cv).det =
      (Matrix.of fun i j : α => hh0 ((rv i : ℤ) - (cv j : ℤ))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hhMatN, zeroN_hhN]

/-- **A positive block has a determinant not divisible by `ν`** (and nonzero). -/
theorem not_nu_dvd_det_hhMatN {n : ℕ} (rv cv : Fin (n + 1) → ℕ)
    (hr : StrictMono rv) (hc : StrictMono cv) (h0 : cv 0 < rv 0)
    (hint : ∀ t : Fin n, cv t.succ ≤ rv t.castSucc) : ¬ nu ∣ (hhMatN rv cv).det := by
  rw [nu_dvd_iff, zeroN_det_hhMatN]
  exact det_hh0_block_ne_zero (fun i => (rv i : ℤ)) (fun i => (cv i : ℤ))
    (fun i j hij => by simpa using hr hij) (fun i j hij => by simpa using hc hij)
    (by exact_mod_cast h0) (fun t => by exact_mod_cast hint t)

theorem det_hhMatN_ne_zero {n : ℕ} (rv cv : Fin (n + 1) → ℕ)
    (hr : StrictMono rv) (hc : StrictMono cv) (h0 : cv 0 < rv 0)
    (hint : ∀ t : Fin n, cv t.succ ≤ rv t.castSucc) : (hhMatN rv cv).det ≠ 0 := fun h =>
  not_nu_dvd_det_hhMatN rv cv hr hc h0 hint (h ▸ dvd_zero _)

end SkewRestorationClock.Ribbon.Homog
