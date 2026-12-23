-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/PivotLow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/PivotLow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/PivotLow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageTop
import SkewRibbonPeriod.Aligned.Specialize
import SkewRibbonPeriod.Aligned.RenameCoprime

/-!
# A pivot-free cofactor of a pivot image is low

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the step
"the leading selected-monomial coefficient of `Φ(P)` is a nonzero rational coefficient of `P` times
a product of the `c_j`, hence is low".

Let `y_j = c_j h_{jp+w} + d_j` with `c_j ≠ 0` below `p` and `d_j` below the pivot `h_{jp+w}`.  If
`aeval y P · g = e · f` with `P ≠ 0`, `g ≠ 0` below `p`, and `f` free of every pivot, then `f`
divides a nonzero polynomial below `p`, so `f` is itself below `p`.  The selected pivots are taken
from the largest down: differentiating in the top pivot `h_{R'p+w}` as often as `P` allows in
`h_{R'}` replaces `P` by a nonzero polynomial of smaller generator span and multiplies `g` by a
power of `c_{R'}`, while `f` passes through unchanged.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- A partial derivative does not raise the degree in any generator. -/
theorem degreeOf_pderiv_le (i j : ℕ+) (f : Lambda) : degreeOf j (pderiv i f) ≤ degreeOf j f := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : f.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => hm (by simp [h])
  have := monomial_le_degreeOf j (mem_support_iff.2 h1)
  simp only [Finsupp.add_apply] at this
  omega

/-- A partial derivative lowers the degree in its own generator. -/
theorem degreeOf_pderiv_self_le (i : ℕ+) (f : Lambda) :
    degreeOf i (pderiv i f) ≤ degreeOf i f - 1 := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : f.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => hm (by simp [h])
  have := monomial_le_degreeOf i (mem_support_iff.2 h1)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

/-- Partial derivatives preserve a support condition. -/
theorem pderiv_mem_supported {i : ℕ+} {T : Set ℕ+} {f : Lambda} (hf : f ∈ supported ℚ T) :
    pderiv i f ∈ supported ℚ T := by
  rw [mem_supported] at hf ⊢
  intro k hk
  apply hf
  have hk' := mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 hk)
  exact Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 fun h0 =>
    hk' (Nat.le_zero.1 (h0 ▸ degreeOf_pderiv_le i k f)))

theorem iterate_pderiv_mem_supported {i : ℕ+} {T : Set ℕ+} (n : ℕ) {f : Lambda}
    (hf : f ∈ supported ℚ T) : (pderiv i)^[n] f ∈ supported ℚ T := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pderiv_mem_supported ih

theorem degreeOf_iterate_pderiv_le (i j : ℕ+) (n : ℕ) (f : Lambda) :
    degreeOf j ((pderiv i)^[n] f) ≤ degreeOf j f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (degreeOf_pderiv_le i j _).trans ih

/-- Enough partial derivatives in one generator kill a polynomial. -/
theorem iterate_pderiv_eq_zero (i : ℕ+) (f : Lambda) :
    (pderiv i)^[degreeOf i f + 1] f = 0 := by
  have hdeg : ∀ n, degreeOf i ((pderiv i)^[n] f) ≤ degreeOf i f - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := degreeOf_pderiv_self_le i ((pderiv i)^[n] f)
      omega
  rw [Function.iterate_succ_apply']
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  have := hdeg (degreeOf i f)
  omega

/-- Partial derivatives pass a factor free of the variable. -/
theorem iterate_pderiv_mul_free {i : ℕ+} {g : Lambda} (hg : pderiv i g = 0) (n : ℕ) (a : Lambda) :
    (pderiv i)^[n] (a * g) = (pderiv i)^[n] a * g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz, hg]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring

theorem notMem_vars_of_mem_supported' {f : Lambda} {T : Set ℕ+} (hf : f ∈ supported ℚ T)
    {k : ℕ+} (hk : k ∉ T) : k ∉ f.vars := fun h => hk (mem_supported.1 hf (Finset.mem_coe.2 h))

section Pivot

variable {p : ℕ+} {w : ℕ} {c d : ℕ+ → Lambda}

/-- A polynomial below the period is free of every pivot. -/
theorem pderiv_pv_low {g : Lambda} (hg : g ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p}) (j : ℕ+) :
    pderiv (pv p w j) g = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  apply notMem_vars_of_mem_supported' hg
  have := le_pv p w j
  simp only [Set.mem_ofPred_eq, not_lt]
  omega

/-- **Chain rule at the top pivot.**  For `Q` using only `h_j` with `j ≤ R`, differentiating the
pivot image in the top pivot `h_{Rp+w}` differentiates `Q` in `h_R` and multiplies by `c_R`. -/
theorem pderiv_aeval_top (hc : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) (R : ℕ+) {Q : Lambda}
    (hQ : Q ∈ supported ℚ {k : ℕ+ | k ≤ R}) :
    pderiv (pv p w R) (aeval (fun j => c j * X (pv p w j) + d j) Q) =
      aeval (fun j => c j * X (pv p w j) + d j) (pderiv R Q) * c R := by
  rw [supported_eq_adjoin_X] at hQ
  induction hQ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hj
    have hdj : pderiv (pv p w R) (d j) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      apply notMem_vars_of_mem_supported' (hd j)
      simp only [Set.mem_ofPred_eq, not_lt]
      change ((pv p w j : ℕ+) : ℕ) ≤ ((pv p w R : ℕ+) : ℕ)
      simp only [pv_coe]
      have : (j : ℕ) ≤ R := hj
      nlinarith
    rw [aeval_X, map_add, Derivation.leibniz, pderiv_pv_low (hc j), hdj]
    rcases hj.lt_or_eq with hlt | rfl
    · have hne : pv p w j ≠ pv p w R := fun h => (ne_of_lt hlt) (pv_injective p w h)
      rw [pderiv_X_of_ne hne, pderiv_X_of_ne (ne_of_lt hlt)]
      simp
    · rw [pderiv_X_self, pderiv_X_self]
      simp
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_mul]
  | mul x y _ _ hx hy =>
    rw [map_mul, Derivation.leibniz, hx, hy, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul]
    ring

theorem iterate_pderiv_aeval_top (hc : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) (R : ℕ+) {Q : Lambda}
    (hQ : Q ∈ supported ℚ {k : ℕ+ | k ≤ R}) (n : ℕ) :
    (pderiv (pv p w R))^[n] (aeval (fun j => c j * X (pv p w j) + d j) Q) =
      aeval (fun j => c j * X (pv p w j) + d j) ((pderiv R)^[n] Q) * c R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz,
      pderiv_pv_low (Subalgebra.pow_mem _ (hc R) n),
      pderiv_aeval_top hc hd R (iterate_pderiv_mem_supported n hQ),
      Function.iterate_succ_apply']
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring

/-- **Pivot-free cofactors divide a low polynomial.**  If `aeval y P · g = e · f` with `P ≠ 0`,
`g ≠ 0` below `p`, and `f` free of every pivot, then `f` divides a nonzero polynomial below `p`. -/
theorem exists_low_multiple (hc0 : ∀ j, c j ≠ 0)
    (hc : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) :
    ∀ (n : ℕ) (P g e f : Lambda), genSpan P ≤ n → P ≠ 0 → g ≠ 0 →
      g ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p} → (∀ j, degreeOf (pv p w j) f = 0) →
      aeval (fun j => c j * X (pv p w j) + d j) P * g = e * f →
      ∃ g', g' ≠ 0 ∧ g' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p} ∧ f ∣ g' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P g e f hPn hP0 hg0 hg hf hid
  by_cases hv : P.vars.Nonempty
  · obtain ⟨R', hd1, hab⟩ := exists_top_index hv
    have hPs : P ∈ supported ℚ {k : ℕ+ | k ≤ R'} := by
      rw [mem_supported]
      intro k hk
      have hk' := mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 hk)
      simp only [Set.mem_ofPred_eq]
      by_contra hlt
      exact hk' (hab k (not_le.1 hlt))
    have hex : ∃ m, (pderiv R')^[m + 1] P = 0 := ⟨_, iterate_pderiv_eq_zero R' P⟩
    classical
    set n₀ := Nat.find hex with hn₀
    set Q := (pderiv R')^[n₀] P with hQ
    have hQ0 : Q ≠ 0 := by
      rcases Nat.eq_zero_or_pos n₀ with h | h
      · rw [hQ, h]; exact hP0
      · obtain ⟨m, hm⟩ : ∃ m, n₀ = m + 1 := ⟨n₀ - 1, by omega⟩
        have := Nat.find_min hex (show m < n₀ by omega)
        rw [hQ, hm]
        exact this
    have hQd : pderiv R' Q = 0 := by
      have := Nat.find_spec hex
      rw [← hn₀, Function.iterate_succ_apply'] at this
      exact this
    have hQR : degreeOf R' Q = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hQd
    have hQspan : genSpan Q < R' := by
      have hR1 : 1 ≤ (R' : ℕ) := R'.pos
      refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.sub_lt R'.pos one_pos)
      have hk' := mem_vars_iff_degreeOf_ne_zero.1 hk
      have hkP : degreeOf k P ≠ 0 := fun h0 =>
        hk' (Nat.le_zero.1 (h0 ▸ degreeOf_iterate_pderiv_le R' k n₀ P))
      have hkle : k ≤ R' := by
        by_contra hlt
        exact hkP (hab k (not_le.1 hlt))
      have hkne : k ≠ R' := by
        rintro rfl
        exact hk' hQR
      have : (k : ℕ) < R' := lt_of_le_of_ne (PNat.coe_le_coe _ _ |>.2 hkle)
        (fun h => hkne (PNat.eq h))
      omega
    have hRP : (R' : ℕ) ≤ genSpan P :=
      le_genSpan (mem_vars_iff_degreeOf_ne_zero.2 (by omega))
    -- differentiate the identity `n₀` times in the top pivot
    have hfd : pderiv (pv p w R') f = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      exact hf R'
    have hid' := congrArg (pderiv (pv p w R'))^[n₀] hid
    rw [iterate_pderiv_mul_free (pderiv_pv_low hg R'), iterate_pderiv_mul_free hfd,
      iterate_pderiv_aeval_top hc hd R' hPs] at hid'
    have hg'0 : c R' ^ n₀ * g ≠ 0 := mul_ne_zero (pow_ne_zero _ (hc0 R')) hg0
    have hg's : c R' ^ n₀ * g ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p} :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hc R') _) hg
    exact ih (genSpan Q) (by omega) Q _ _ f le_rfl hQ0 hg'0 hg's hf
      (by rw [← hid', ← hQ]; ring)
  · rw [Finset.not_nonempty_iff_eq_empty, vars_eq_empty_iff_eq_C] at hv
    refine ⟨P * g, mul_ne_zero hP0 hg0, ?_, ?_⟩
    · rw [hv]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hg
    · refine ⟨e, ?_⟩
      have : aeval (fun j => c j * X (pv p w j) + d j) P = P := by rw [hv, aeval_C]; rfl
      rw [← this, hid, mul_comm]

/-- A divisor of a nonzero low polynomial is low. -/
theorem mem_supported_of_dvd {f g : Lambda} {T : Set ℕ+} (hg0 : g ≠ 0)
    (hg : g ∈ supported ℚ T) (hfg : f ∣ g) : f ∈ supported ℚ T := by
  obtain ⟨h, rfl⟩ := hfg
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hg0
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hg0
  rw [mem_supported] at hg ⊢
  exact fun k hk => hg (Finset.mem_coe.2 (vars_subset_of_mul hf0 hh0 (Finset.mem_coe.1 hk)))

/-- **The pivot-free cofactor is low.** -/
theorem cofactor_low (hc0 : ∀ j, c j ≠ 0)
    (hc : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) {P e f : Lambda} (hP0 : P ≠ 0)
    (hf : ∀ j, degreeOf (pv p w j) f = 0)
    (hid : aeval (fun j => c j * X (pv p w j) + d j) P = e * f) :
    f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p} := by
  obtain ⟨g', hg'0, hg', hdvd⟩ := exists_low_multiple hc0 hc hd (genSpan P) P 1 e f le_rfl hP0
    one_ne_zero (Subalgebra.one_mem _) hf (by rw [mul_one, hid])
  exact mem_supported_of_dvd hg'0 hg' hdvd

end Pivot

end SkewRibbonPeriod
