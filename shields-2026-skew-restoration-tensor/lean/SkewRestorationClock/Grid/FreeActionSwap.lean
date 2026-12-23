/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionSwap.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.FreeActionNestedUnit

/-!
# The units of two boards whose selections differ by a row exchange

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`, terminal head "by the vanishing correction and fixed monic").

`swap_padded_inverse`: if the selection `(C, I')` is that of `(C, I)` with a row `u` replaced by a row
`r ∉ I`, the padded inverses are related by `L' = L + L'_{·r} w_r`, as for one more row and column
(`nested_padded_inverse`).  `unit_diff_of_rel` is `nested_unit_diff` for any such relation, and
`swap_unit_diff` the row-exchange case: `[z^k] U_s - [z^k] U_c = - χ_c (L_s)_{k r}`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators Finset PowerSeries Matrix

section Swap

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A padded inverse of a selection with one row exchanged.** -/
theorem swap_padded_inverse {M L L' : Matrix n n R} {C I : Finset n} {u r : n}
    (hu : u ∈ I) (hr : r ∉ I) (hL : IsPaddedInverse M L C I)
    (hL' : IsPaddedInverse M L' C (insert r (I.erase u))) (c i : n) :
    L' c i = L c i + L' c r * wRow M L C r i := by
  unfold wRow
  have hru : r ∉ I.erase u := fun h => hr (Finset.mem_of_mem_erase h)
  by_cases hcC : c ∈ C
  · have key : ∀ i ∈ I, (if i ∈ I.erase u then L' c i else 0) +
        L' c r * ∑ c' ∈ C, M r c' * L c' i = L c i := by
      intro i hiI
      have h1 : ∀ c' ∈ C, ∑ j ∈ I.erase u, L' c j * M j c' + L' c r * M r c' =
          if c = c' then 1 else 0 := by
        intro c' hc'
        have := hL'.left c hcC c' hc'
        rw [Finset.sum_insert hru] at this
        linear_combination this
      have h3 : ∑ c' ∈ C, (∑ j ∈ I.erase u, L' c j * M j c' + L' c r * M r c') * L c' i =
          ∑ c' ∈ C, (if c = c' then 1 else 0) * L c' i :=
        Finset.sum_congr rfl fun c' hc' => by rw [h1 c' hc']
      have h5 : ∑ c' ∈ C, (if c = c' then (1 : R) else 0) * L c' i = L c i := by
        simp [hcC]
      have h4 : ∑ c' ∈ C, (∑ j ∈ I.erase u, L' c j * M j c' + L' c r * M r c') * L c' i =
          (if i ∈ I.erase u then L' c i else 0) + L' c r * ∑ c' ∈ C, M r c' * L c' i := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        have : ∀ j ∈ I.erase u, ∑ c' ∈ C, L' c j * M j c' * L c' i =
            if j = i then L' c j else 0 := by
          intro j hj
          have := hL.right j (Finset.mem_of_mem_erase hj) i hiI
          calc ∑ c' ∈ C, L' c j * M j c' * L c' i
              = L' c j * ∑ c' ∈ C, M j c' * L c' i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [this]; split_ifs <;> simp_all
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (I.erase u) i]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h3, h5] at h4
      exact h4.symm
    by_cases hiI : i ∈ I
    · have hk := key i hiI
      have hir : i ≠ r := fun h => hr (h ▸ hiI)
      rw [if_neg hir]
      by_cases hiu : i = u
      · subst hiu
        have h0 : L' c i = 0 := hL'.col_eq_zero c i (by
          intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hir h
          · exact (Finset.notMem_erase i I) h)
        rw [if_neg (Finset.notMem_erase i I)] at hk
        rw [h0]
        linear_combination hk
      · rw [if_pos (Finset.mem_erase.2 ⟨hiu, hiI⟩)] at hk
        linear_combination hk
    · have hL0 : L c i = 0 := hL.col_eq_zero c i hiI
      have hT : ∑ c' ∈ C, M r c' * L c' i = 0 :=
        Finset.sum_eq_zero fun c' _ => by rw [hL.col_eq_zero c' i hiI, mul_zero]
      rw [hL0, hT]
      by_cases hir : i = r
      · subst hir; simp
      · have : L' c i = 0 := hL'.col_eq_zero c i (by
          intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hir h
          · exact hiI (Finset.mem_of_mem_erase h))
        rw [this, if_neg hir]; simp
  · have h1 : L' c i = 0 := hL'.row_eq_zero c hcC i
    have h2 : L c i = 0 := hL.row_eq_zero c hcC i
    have h3 : L' c r = 0 := hL'.row_eq_zero c hcC r
    rw [h1, h2, h3]; simp

end Swap

variable {K : Type*} [Field K]

/-- **The units of two boards differ by the terminal value, given the relation of the padded
inverses.** -/
theorem unit_diff_of_rel {m S : ℕ} (hS : S ≤ m) {g : K⟦X⟧}
    {Lc : Matrix (Fin (S + 1)) (Fin (S + 1)) K} {Cc Ic : Finset (Fin (S + 1))}
    (hLc : IsPaddedInverse (mulMat S g) Lc Cc Ic)
    {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hcut : IsCut Ls (S + 1))
    {r : Fin (m + 1)} (hrS : r.val = S)
    (hA : ∀ c i, truncM S Ls c i = extM hS Lc c i +
      truncM S Ls c r * wRow (mulMat m g) (extM hS Lc) (Cc.map (castE hS)) r i)
    (k : Fin (m + 1)) (hk : k.val ≤ S) :
    coeff (k : ℕ) (unitU m Ls g) - coeff (k : ℕ) (unitU S Lc g) =
      -(coeff S (valueV S Lc g) * Ls k r) := by
  have hLe := extM_padded hS hLc
  have hkS : k.val < S + 1 := by omega
  set Le := extM hS Lc with hLedef
  set Lt := truncM S Ls with hLtdef
  set k0 : Fin (S + 1) := ⟨k, hkS⟩ with hk0
  have hkk : castE hS k0 = k := Fin.ext rfl
  have hrr : castE hS ⟨S, Nat.lt_succ_self S⟩ = r := Fin.ext (by simp [castE_val, hrS])
  -- the three coefficient identities
  have e1 : coeff (k : ℕ) (unitU m Ls g) = coeff (k : ℕ) (unitU m Lt g) := by
    rw [coeff_unitU_vec, coeff_unitU_vec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ S
    · simp [hLtdef, truncM, hk, hi]
    · have : Ls k i = 0 := by
        have := hcut k i (by omega) (by omega)
        rwa [ext_fin] at this
      simp [hLtdef, truncM, this]
  have e2 : coeff (k : ℕ) (unitU m Le g) = coeff (k : ℕ) (unitU S Lc g) := by
    have h0 := coeff_unitU_vec Le g k
    have h1 := coeff_unitU_vec Lc g k0
    rw [h0]
    have : ∑ i, Le k i * coeff (i : ℕ) g = ∑ i, Lc k0 i * coeff (i : ℕ) g := by
      rw [sum_ext hS (fun j => Le k j * coeff (j : ℕ) g)
        (fun j hj => by rw [hLedef, extM_zero_col hS Lc _ _ hj, zero_mul])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hkk, hLedef, extM_castE]
      rfl
    rw [this]
    exact h1.symm
  have e3 : ∑ i, Lt k i * coeff (i : ℕ) g = ∑ i, Le k i * coeff (i : ℕ) g +
      Lt k r * ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA k i]; ring
  have e4 : ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g =
      coeff S (valueV S Lc g) := by
    have hv : coeffVec S (valueV S Lc g) =
        coeffVec S g - mulMat S g *ᵥ (Lc *ᵥ coeffVec S g) := by
      have h1 : coeffVec S (valueV S Lc g) = mulMat S g *ᵥ coeffVec S (unitU S Lc g) := by
        rw [mulMat_mulVec]; rfl
      rw [h1]
      have h2 : coeffVec S (unitU S Lc g) = coeffVec S 1 - (Lc *ᵥ coeffVec S g) := by
        ext j; simp [unitU, coeff_ofVec_fin]
      rw [h2, Matrix.mulVec_sub, mulMat_mulVec, mul_one]
    have hS' := congrFun hv ⟨S, Nat.lt_succ_self S⟩
    simp only [coeffVec, Pi.sub_apply] at hS'
    rw [hS']
    -- the left side
    have hw1 : ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g =
        coeff S g - ∑ c' ∈ Cc.map (castE hS), mulMat m g r c' *
          (Le *ᵥ coeffVec m g) c' := by
      unfold wRow
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ r (fun i => coeff (i : ℕ) g), if_pos (Finset.mem_univ _),
        hrS]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Matrix.mulVec, dotProduct, coeffVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hw1]
    congr 1
    -- the sum over the selection is the matrix-vector product
    have hz : ∀ c' : Fin (m + 1), c' ∉ Cc.map (castE hS) → (Le *ᵥ coeffVec m g) c' = 0 := by
      intro c' hc'
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hLe.row_eq_zero c' hc' i, zero_mul]
    rw [Finset.sum_subset (Finset.subset_univ _) (fun c' _ hc' => by rw [hz c' hc', mul_zero])]
    rw [sum_ext hS (fun c' => mulMat m g r c' * (Le *ᵥ coeffVec m g) c')
      (fun j hj => by rw [extM_mulVec_zero hS Lc g j hj, mul_zero])]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := extM_mulVec hS Lc g i
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this, ← hrr, mulMat_ext]
  have e5 : Lt k r = Ls k r := by
    simp [hLtdef, truncM, hk, hrS]
  rw [e1, ← e2, coeff_unitU_vec, coeff_unitU_vec, e3, e4, e5]
  ring

/-- **The units of two boards whose selections differ by a row exchange differ by the terminal
value.** -/
theorem swap_unit_diff {m S : ℕ} (hS : S ≤ m) {g : K⟦X⟧}
    {Lc : Matrix (Fin (S + 1)) (Fin (S + 1)) K} {Cc Ic : Finset (Fin (S + 1))}
    (hLc : IsPaddedInverse (mulMat S g) Lc Cc Ic)
    {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {Cs Is : Finset (Fin (m + 1))}
    (hLs : IsPaddedInverse (mulMat m g) Ls Cs Is) (hcut : IsCut Ls (S + 1))
    {u r : Fin (m + 1)} (hu : u ∈ Ic.map (castE hS)) (hr : r ∉ Ic.map (castE hS))
    (hrS : r.val = S)
    (hC : Cs.filter (fun c => c.val ≤ S) = Cc.map (castE hS))
    (hI : Is.filter (fun i => i.val ≤ S) = insert r ((Ic.map (castE hS)).erase u))
    (k : Fin (m + 1)) (hk : k.val ≤ S) :
    coeff (k : ℕ) (unitU m Ls g) - coeff (k : ℕ) (unitU S Lc g) =
      -(coeff S (valueV S Lc g) * Ls k r) := by
  have hLe := extM_padded hS hLc
  have hLt := truncM_padded S hLs hcut
  rw [hC, hI] at hLt
  exact unit_diff_of_rel hS hLc hcut hrS (swap_padded_inverse hu hr hLe hLt) k hk

end SkewRestorationClock.Grid
