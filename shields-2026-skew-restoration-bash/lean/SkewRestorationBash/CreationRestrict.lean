/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridRationality

/-!
# Restriction of a creation column to a true cut

If the rows and columns of a profile at most `d` form an invertible profile of their own (a true
cut after `d`), the creation column of the full profile agrees on `[0, d]` with the creation
column of that truncation.  Both are supported on the retained columns and the zero coordinate,
and both are killed by the raw Toeplitz matrix on the retained rows at most `d`, which only see
coefficients at most `d`; the difference is therefore a vector supported on the truncated columns
and killed on its rows, hence zero.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

theorem creation_restrict {D d : ℕ} (hdD : d ≤ D) {I' C' J D' : Type*} [Fintype I'] [Fintype C']
    [Fintype J] [Fintype D'] [DecidableEq I'] [DecidableEq C'] [DecidableEq J] [DecidableEq D']
    (raw : ℕ → K) (rows : I' ↪ Fin (D + 1)) (cols : C' ↪ Fin (D + 1)) (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (D + 1)).submatrix rows cols * B = 1)
    (rows' : J ↪ Fin (d + 1)) (cols' : D' ↪ Fin (d + 1)) (B' : Matrix D' J K)
    (hAB' : (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' = 1)
    (hr1 : ∀ j, ∃ i, (rows i).val = (rows' j).val)
    (hc2 : ∀ i, (cols i).val ≤ d → ∃ j, (cols' j).val = (cols i).val) :
    ∀ k, k ≤ d →
      columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (D + 1)) (Pi.single 0 1)) k =
      columnCoefficients (creationColumn (embeddedNegativeInverse rows' cols' B')
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) k := by
  set gF := creationColumn (embeddedNegativeInverse rows cols B)
    (Shields.toeplitzLower raw (D + 1)) (Pi.single 0 1) with hgF
  set gT := creationColumn (embeddedNegativeInverse rows' cols' B')
    (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1) with hgT
  set x : Fin (d + 1) → K := fun i => gF ⟨i.val, by omega⟩ - gT i with hx
  have hsupp : ∀ i : Fin (d + 1), i ∉ Set.range cols' → x i = 0 := by
    intro i hi
    have hiF : (⟨i.val, by omega⟩ : Fin (D + 1)) ∉ Set.range cols := by
      rintro ⟨a, ha⟩
      have hle : (cols a).val ≤ d := by rw [ha]; exact Nat.lt_succ_iff.mp i.isLt
      obtain ⟨j, hj⟩ := hc2 a hle
      exact hi ⟨j, Fin.ext (by rw [hj, ha])⟩
    have h1 := Contact.embedded_apply_eq_zero rows cols B
      ((Shields.toeplitzLower raw (D + 1)) *ᵥ (Pi.single 0 1 : Fin (D + 1) → K)) hiF
    have h2 := Contact.embedded_apply_eq_zero rows' cols' B'
      ((Shields.toeplitzLower raw (d + 1)) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K)) hi
    simp only [hx, hgF, hgT, creationColumn, Pi.add_apply, h1, h2, add_zero]
    by_cases h0 : i.val = 0
    · have e1 : (⟨i.val, by omega⟩ : Fin (D + 1)) = 0 := Fin.ext h0
      have e2 : i = 0 := Fin.ext h0
      rw [e1, e2]; simp
    · have e1 : (⟨i.val, by omega⟩ : Fin (D + 1)) ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have e2 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne e1, Pi.single_eq_of_ne e2]; simp
  have hrow : ∀ j : J, (Shields.toeplitzLower raw (d + 1) *ᵥ x) (rows' j) = 0 := by
    intro j
    have hnd : (rows' j).val ≤ d := Nat.lt_succ_iff.mp (rows' j).isLt
    have hidx : rows' j = (⟨(rows' j).val, Nat.lt_succ_of_le hnd⟩ : Fin (d + 1)) := Fin.ext rfl
    rw [hidx, toeplitz_mulVec_eq_rawProdCoeff raw x hnd]
    obtain ⟨i, hi⟩ := hr1 j
    have hF := creation_product_zero_on_rows raw cols rows B hAB (n := (rows' j).val)
      (by omega) ⟨i, hi⟩
    have hT := creation_product_zero_on_rows raw cols' rows' B' hAB' hnd ⟨j, rfl⟩
    have hcc : rawProdCoeff raw (columnCoefficients x) (rows' j).val =
        rawProdCoeff raw (columnCoefficients gF) (rows' j).val -
          rawProdCoeff raw (columnCoefficients gT) (rows' j).val := by
      unfold rawProdCoeff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ d := by have := mem_range.mp hk; omega
      have e1 : columnCoefficients x k = columnCoefficients gF k - columnCoefficients gT k := by
        simp [columnCoefficients, Nat.lt_succ_of_le hk', Nat.lt_succ_of_le (hk'.trans hdD), hx]
      rw [e1, mul_sub]
    rw [hcc, hF, hT, sub_zero]
  have hxz : x = 0 := by
    have hrestr : ((Shields.toeplitzLower raw (d + 1)).submatrix rows' cols') *ᵥ (x ∘ cols') = 0 := by
      funext r'
      have h := hrow r'
      rw [Matrix.mulVec, dotProduct] at h
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
      refine Fintype.sum_of_injective cols' cols'.injective
        (fun c => (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' r' c * (x ∘ cols') c)
        (fun i => Shields.toeplitzLower raw (d + 1) (rows' r') i * x i) ?_ ?_
      · intro i hi; rw [hsupp i hi, mul_zero]
      · intro c; rfl
    have hxc : x ∘ cols' = 0 := by
      have := congrArg (fun y => B' *ᵥ y) hrestr
      simpa [Matrix.mulVec_mulVec, hBA'] using this
    funext i
    by_cases hi : i ∈ Set.range cols'
    · obtain ⟨c, rfl⟩ := hi
      exact congrFun hxc c
    · exact hsupp i hi
  intro k hk
  have := congrFun hxz ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [hx, Pi.zero_apply] at this
  simp [columnCoefficients, Nat.lt_succ_of_le hk, Nat.lt_succ_of_le (hk.trans hdD),
    sub_eq_zero.mp this]

end Rational

end SkewRestorationBash
