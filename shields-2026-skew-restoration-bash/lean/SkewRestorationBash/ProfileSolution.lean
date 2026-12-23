/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicModule
import SkewRestorationBash.ContactFunctional
import SkewRestorationBash.PhysicalRawShift

/-!
# The coframe of an actual profile solves the directional equations

The creation column `g = e_0 + P H e_0` of an invertible embedded profile is supported on the
retained columns and the zero coordinate, and `H g` vanishes on the retained rows.  If every
retained column in the first `M` periods lies on the grid or in a fixed residue list `C`, and
every period of the first `M` retains the rows `jp + i`, `i ∈ I`, then `g` solves the directional
equations of the periodic module over `M` complete periods.  With the invertibility of the
first-window matrix this gives `g = γ U(z^p)` below `M p`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace PeriodicModule

variable {K : Type*} [CommRing K]

/-- The row equation of the Toeplitz matrix is the coefficient of the product. -/
theorem toeplitz_mulVec_eq_rawProdCoeff {d : ℕ} (raw : ℕ → K) (g : Fin (d + 1) → K) {n : ℕ}
    (hn : n ≤ d) :
    (Shields.toeplitzLower raw (d + 1) *ᵥ g) ⟨n, Nat.lt_succ_of_le hn⟩ =
      rawProdCoeff raw (columnCoefficients g) n := by
  simp only [Matrix.mulVec, dotProduct, Shields.toeplitzLower_apply]
  rw [rawProdCoeff]
  have h1 : ∑ j : Fin (d + 1),
      (if (j : ℕ) ≤ n then raw (n - j) else 0) * g j =
      ∑ k ∈ Finset.range (d + 1),
        (if k ≤ n then raw (n - k) else 0) * columnCoefficients g k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (if k ≤ n then raw (n - k) else 0) *
      columnCoefficients g k) (d + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [columnCoefficients, j.isLt]
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (d + 1),
      (if k ≤ n then raw (n - k) else 0) * columnCoefficients g k =
      ∑ k ∈ Finset.range (n + 1),
        (if k ≤ n then raw (n - k) else 0) * columnCoefficients g k := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
    have : ¬ k ≤ n := by
      simp only [Finset.mem_range] at hk'; omega
    simp [this]
  rw [h2]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k ≤ n := by simp only [Finset.mem_range] at hk; omega
  simp [this]

/-- The coframe of an invertible embedded profile solves the directional equations over `M`
complete periods, given the grid-or-fixed-residue support of its retained columns and the
retained rows `jp + i`. -/
theorem profile_isSolution {d : ℕ} {I' C' : Type*} [Fintype I'] [Fintype C'] [DecidableEq I']
    [DecidableEq C'] (raw : ℕ → K) (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1))
    (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hMp : M * p ≤ d + 1) (hI : ∀ i ∈ I, i < p)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i) :
    IsSolution p I C raw M
      (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows cols B) (Shields.toeplitzLower raw (d + 1))
        (Pi.single 0 1))) := by
  set H := Shields.toeplitzLower raw (d + 1) with hH
  set g := creationColumn (embeddedNegativeInverse rows cols B) H
    (Pi.single 0 1 : Fin (d + 1) → K) with hg
  refine ⟨?_, ?_⟩
  · intro n hn hdvd hmod
    have hnd : n < d + 1 := lt_of_lt_of_le hn hMp
    simp only [columnCoefficients, hnd, dif_pos]
    by_contra hne
    have hmem : (⟨n, hnd⟩ : Fin (d + 1)) ∈ Set.range cols := by
      by_contra hnot
      have h0 := Contact.embedded_apply_eq_zero rows cols B (H *ᵥ (Pi.single 0 1 : Fin (d + 1) → K))
        hnot
      have hz : g ⟨n, hnd⟩ = (Pi.single 0 1 : Fin (d + 1) → K) ⟨n, hnd⟩ := by
        rw [hg, creationColumn, Pi.add_apply, h0, add_zero]
      by_cases hn0 : n = 0
      · exact hdvd (hn0 ▸ dvd_zero p)
      · apply hne
        rw [hz]
        simp [Pi.single_apply, Fin.ext_iff, hn0]
    rcases hcol ⟨n, hnd⟩ hmem hn with h | h
    · exact hdvd (Nat.dvd_of_mod_eq_zero h)
    · exact hmod h
  · intro j hj i hi
    have hip := hI i hi
    have hle : j * p + i < M * p := by nlinarith
    have hnd : j * p + i ≤ d := by omega
    rw [← toeplitz_mulVec_eq_rawProdCoeff raw g hnd]
    obtain ⟨r, hr⟩ := hrow j hj i hi
    have h := creation_column_on_retained_rows rows cols H B (Pi.single 0 1) hAB
    have := congrFun h r
    simp only [Function.comp_apply, Pi.zero_apply] at this
    have hidx : (⟨j * p + i, Nat.lt_succ_of_le hnd⟩ : Fin (d + 1)) = rows r := Fin.ext hr.symm
    rw [hidx]
    exact this

end PeriodicModule

end SkewRestorationBash
