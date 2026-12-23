/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeContactGeneral

/-!
# The probe form of the grid unknowns, with the probe on a larger board

`grid_unknowns_coarse_of_probe'` takes the profile of the grid and the probe on one board of size
`d + 1 = M p`.  A probe of `M` blocks has top `M p + w`, so its inverse cannot live on that board.
Here the grid keeps the board `d + 1 = M p` while the probe lives on a board of size `d₀ + 1 ≥ M p`.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

/-- **The probe form of the coarse-only grid unknowns, the probe on a board of size `d₀ + 1`.** -/
theorem grid_unknowns_coarse_of_probe₀ {δ : K → K} (hδ : IsDer δ) {D d d₀ : ℕ}
    {I1 C1 J1 D1 I0 C0 : Type*} [Fintype I1] [Fintype C1] [Fintype J1] [Fintype D1] [Fintype I0]
    [Fintype C0] [DecidableEq I1] [DecidableEq C1] [DecidableEq J1] [DecidableEq D1]
    [DecidableEq I0] [DecidableEq C0] (raw : ℕ → K)
    (rows : I1 ↪ Fin (D + 1)) (cols : C1 ↪ Fin (D + 1)) (B : Matrix C1 I1 K)
    (hAB : (Shields.toeplitzLower raw (D + 1)).submatrix rows cols * B = 1)
    (rows' : J1 ↪ Fin (d + 1)) (cols' : D1 ↪ Fin (d + 1)) (B' : Matrix D1 J1 K)
    (hAB' : (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' = 1)
    (hdD : d ≤ D) (hr1 : ∀ j, ∃ i, (rows i).val = (rows' j).val)
    (hc2 : ∀ i, (cols i).val ≤ d → ∃ j, (cols' j).val = (cols i).val)
    (hzero' : 0 ∉ Set.range cols')
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols' → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows' r).val = j * p + i)
    (hdd₀ : M * p ≤ d₀ + 1) (rows₀ : I0 ↪ Fin (d₀ + 1)) (cols₀ : C0 ↪ Fin (d₀ + 1))
    (B₀ : Matrix C0 I0 K)
    (hAB₀ : (Shields.toeplitzLower raw (d₀ + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hzero₀ : 0 ∉ Set.range cols₀)
    (hcol₀ : ∀ k : Fin (d₀ + 1), k ∈ Set.range cols₀ → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow₀ : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows₀ r).val = j * p + i)
    (hlow : ∀ r, r < p → δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d₀ + 1))
      (Pi.single 0 1)) r) = 0)
    (hlowprod : ∀ r, r < p → δ (rawProdCoeff raw (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d₀ + 1))
      (Pi.single 0 1))) r) = 0)
    (hcolc : ∀ j r, (j, r) ∈ absentColumns p M C cols' → ∀ m, 1 ≤ m → m ≤ j →
      δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
        (Shields.toeplitzLower raw (d₀ + 1)) (Pi.single 0 1)) (m * p + r)) = 0)
    (hterm : ∀ j r, (j, r) ∈ extraRows p M I rows' → ∀ m, 1 ≤ m → m ≤ j →
      ¬ (∃ i, (rows₀ i).val = m * p + r) →
      δ (rawProdCoeff raw (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d₀ + 1))
        (Pi.single 0 1))) (m * p + r)) = 0) :
    ∃ U : ℕ → K, U 0 = 1 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (D + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k *
          shiftSeq (k * p) (columnCoefficients (creationColumn
            (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d₀ + 1))
            (Pi.single 0 1))) n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  have hMp : M * p ≤ d₀ + 1 := hdd₀
  have hg₀ := profile_isSolution raw rows₀ cols₀ B₀ hAB₀ hMp hI hcol₀ hrow₀
  have h0 := creation_const_one raw rows₀ cols₀ B₀ hzero₀
  have hmem1 : ∀ j r, (j, r) ∈ absentColumns p M C cols' → j < M ∧ r < p ∧ j * p + r ≠ 0 :=
    fun j r h => by
      simp only [absentColumns, mem_filter, mem_product, mem_range] at h
      exact ⟨h.1.1, h.1.2, h.2.1⟩
  have hmem2 : ∀ j r, (j, r) ∈ extraRows p M I rows' → j < M ∧ r < p := fun j r h => by
    simp only [extraRows, mem_filter, mem_product, mem_range] at h
    exact h.1
  obtain ⟨hc, hd⟩ := probe_contact_values' hδ raw rows₀ cols₀ B₀ hAB₀ hMp hmem1 hmem2 _ rfl hlow
    hlowprod hcolc hterm
  exact grid_unknowns_coarse_of_cut hδ raw rows cols B hAB rows' cols' B' hAB' hBA' hdD hr1 hc2
    hzero' hp hM hdM hI hC hA hcol hrow hg₀ h0 hc hd


end Rational

end SkewRestorationBash
