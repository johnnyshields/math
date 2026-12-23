/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CutGlue
import SkewRestorationBash.ProfileSolution

/-!
# The coarse-only contact values of a native row probe

The hypotheses `hc`, `hd` of `grid_unknowns_coarse_of_cut` ask a derivation to kill the probe
functionals at the contact positions.  They split into four cases, three of which are structural
and one a constant of the native low field:

* a position `m p + r` with `m ≥ 1` where the probe retains no column has coefficient zero;
* a position where the probe retains a row has product with the raw series zero;
* a low position `r < p` has a coefficient and a product that are low-field constants;
* the terminal residual of the probe at a position where it retains no row is the monic response,
  a constant of the protected spectator.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

/-- **Contact values of a probe.**  The probe is the embedded profile `(rows₀, cols₀, B₀)` with
`0` not a column.  `hlow` and `hlowprod` are the low-field constancy of its coefficients and of its
products with the raw series below `p`; `hterm` is the constancy of its product with the raw series
at a position where it retains no row; `hnocol` is the common-windows input, that the probe retains
no column at the positive-grid copies of an absent column of the profile. -/
theorem probe_contact_values {δ : K → K} (hδ : IsDer δ) {d : ℕ} {I0 C0 : Type*} [Fintype I0]
    [Fintype C0] [DecidableEq I0] [DecidableEq C0] (raw : ℕ → K)
    (rows₀ : I0 ↪ Fin (d + 1)) (cols₀ : C0 ↪ Fin (d + 1)) (B₀ : Matrix C0 I0 K)
    (hAB₀ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    {p M : ℕ} (hMp : M * p ≤ d + 1) {Ab Er : Finset (ℕ × ℕ)}
    (hAb : ∀ j r, (j, r) ∈ Ab → j < M ∧ r < p ∧ j * p + r ≠ 0)
    (hEr : ∀ j r, (j, r) ∈ Er → j < M ∧ r < p)
    (g₀ : ℕ → K)
    (hg₀ : g₀ = columnCoefficients (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)))
    (hlow : ∀ r, r < p → δ (g₀ r) = 0)
    (hlowprod : ∀ r, r < p → δ (rawProdCoeff raw g₀ r) = 0)
    (hnocol : ∀ j r, (j, r) ∈ Ab → ∀ m, 1 ≤ m → m ≤ j → ¬ ∃ c, (cols₀ c).val = m * p + r)
    (hterm : ∀ j r, (j, r) ∈ Er → ∀ m, 1 ≤ m → m ≤ j → ¬ (∃ i, (rows₀ i).val = m * p + r) →
      δ (rawProdCoeff raw g₀ (m * p + r)) = 0) :
    (∀ j r, (j, r) ∈ Ab → ∀ m, m ≤ j → δ (g₀ (m * p + r)) = 0) ∧
      (∀ j r, (j, r) ∈ Er → ∀ m, m ≤ j → δ (rawProdCoeff raw g₀ (m * p + r)) = 0) := by
  subst hg₀
  constructor
  · intro j r hjr m hm
    obtain ⟨hj, hr, hne⟩ := hAb j r hjr
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simpa using hlow r hr
    · have hlt : m * p + r < d + 1 := by
        have : m * p + r < M * p := by nlinarith
        omega
      have hpos : 0 < m * p := Nat.mul_pos hm1 (by omega)
      have hz := creation_zero_off_columns raw cols₀ rows₀ B₀ hlt (by omega)
        (hnocol j r hjr m hm1 hm)
      rw [hz]; exact hδ.zero
  · intro j r hjr m hm
    obtain ⟨hj, hr⟩ := hEr j r hjr
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simpa using hlowprod r hr
    · have hlt : m * p + r < d + 1 := by
        have : m * p + r < M * p := by nlinarith
        omega
      by_cases hrow : ∃ i, (rows₀ i).val = m * p + r
      · rw [creation_product_zero_on_rows raw cols₀ rows₀ B₀ hAB₀ (by omega) hrow]
        exact hδ.zero
      · exact hterm j r hjr m hm1 hm hrow

/-- **Coarse-only grid quotient of a profile with a cut at `M p`, against a native row probe.**
Everything `grid_unknowns_coarse_of_cut` asks of the probe is supplied by the probe itself: it is
the embedded invertible profile `(rows₀, cols₀, B₀)` on `[0, d]` with `d + 1 = M p`, shaped as the
periodic module requires, and the four contact constancies of `probe_contact_values` replace the
abstract hypotheses on the functionals.  The remaining inputs are named: `hlow`, `hlowprod`
(low-field constancy below `p`), `hterm` (the monic response is a constant of the spectator) and
`hnocol` (the common-windows word input). -/
theorem grid_unknowns_coarse_of_probe {δ : K → K} (hδ : IsDer δ) {D d : ℕ}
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
    (rows₀ : I0 ↪ Fin (d + 1)) (cols₀ : C0 ↪ Fin (d + 1)) (B₀ : Matrix C0 I0 K)
    (hAB₀ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hzero₀ : 0 ∉ Set.range cols₀)
    (hcol₀ : ∀ k : Fin (d + 1), k ∈ Set.range cols₀ → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow₀ : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows₀ r).val = j * p + i)
    (hlow : ∀ r, r < p → δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d + 1))
      (Pi.single 0 1)) r) = 0)
    (hlowprod : ∀ r, r < p → δ (rawProdCoeff raw (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d + 1))
      (Pi.single 0 1))) r) = 0)
    (hnocol : ∀ j r, (j, r) ∈ absentColumns p M C cols' → ∀ m, 1 ≤ m → m ≤ j →
      ¬ ∃ c, (cols₀ c).val = m * p + r)
    (hterm : ∀ j r, (j, r) ∈ extraRows p M I rows' → ∀ m, 1 ≤ m → m ≤ j →
      ¬ (∃ i, (rows₀ i).val = m * p + r) →
      δ (rawProdCoeff raw (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d + 1))
        (Pi.single 0 1))) (m * p + r)) = 0) :
    ∃ U : ℕ → K, U 0 = 1 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (D + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k *
          shiftSeq (k * p) (columnCoefficients (creationColumn
            (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower raw (d + 1))
            (Pi.single 0 1))) n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  have hMp : M * p ≤ d + 1 := hdM ▸ le_rfl
  have hg₀ := profile_isSolution raw rows₀ cols₀ B₀ hAB₀ hMp hI hcol₀ hrow₀
  have h0 := creation_const_one raw rows₀ cols₀ B₀ hzero₀
  have hmem1 : ∀ j r, (j, r) ∈ absentColumns p M C cols' → j < M ∧ r < p ∧ j * p + r ≠ 0 :=
    fun j r h => by
      simp only [absentColumns, mem_filter, mem_product, mem_range] at h
      exact ⟨h.1.1, h.1.2, h.2.1⟩
  have hmem2 : ∀ j r, (j, r) ∈ extraRows p M I rows' → j < M ∧ r < p := fun j r h => by
    simp only [extraRows, mem_filter, mem_product, mem_range] at h
    exact h.1
  obtain ⟨hc, hd⟩ := probe_contact_values hδ raw rows₀ cols₀ B₀ hAB₀ hMp hmem1 hmem2 _ rfl hlow
    hlowprod hnocol hterm
  exact grid_unknowns_coarse_of_cut hδ raw rows cols B hAB rows' cols' B' hAB' hBA' hdD hr1 hc2
    hzero' hp hM hdM hI hC hA hcol hrow hg₀ h0 hc hd

/-- The `Fin`-indexed form of the low coefficient constancy gives the sequence form `hlow`. -/
theorem hlow_of_fin {δ : K → K} (hδ : IsDer δ) {d p : ℕ} (hpd : p ≤ d + 1)
    (g : Fin (d + 1) → K) (h : ∀ i : Fin (d + 1), i.val < p → δ (g i) = 0) :
    ∀ r, r < p → δ (columnCoefficients g r) = 0 := by
  intro r hr
  have hrd : r < d + 1 := lt_of_lt_of_le hr hpd
  simp only [columnCoefficients, hrd, dif_pos]
  exact h ⟨r, hrd⟩ hr

end Rational

end SkewRestorationBash
