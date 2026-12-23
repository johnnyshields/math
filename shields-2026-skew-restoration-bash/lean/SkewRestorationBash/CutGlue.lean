/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CreationRestrict
import SkewRestorationBash.GeneralMarkReference

/-!
# Coarse-only grid unknowns of a profile with a cut at `M p`

A profile on a larger ambient range, with a true cut at `M p` (the rows and columns below `M p`
form an invertible block of their own), has the same creation coefficients below `M p` as that
block.  The grid unknowns of the block are constants of any derivation killing the contact
functionals of the probe, so the grid quotient of the larger profile, which is read off its
coefficients below `M p`, has the same property.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

/-- **Coarse-only grid quotient of a profile with a cut at `M p`.**  `(rows, cols, B)` is an
embedded profile on `[0, D]` with `H.sub * B = 1`; `(rows', cols', B')` is its truncation to
`[0, M p - 1]` with both inverse laws, no column at zero, and the module shape; every row of the
truncation is a row of the profile and every column of the profile below `M p` is a column of the
truncation.  If a derivation kills the contact functionals of the probe, the coefficients of the
profile's coframe below `M p` are `g₀ · U(z^p)` with every `U_k` killed by it. -/
theorem grid_unknowns_coarse_of_cut {δ : K → K} (hδ : IsDer δ) {D d : ℕ} {I1 C1 J1 D1 : Type*}
    [Fintype I1] [Fintype C1] [Fintype J1] [Fintype D1] [DecidableEq I1] [DecidableEq C1]
    [DecidableEq J1] [DecidableEq D1] (raw : ℕ → K)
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
    {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (hc : ∀ j r, (j, r) ∈ absentColumns p M C cols' → ∀ m, m ≤ j → δ (g₀ (m * p + r)) = 0)
    (hd : ∀ j r, (j, r) ∈ extraRows p M I rows' → ∀ m, m ≤ j →
      δ (rawProdCoeff raw g₀ (m * p + r)) = 0) :
    ∃ U : ℕ → K, U 0 = 1 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (D + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  have hg0 := creation_const_one raw rows' cols' B' hzero'
  have hδ0 : δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows' cols' B')
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0) = 0 := by
    rw [hg0]; exact hδ.one
  obtain ⟨U, hU0, hU, hUδ⟩ := grid_unknowns_coarse_contact hδ raw rows' cols' B' hAB' hBA' hp hM
    hdM hI hC hA hcol hrow hg₀ h0 hc hd hδ0
  refine ⟨U, hU0.trans hg0, fun n hn => ?_, hUδ⟩
  rw [creation_restrict hdD raw rows cols B hAB rows' cols' B' hAB' hBA' hr1 hc2 n
    (by omega)]
  exact hU n hn

end Rational

end SkewRestorationBash
