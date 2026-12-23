/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjYoung.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.ConjCount
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Complement of the beta numbers of a Young diagram

For a Young diagram `ν`, `ν.rowLen k + ν.colLen c ≠ c + k + 1` (`rowLen_add_colLen_ne`).  Consequently
the numbers `c + 1 - ν'_c` (`c = n, …, m - 1`) avoid the beta numbers `ν_k - k` (`k = 0, …, n`)
and, being strictly increasing in `c`, they are the complement of the beta numbers in `[0, m]` when
the counts agree (`decEnum_compl_eq`): the `i`-th largest element of the complement is
`m - i - ν'_{m-1-i}`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

theorem rowLen_add_colLen_ne (ν : YoungDiagram) (c k : ℕ) :
    ν.rowLen k + ν.colLen c ≠ c + k + 1 := by
  by_cases h : (k, c) ∈ ν
  · have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
    have h2 := YoungDiagram.mem_iff_lt_colLen.mp h
    omega
  · have h1 : ¬ c < ν.rowLen k := fun h' => h (YoungDiagram.mem_iff_lt_rowLen.mpr h')
    have h2 : ¬ k < ν.colLen c := fun h' => h (YoungDiagram.mem_iff_lt_colLen.mpr h')
    omega

/-- **The complement of the beta numbers of `ν`.** -/
theorem decEnum_compl_eq {n m : ℕ} (hnm : n + 1 ≤ m) (ν : YoungDiagram) (e : Fin (n + 1) → ℤ)
    (S : Finset ℕ) (hS : S = univ.image fun k => (e k).toNat) (he0 : ∀ k, 0 ≤ e k)
    (hrow : ∀ k : Fin (n + 1), (ν.rowLen k : ℤ) = e k + k) (hSsub : S ⊆ range (m + 1))
    (hcard : S.card = n + 1) (hcol : ∀ c, n ≤ c → ν.colLen c ≤ n + 1)
    (hC : (range (m + 1) \ S).card = m - n) (i : Fin (m - n)) :
    ((decEnum (range (m + 1) \ S) hC i : ℕ) : ℤ) = (m : ℤ) - i - ν.colLen (m - 1 - i) := by
  set Y : Fin (m - n) → ℕ := fun i => m - i - ν.colLen (m - 1 - i) with hY
  have hYle : ∀ i : Fin (m - n), ν.colLen (m - 1 - i) ≤ n + 1 := fun i =>
    hcol _ (by have := i.2; omega)
  have hYmono : StrictAnti Y := by
    intro i j hij
    have h1 := ν.colLen_anti (m - 1 - j) (m - 1 - i) (by omega)
    have h2 := hYle i; have h3 := hYle j
    have := i.2; have := j.2
    simp only [hY]; omega
  have hmem : ∀ i, Y i ∈ range (m + 1) \ S := by
    intro i
    have h2 := hYle i
    have hi := i.2
    rw [mem_sdiff, mem_range]
    refine ⟨by simp only [hY]; omega, fun hs => ?_⟩
    rw [hS] at hs
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hs
    have hk0 := he0 k
    have := hrow k
    have hne := rowLen_add_colLen_ne ν (m - 1 - i) k
    have hkY : ((e k).toNat : ℤ) = e k := Int.toNat_of_nonneg hk0
    simp only [hY] at hk
    omega
  have hmono : StrictMono fun i : Fin (m - n) => Y i.rev := fun i j hij =>
    hYmono (Fin.rev_lt_rev.mpr hij)
  have heq := Finset.orderEmbOfFin_unique hC (f := fun i : Fin (m - n) => Y i.rev)
    (fun i => hmem _) hmono
  have : decEnum (range (m + 1) \ S) hC i = Y i := by
    have h1 := congrFun heq i.rev
    simp only [decEnum, ← h1]
    simp
  rw [this]
  have h2 := hYle i
  have hi := i.2
  simp only [hY]
  omega

end SkewRestorationClock.Operators
