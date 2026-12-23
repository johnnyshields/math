/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.Defs

/-!
# The chain of divisors of the row count

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:joins` (`eq:divisors`, `eq:stable`).

`Tseq m p R` is the chain `T_0 = p`, `T_{n+1} = gcd(T_n, {i : 1 ≤ i < m - T_n, R_i ≠ 0})` of
`eq:divisors` (the gcd of the empty set is `0`, so `T_{n+1} = T_n` for an empty set).  Given
`p ∣ m` and the cutoff of `eq:cutoff` for a divisor `L ∣ p`, the chain decreases by divisibility,
stays divisible by `L`, and stabilizes at a `T` with `L ∣ T ∣ p` and `R_i = 0` for `1 ≤ i ≤ m - T`,
`T ∤ i` (`eq:stable`).

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open Finset

open scoped Classical in
/-- The supported shifts `i` with `1 ≤ i < m - T`. -/
noncomputable def suppBelow (m T : ℕ) (R : ℕ → K) : Finset ℕ :=
  (Ioo 0 (m - T)).filter fun i => R i ≠ 0

theorem mem_suppBelow {m T : ℕ} {R : ℕ → K} {i : ℕ} :
    i ∈ suppBelow m T R ↔ 0 < i ∧ i < m - T ∧ R i ≠ 0 := by
  unfold suppBelow
  simp only [mem_filter, mem_Ioo]
  tauto

/-- The chain `T_n` of `eq:divisors`. -/
noncomputable def Tseq (m p : ℕ) (R : ℕ → K) : ℕ → ℕ
  | 0 => p
  | n + 1 => Nat.gcd (Tseq m p R n) ((suppBelow m (Tseq m p R n) R).gcd id)

variable {m p : ℕ} {R : ℕ → K}

theorem Tseq_zero : Tseq m p R 0 = p := rfl

theorem Tseq_succ (n : ℕ) :
    Tseq m p R (n + 1) = Nat.gcd (Tseq m p R n) ((suppBelow m (Tseq m p R n) R).gcd id) := rfl

theorem Tseq_succ_dvd (n : ℕ) : Tseq m p R (n + 1) ∣ Tseq m p R n := by
  rw [Tseq_succ]; exact Nat.gcd_dvd_left _ _

theorem Tseq_dvd (n : ℕ) : Tseq m p R n ∣ p := by
  induction n with
  | zero => exact dvd_rfl
  | succ n ih => exact (Tseq_succ_dvd n).trans ih

theorem Tseq_pos (hp0 : 0 < p) (n : ℕ) : 0 < Tseq m p R n :=
  Nat.pos_of_dvd_of_pos (Tseq_dvd n) hp0

/-- A supported shift `i < m - T_n` is a multiple of `T_{n+1}`. -/
theorem Tseq_succ_dvd_of_supported {n i : ℕ} (hi0 : 0 < i) (hi : i < m - Tseq m p R n)
    (hR : R i ≠ 0) : Tseq m p R (n + 1) ∣ i := by
  rw [Tseq_succ]
  exact (Nat.gcd_dvd_right _ _).trans
    (Finset.gcd_dvd (f := id) (mem_suppBelow.mpr ⟨hi0, hi, hR⟩))

theorem Tseq_dvd_m (hpm : p ∣ m) (n : ℕ) : Tseq m p R n ∣ m := (Tseq_dvd n).trans hpm

/-- Every term of the chain is a multiple of `L`, given the cutoff of `eq:cutoff`. -/
theorem dvd_Tseq {L : ℕ} (hp0 : 0 < p) (hLp : L ∣ p)
    (hcut : ∀ i, 1 ≤ i → i ≤ m - L → ¬ L ∣ i → R i = 0) (n : ℕ) : L ∣ Tseq m p R n := by
  induction n with
  | zero => exact hLp
  | succ n ih =>
    rw [Tseq_succ]
    refine Nat.dvd_gcd ih (Finset.dvd_gcd_iff.mpr fun i hi => ?_)
    obtain ⟨hi0, hi1, hRi⟩ := mem_suppBelow.mp hi
    by_contra hnd
    have hLT : L ≤ Tseq m p R n := Nat.le_of_dvd (Tseq_pos hp0 n) ih
    exact hRi (hcut i hi0 (by omega) hnd)

/-- The chain reaches a value `T` at which it stays. -/
theorem Tseq_stable (hp0 : 0 < p) :
    ∃ n, ∀ k, n ≤ k → Tseq m p R k = Tseq m p R n := by
  classical
  have hex : ∃ v, ∃ n, Tseq m p R n = v := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hmin : ∀ k, Nat.find hex ≤ Tseq m p R k := fun k => Nat.find_min' hex ⟨k, rfl⟩
  refine ⟨n, ?_⟩
  have hfix : Tseq m p R (n + 1) = Tseq m p R n := by
    refine le_antisymm (Nat.le_of_dvd (Tseq_pos hp0 n) (Tseq_succ_dvd n)) ?_
    rw [hn]; exact hmin _
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Tseq_succ, ih, ← Tseq_succ, hfix]

/-- `eq:divisors`, `eq:stable`: for `p ∣ m` and a divisor `L` of `p` with the cutoff of
`eq:cutoff`, the chain `T_n` stabilizes at `T = T_n` (for all later indices) with `L ∣ T ∣ p` and
`R_i = 0` for `1 ≤ i ≤ m - T`, `T ∤ i`. -/
theorem exists_stable_chain {L : ℕ} (hpm : p ∣ m) (hLp : L ∣ p) (hp0 : 0 < p)
    (hcut : ∀ i, 1 ≤ i → i ≤ m - L → ¬ L ∣ i → R i = 0) :
    ∃ T n, Tseq m p R n = T ∧ (∀ k, n ≤ k → Tseq m p R k = T) ∧ 0 < T ∧ L ∣ T ∧ T ∣ p ∧
      ∀ i, 1 ≤ i → i ≤ m - T → ¬ T ∣ i → R i = 0 := by
  obtain ⟨n, hn⟩ := Tseq_stable (m := m) (R := R) hp0
  refine ⟨Tseq m p R n, n, rfl, hn, Tseq_pos hp0 n, dvd_Tseq hp0 hLp hcut n, Tseq_dvd n, ?_⟩
  intro i hi1 hiT hnd
  by_contra hRi
  have hsucc : Tseq m p R (n + 1) = Tseq m p R n := hn (n + 1) (Nat.le_succ n)
  have hdvd : Tseq m p R n ∣ i := by
    by_cases hlt : i < m - Tseq m p R n
    · rw [← hsucc]
      exact Tseq_succ_dvd_of_supported (by omega) hlt hRi
    · have hieq : i = m - Tseq m p R n := by omega
      rw [hieq]
      exact Nat.dvd_sub (Tseq_dvd_m hpm n) dvd_rfl
  exact hnd hdvd

end Grid

end SkewRibbonFourier
