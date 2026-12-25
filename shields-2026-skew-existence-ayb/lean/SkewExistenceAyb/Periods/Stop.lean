/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The first cost divisible by the accumulated divisor

The stop rule used before `prop:stopped-period` and before `lem:original-stop`.
-/

namespace SkewExistenceAyb

open Finset

/-- The divisor accumulated before cost `j`: the gcd of `K` and of the exponents `A z` occurring
at the costs `Ω < z < j`. -/
def stopDivisor (K Ω : ℕ) (A : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
  Nat.gcd K (((Ioo Ω j).biUnion A).gcd id)

theorem stopDivisor_dvd (K Ω : ℕ) (A : ℕ → Finset ℕ) (j : ℕ) : stopDivisor K Ω A j ∣ K :=
  Nat.gcd_dvd_left _ _

theorem stopDivisor_dvd_exponent {K Ω j z x : ℕ} {A : ℕ → Finset ℕ} (hz : Ω < z) (hzj : z < j)
    (hx : x ∈ A z) : stopDivisor K Ω A j ∣ x :=
  (Nat.gcd_dvd_right _ _).trans
    (Finset.gcd_dvd (f := id) (mem_biUnion.2 ⟨z, mem_Ioo.2 ⟨hz, hzj⟩, hx⟩))

/-- A divisor common to `K` and to all the exponents divides every accumulated divisor. -/
theorem dvd_stopDivisor {g K Ω j : ℕ} {A : ℕ → Finset ℕ} (hK : g ∣ K)
    (hA : ∀ z, ∀ x ∈ A z, g ∣ x) : g ∣ stopDivisor K Ω A j := by
  refine Nat.dvd_gcd hK (Finset.dvd_gcd fun x hx => ?_)
  obtain ⟨z, -, hz⟩ := mem_biUnion.1 hx
  exact hA z x hz

/-- If `K` divides some cost `M > Ω`, there is a first cost `J` in `(Ω, M]` divisible by the
divisor accumulated before it. -/
theorem exists_first_stop {K Ω M : ℕ} (A : ℕ → Finset ℕ) (hM : Ω < M) (hK : K ∣ M) :
    ∃ J, Ω < J ∧ J ≤ M ∧ stopDivisor K Ω A J ∣ J ∧
      ∀ j, Ω < j → j < J → ¬ stopDivisor K Ω A j ∣ j := by
  classical
  have h : ∃ J, Ω < J ∧ stopDivisor K Ω A J ∣ J :=
    ⟨M, hM, (stopDivisor_dvd K Ω A M).trans hK⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1,
    Nat.find_min' h ⟨hM, (stopDivisor_dvd K Ω A M).trans hK⟩, (Nat.find_spec h).2, ?_⟩
  exact fun j hj hjJ hd => Nat.find_min h hjJ ⟨hj, hd⟩

end SkewExistenceAyb
