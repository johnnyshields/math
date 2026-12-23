/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairExactChart

/-!
# The first neutral choice of the base `(b, 1, 0, {2}, {0})` is nonspanning

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`, second sentence), at the cap table of `pairMark` (`p = 3`, `w = 2`).

`base_Z0_corner_zero`: a padded inverse of `mulMat 2 jtSeries` with the flags
`slotHead .b 1 0 {2} {0} 0 0 = ({0, 2}, {0, 1})` has corner `Z[0, 2] = 0`: the row `0` against the row
`2` of the padded-inverse relation reads `Z[0, 2] + h_{-1} Z[1, 2] = 0`.  So at every chart source
with this base (the `N = 11`, `N = 17`, `N = 20` pairs), the two native choices are not both spanning.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries SkewRestorationClock.Operators SkewGluing SkewRestorationClock.Ribbon
  SkewAreaInduction

theorem base_Z0_corner_zero {Z : Matrix (Fin 3) (Fin 3) PhysicalCoframeField}
    {CZ IZ : Finset (Fin 3)} (hZ : IsPaddedInverse (mulMat 2 jtSeries) Z CZ IZ)
    (hf : (IZ.image Fin.val, CZ.image Fin.val) = slotHead .b 1 0 {2} {0} 0 0) :
    Z 0 (Fin.last 2) = 0 := by
  obtain ⟨-, h00, -, -⟩ := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide)
    (by decide)
  rw [h00] at hf
  have hI : IZ.image Fin.val = {0, 2} := congrArg Prod.fst hf
  have hC : CZ.image Fin.val = {1, 0} := congrArg Prod.snd hf
  have hmemI : ∀ n : Fin 3, n ∈ IZ ↔ (n : ℕ) = 0 ∨ (n : ℕ) = 2 := by
    intro n
    have h1 : (n : ℕ) ∈ IZ.image Fin.val ↔ ((n : ℕ) = 0 ∨ (n : ℕ) = 2) := by rw [hI]; simp
    rw [Finset.mem_image] at h1
    constructor
    · intro h; exact h1.mp ⟨n, h, rfl⟩
    · intro h
      obtain ⟨m, hm, hmn⟩ := h1.mpr h
      have : m = n := Fin.ext hmn
      subst this; exact hm
  have hmemC : ∀ n : Fin 3, n ∈ CZ ↔ (n : ℕ) = 0 ∨ (n : ℕ) = 1 := by
    intro n
    have h1 : (n : ℕ) ∈ CZ.image Fin.val ↔ ((n : ℕ) = 0 ∨ (n : ℕ) = 1) := by
      rw [hC]; simp [or_comm]
    rw [Finset.mem_image] at h1
    constructor
    · intro h; exact h1.mp ⟨n, h, rfl⟩
    · intro h
      obtain ⟨m, hm, hmn⟩ := h1.mpr h
      have : m = n := Fin.ext hmn
      subst this; exact hm
  have h := hZ.right 0 ((hmemI 0).mpr (Or.inl rfl)) 2 ((hmemI 2).mpr (Or.inr rfl))
  have hsum : ∑ c ∈ CZ, mulMat 2 jtSeries 0 c * Z c 2 = Z 0 2 := by
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp [mulMat_apply, constantCoeff_jtSeries]
    · intro c hc hne
      have hc' := (hmemC c).mp hc
      have : (c : ℕ) = 1 := by
        rcases hc' with h | h
        · exact absurd (Fin.ext (by simpa using h)) hne
        · exact h
      simp [mulMat_apply, this]
    · intro h; exact absurd ((hmemC 0).mpr (Or.inl rfl)) h
  rw [hsum] at h
  simpa using h

end SkewRestorationClock.Compensation
