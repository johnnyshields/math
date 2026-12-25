/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `eq:post-surplus`: the arithmetic of the last dividing source

The divisibility consequences drawn from `eq:post-surplus` in `subsec:stopped-pressures` and
`subsec:preceding-step`.
-/

namespace SkewExistenceAyb.ForceStop

/-- **The gcd at the post site** (after `eq:post-surplus`).  If `D ∣ G`, `s < D`, `a + z ≤ D`
and `eq:post-surplus` holds for `G > s`, then `G = D`. -/
theorem gcd_eq_of_post_surplus {a z s D G R e : ℕ} (G0 : 0 < G) (hDG : D ∣ G)
    (lt : s < D) (le : a + z ≤ D) (surplus : s < G → R + e + G - s + 3 ≤ a + z) : G = D := by
  obtain ⟨k, rfl⟩ := hDG
  match k, G0 with
  | 1, _ => rw [mul_one]
  | k + 2, _ =>
    have h : D * (k + 2) = D * k + D + D := by ring
    have s0 : s ≤ D := lt.le
    have := surplus (by omega)
    omega

/-- **The later source** (`subsec:preceding-step`).  With `z` the last source dividing `a`, `s`
its successor below `D` and `eq:post-surplus` at the gcd `D`: `a ≥ D - s + z`, `a ≥ s + z` and
`n = a - R ≥ z + e + 3`. -/
theorem later_source_bounds {a z s D R e : ℕ} (z0 : 0 < z) (hzs : z ∣ s) (zs : z < s)
    (hsD : s ∣ D) (sD : s < D) (hza : z ∣ a) (hsa : ¬s ∣ a) (le : a + z ≤ D)
    (surplus : R + e + D - s + 3 ≤ a + z) :
    D - s + z ≤ a ∧ s + z ≤ a ∧ R + z + e + 3 ≤ a := by
  have two_s : s + s ≤ D := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hsD (dvd_refl s))
    omega
  have two_z : z + z ≤ s := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hzs (dvd_refl z))
    omega
  have hzd : z ∣ D - s := Nat.dvd_sub (hzs.trans hsD) hzs
  have low : D - s ≤ a := by
    by_contra h
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hzd hza)
    omega
  have ne : a ≠ D - s := fun h => hsa (h ▸ Nat.dvd_sub hsD (dvd_refl s))
  have main : D - s + z ≤ a := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hza hzd)
    omega
  exact ⟨main, by omega, by omega⟩

/-- The hypotheses of `later_source_bounds` are satisfiable. -/
example : ∃ a z s D R e : ℕ, 0 < z ∧ z ∣ s ∧ z < s ∧ s ∣ D ∧ s < D ∧ z ∣ a ∧ ¬s ∣ a ∧
    a + z ≤ D ∧ R + e + D - s + 3 ≤ a + z :=
  ⟨14, 2, 4, 16, 0, 0, by norm_num⟩

end SkewExistenceAyb.ForceStop
