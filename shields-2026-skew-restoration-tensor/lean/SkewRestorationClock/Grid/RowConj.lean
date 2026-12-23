/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RowConj.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Probes.PrincipalBlockConj

/-!
# An entry of a gauge conjugate, with the gridding through the position of the entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`: "`P_H = M_{1/R} P_{T_K} M_R` using relative degrees through `s`") for the entry in
the last head of the interval.

`ext_conj_of_cross`: let `S`, `R` be series of constant term `1` whose nongrid coefficients vanish below
`D`, with `x < D` and `m < D + y`.  If `P` has no entry `(k, c)` with `k ≤ x`, `y ≤ c`, `(k, c) ≠ (x, y)`
and `x - k`, `c - y` both multiples of `p`, then the entry `(x, y)` of `M_S P M_R` is that of `P`.  The
gridding is needed only through `x` and through `m - y`; `principalBlock_conj` asks `(i + 1) p ≤ D`
for the window of the entry.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

theorem ext_conj_of_cross (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (S R : K⟦X⟧)
    {p D x y : ℕ} (hxm : x ≤ m) (hS0 : coeff 0 S = 1) (hR0 : coeff 0 R = 1) (hxD : x < D)
    (hyD : m < D + y)
    (hSg : ∀ d, d < D → ¬ p ∣ d → coeff d S = 0) (hRg : ∀ d, d < D → ¬ p ∣ d → coeff d R = 0)
    (hcross : ∀ k c, k ≤ x → y ≤ c → c ≤ m → (k < x ∨ y < c) → p ∣ x - k → p ∣ c - y →
      ext P k c = 0) :
    ext (mulMat m S * P * mulMat m R) x y = ext P x y := by
  have key : ∀ k h, k ≤ x → h ≤ m → (k < x ∨ 0 < h) →
      coeff (x - k) S * ext P k (y + h) * coeff h R = 0 := by
    intro k h hk hh hne
    by_cases hdk : p ∣ x - k
    · by_cases hdh : p ∣ h
      · by_cases hc : y + h ≤ m
        · have hz : ext P k (y + h) = 0 :=
            hcross k (y + h) hk (by omega) hc (by omega) hdk (by simpa using hdh)
          rw [hz]; simp
        · rw [Operators.ext_of_ge_right P (by omega)]; simp
      · by_cases hym : y + h ≤ m
        · rw [hRg h (by omega) hdh]; simp
        · rw [Operators.ext_of_ge_right P (by omega)]; simp
    · rw [hSg (x - k) (by omega) hdk]; simp
  rw [ext_mul_mulMat_eq, Finset.sum_eq_single 0]
  · rw [add_zero, ext_mulMat_mul_eq S P hxm, Finset.sum_eq_single x, Nat.sub_self, hS0, hR0]
    · simp
    · intro k hk hkx
      have hk' : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
      have := key k 0 hk' (by omega) (Or.inl (by omega))
      rw [add_zero, hR0, mul_one] at this
      exact this
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h hh h0
    rw [ext_mulMat_mul_eq S P hxm, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
    exact key k h hk' (by simpa using hh) (Or.inr (by omega))
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end SkewRestorationClock.Grid
