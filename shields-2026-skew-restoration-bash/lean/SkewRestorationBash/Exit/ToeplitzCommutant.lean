/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A matrix with two pivots has no nonconstant lower Toeplitz commutant

Let `M_u` be the lower Toeplitz matrix of a column `u` with `u₀ = 0`, on `Fin (w + 1)`, and `D` a
matrix with a nonzero entry `D_{0,d}` at the top of its row `0` (no entry of row `0` beyond `d`)
and a nonzero entry `D_{c,w}` in its last column, where `c = w - d ≤ d`.  If `D` commutes with
`M_u`, then `u = 0`.

This is the "Short commutant test" of `rs:interior-cap-separation`: "For a nonzero \(u\) let
\(a=\operatorname{ord}(u)>0\). If \(a\le d\), the \((0,d-a)\) entry of \(DM_u\) is
\(D_{0,d}u_a\ne0\), whereas that of \(M_uD\) is zero. If \(a>d\) and \(c\le d\), the \((c,w-a)\)
entry of \(DM_u\) is \(D_{c,w}u_a\ne0\), whereas the entire row \(c\) of \(M_uD\) is zero since
\(c<a\)."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- The lower Toeplitz matrix of a column `u` on `Fin (w + 1)`. -/
def lowerToeplitz {K : Type*} [Zero K] (w : ℕ) (u : ℕ → K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.of fun i j => if j.val ≤ i.val then u (i.val - j.val) else 0

/-- **The short commutant test.** -/
theorem toeplitz_commutant_zero {K : Type*} [Field K] {w d c : ℕ} (hcd : c ≤ d) (hc : c + d = w)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hD0d : D 0 ⟨d, by omega⟩ ≠ 0) (hD0hi : ∀ b : Fin (w + 1), d < b.val → D 0 b = 0)
    (hDcw : D ⟨c, by omega⟩ ⟨w, by omega⟩ ≠ 0)
    (u : ℕ → K) (hu0 : u 0 = 0) (hcomm : D * lowerToeplitz w u = lowerToeplitz w u * D) :
    ∀ n, n ≤ w → u n = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ n, n ≤ w ∧ u n ≠ 0 := hne
  let a := Nat.find hex
  have ha : a ≤ w ∧ u a ≠ 0 := Nat.find_spec hex
  have hmin : ∀ n, n < a → u n = 0 := by
    intro n hn
    by_contra h
    exact Nat.find_min hex hn ⟨by omega, h⟩
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (h ▸ hu0) ha.2
    · exact h
  by_cases had : a ≤ d
  · -- the entry (0, d - a)
    let j : Fin (w + 1) := ⟨d - a, by omega⟩
    have h1 := congrFun (congrFun hcomm 0) j
    simp only [Matrix.mul_apply, lowerToeplitz, Matrix.of_apply] at h1
    have hL : ∑ b : Fin (w + 1), D 0 b * (if j.val ≤ b.val then u (b.val - j.val) else 0) =
        D 0 ⟨d, by omega⟩ * u a := by
      rw [Finset.sum_eq_single ⟨d, by omega⟩]
      · have : j.val ≤ d := by simp only [j]; omega
        simp only [this, ↓reduceIte]
        congr 2
        simp only [j]; omega
      · intro b _ hb
        by_cases hbd : d < b.val
        · rw [hD0hi b hbd, zero_mul]
        · have hbd' : b.val < d := by
            rcases lt_or_eq_of_le (not_lt.mp hbd) with h | h
            · exact h
            · exact absurd (Fin.ext h) hb
          by_cases hjb : j.val ≤ b.val
          · have : b.val - j.val < a := by simp only [j]; omega
            simp only [hjb, ↓reduceIte, hmin _ this, mul_zero]
          · simp [hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ k : Fin (w + 1), (if k.val ≤ (0 : Fin (w + 1)).val then u ((0 : Fin (w + 1)).val - k.val) else 0) *
        D k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val ≤ (0 : Fin (w + 1)).val
      · have : k.val = 0 := by simpa using hk
        simp [this, hu0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), zero_mul]
    rw [hL] at h1
    rw [hR] at h1
    exact mul_ne_zero hD0d ha.2 h1
  · -- the entry (c, w - a)
    have hca : c < a := by omega
    let j : Fin (w + 1) := ⟨w - a, by omega⟩
    have h1 := congrFun (congrFun hcomm ⟨c, by omega⟩) j
    simp only [Matrix.mul_apply, lowerToeplitz, Matrix.of_apply] at h1
    have hL : ∑ b : Fin (w + 1), D ⟨c, by omega⟩ b * (if j.val ≤ b.val then u (b.val - j.val) else 0) =
        D ⟨c, by omega⟩ ⟨w, by omega⟩ * u a := by
      rw [Finset.sum_eq_single ⟨w, by omega⟩]
      · have : j.val ≤ w := by simp only [j]; omega
        simp only [this, ↓reduceIte]
        congr 2
        simp only [j]; omega
      · intro b _ hb
        by_cases hjb : j.val ≤ b.val
        · have hbw : b.val < w := by
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with h | h
            · exact h
            · exact absurd (Fin.ext h) hb
          have : b.val - j.val < a := by simp only [j]; omega
          simp only [hjb, ↓reduceIte, hmin _ this, mul_zero]
        · simp [hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ k : Fin (w + 1), (if k.val ≤ (⟨c, by omega⟩ : Fin (w + 1)).val then
        u ((⟨c, by omega⟩ : Fin (w + 1)).val - k.val) else 0) * D k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val ≤ c
      · have : c - k.val < a := by omega
        simp [hk, hmin _ this]
      · simp [hk]
    rw [hL] at h1
    rw [hR] at h1
    exact mul_ne_zero hDcw ha.2 h1

/-- Non-vacuity: `w = 2`, `d = c = 1`, `D` the shift with the two pivots, and `u = 0`, for which every
hypothesis holds. -/
example : ∀ n, n ≤ 2 → (fun _ => (0 : ℚ)) n = 0 :=
  toeplitz_commutant_zero (w := 2) (d := 1) (c := 1) le_rfl rfl
    (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]])
    (by simp) (by intro b hb; fin_cases b <;> simp_all) (by simp) (fun _ => 0) rfl
    (by
      have h0 : lowerToeplitz 2 (fun _ => (0 : ℚ)) = 0 := by
        ext i j; simp [lowerToeplitz]
      rw [h0]; simp)

end SkewRestorationBash
