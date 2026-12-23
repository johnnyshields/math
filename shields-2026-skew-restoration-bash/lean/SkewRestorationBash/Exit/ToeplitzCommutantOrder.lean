/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ToeplitzCommutant

/-!
# The short commutant test without the half-width restriction

`toeplitz_commutant_zero` needs `c ≤ d`.  Without it the two pivots still localize the first nonzero
index `a` of a column commuting with `D`: it satisfies `d < a ≤ c` (`rs:interior-cap-separation`:
"For \(d<c\), the interior edge equation still localizes every surviving nonconstant commuting
column to leading degree \(d<a\le c\); it does not itself rule these out").  So the columns vanish
as soon as their coefficients vanish on `d < n ≤ c` (`toeplitz_commutant_zero_of_mid`), a premise
that is empty when `c ≤ d`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- **The two pivots localize the first nonzero index of a commuting column to `d < a ≤ c`.** -/
theorem toeplitz_commutant_order {K : Type*} [Field K] {w d c : ℕ} (hc : c + d = w)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hD0d : D 0 ⟨d, by omega⟩ ≠ 0) (hD0hi : ∀ b : Fin (w + 1), d < b.val → D 0 b = 0)
    (hDcw : D ⟨c, by omega⟩ ⟨w, by omega⟩ ≠ 0)
    (u : ℕ → K) (hu0 : u 0 = 0) (hcomm : D * lowerToeplitz w u = lowerToeplitz w u * D)
    (a : ℕ) (haw : a ≤ w) (hmin : ∀ n, n < a → u n = 0) (hua : u a ≠ 0) :
    d < a ∧ a ≤ c := by
  classical
  have ha : a ≤ w ∧ u a ≠ 0 := ⟨haw, hua⟩
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (h ▸ hu0) ha.2
    · exact h
  constructor
  · by_contra had
    have had : a ≤ d := by omega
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
  · by_contra hca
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

/-- **The short commutant test, with the columns known on `d < n ≤ c`.**  When `c ≤ d` the premise
`hmid` is empty and this is `toeplitz_commutant_zero`. -/
theorem toeplitz_commutant_zero_of_mid {K : Type*} [Field K] {w d c : ℕ} (hc : c + d = w)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hD0d : D 0 ⟨d, by omega⟩ ≠ 0) (hD0hi : ∀ b : Fin (w + 1), d < b.val → D 0 b = 0)
    (hDcw : D ⟨c, by omega⟩ ⟨w, by omega⟩ ≠ 0)
    (u : ℕ → K) (hu0 : u 0 = 0) (hcomm : D * lowerToeplitz w u = lowerToeplitz w u * D)
    (hmid : d < c → ∀ n, d < n → n ≤ c → u n = 0) :
    ∀ n, n ≤ w → u n = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ n, n ≤ w ∧ u n ≠ 0 := hne
  have ha : Nat.find hex ≤ w ∧ u (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hmin : ∀ n, n < Nat.find hex → u n = 0 := by
    intro n hn
    by_contra h
    exact Nat.find_min hex hn ⟨by omega, h⟩
  obtain ⟨h1, h2⟩ := toeplitz_commutant_order hc D hD0d hD0hi hDcw u hu0 hcomm _ ha.1 hmin ha.2
  exact ha.2 (hmid (by omega) _ h1 h2)

end SkewRestorationBash
