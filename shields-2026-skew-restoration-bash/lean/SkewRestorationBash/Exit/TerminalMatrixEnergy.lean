/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PathEnergy
import SkewRestorationBash.PhysicalField

/-!
# The scalar energy at the terminal interval

The matrix energy identity of `rs:terminal-matrix-energy` reduces, at the least discrepancy
degree of the right coframes over the nodes of a path, to a scalar energy
\(\sum_j x_j (x_j - x_{j-1}) = 0\) with zero exterior values.  Formal reality kills it, and the
product equality below the interval forces the left coframes to agree as well.
-/

namespace SkewRestorationBash

open Finset

/-- A path with zero exterior values and zero scalar energy over a formally real ring is
zero. -/
theorem scalar_path_energy_zero {K : Type*} [CommRing K] [IsFormallyReal K] (x : ℕ → K) (r : ℕ)
    (h0 : x 0 = 0) (hr : x (r + 1) = 0)
    (h : ∑ j ∈ range (r + 1), x (j + 1) * (x (j + 1) - x j) = 0) :
    ∀ j ≤ r + 1, x j = 0 := by
  have hsq : ∑ j ∈ range (r + 1), (x (j + 1) - x j) * (x (j + 1) - x j) = 0 := by
    have e : ∀ j, (x (j + 1) - x j) * (x (j + 1) - x j) =
        2 * (x (j + 1) * (x (j + 1) - x j)) - (x (j + 1) ^ 2 - x j ^ 2) := by
      intro j; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h,
      Finset.sum_range_sub (fun j => x j ^ 2) (r + 1), hr, h0]
    ring
  have hd : ∀ j < r + 1, x (j + 1) - x j = 0 := by
    intro j hj
    have hmem : j ∈ range (r + 1) := Finset.mem_range.mpr hj
    have h1 := Finset.add_sum_erase (range (r + 1))
      (fun i => (x (i + 1) - x i) * (x (i + 1) - x i)) hmem
    rw [hsq] at h1
    have h2 : (x (j + 1) - x j) * (x (j + 1) - x j) = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
        (IsSumSq.sum fun i _ => IsSumSq.mul_self _) h1
    exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact h2⟩
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih =>
    have := hd j (by omega)
    rw [sub_eq_zero] at this
    rw [this]
    exact ih (by omega)

/-- The terminal block is literally native.  Along a path of nodes \(0, \ldots, r+1\) with right
coframe coefficients \(g_j\), left coframe coefficients \(c_j\), and native references
\(g_*, c_*\), all with unit constant term:
* the intrinsic products agree with the native one below \(L\);
* the entry \((k, L-k)\) of the terminal energy vanishes for \(k < L\), where the edge \(j\)
  compares \(g_j - g_*\) with \(c_j - c_{j-1}\);
* the exterior right coframes are native.
Then every node, right and left coframe, is native below \(L\). -/
theorem terminal_components_native {K : Type*} [CommRing K] [IsFormallyReal K] (r L : ℕ)
    (g c : ℕ → ℕ → K) (g' c' : ℕ → K)
    (hg0 : ∀ j, g j 0 = 1) (hc0 : ∀ j, c j 0 = 1) (hg'0 : g' 0 = 1) (hc'0 : c' 0 = 1)
    (hprod : ∀ j, j ≤ r + 1 → ∀ k < L,
      ∑ p ∈ antidiagonal k, g j p.1 * c j p.2 = ∑ p ∈ antidiagonal k, g' p.1 * c' p.2)
    (hen : ∀ k < L, ∑ j ∈ range (r + 1), (g (j + 1) k - g' k) * (c (j + 1) k - c j k) = 0)
    (hb0 : ∀ k, g 0 k = g' k) (hbr : ∀ k, g (r + 1) k = g' k) :
    ∀ k < L, ∀ j ≤ r + 1, g j k = g' k ∧ c j k = c' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkL
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro j _
      exact ⟨by rw [hg0, hg'0], by rw [hc0, hc'0]⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    -- the degree-k coefficient of the product, split at its two ends
    have hsplit (G C : ℕ → K) (hG : G 0 = 1) (hC : C 0 = 1) :
        ∑ p ∈ antidiagonal (m + 1), G p.1 * C p.2 =
          C (m + 1) + G (m + 1) + ∑ a ∈ range m, G (a + 1) * C (m - a) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.sub_zero, hG, hC, one_mul, mul_one]
      have e : ∀ a ∈ range m, G (a + 1) * C (m + 1 - (a + 1)) = G (a + 1) * C (m - a) := by
        intro a _; rw [show m + 1 - (a + 1) = m - a by omega]
      rw [Finset.sum_congr rfl e]
      ring
    have hmid (j : ℕ) (hj : j ≤ r + 1) :
        ∑ a ∈ range m, g j (a + 1) * c j (m - a) = ∑ a ∈ range m, g' (a + 1) * c' (m - a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [(ih (a + 1) (by omega) (by omega) j hj).1, (ih (m - a) (by omega) (by omega) j hj).2]
    have hcx (j : ℕ) (hj : j ≤ r + 1) :
        c j (m + 1) - c' (m + 1) = -(g j (m + 1) - g' (m + 1)) := by
      have h1 := hprod j hj (m + 1) hkL
      rw [hsplit (g j) (c j) (hg0 j) (hc0 j), hsplit g' c' hg'0 hc'0, hmid j hj] at h1
      linear_combination h1
    have hx0 : g 0 (m + 1) - g' (m + 1) = 0 := by rw [hb0]; ring
    have hxr : g (r + 1) (m + 1) - g' (m + 1) = 0 := by rw [hbr]; ring
    have hall := scalar_path_energy_zero (fun j => g j (m + 1) - g' (m + 1)) r hx0 hxr (by
      have := hen (m + 1) hkL
      rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have e1 := hcx (j + 1) (by omega)
      have e2 := hcx j (by omega)
      have : c (j + 1) (m + 1) - c j (m + 1) =
          (c (j + 1) (m + 1) - c' (m + 1)) - (c j (m + 1) - c' (m + 1)) := by ring
      rw [this, e1, e2]
      ring)
    intro j hj
    have hxj : g j (m + 1) - g' (m + 1) = 0 := hall j hj
    refine ⟨sub_eq_zero.mp hxj, ?_⟩
    have := hcx j hj
    rw [hxj, neg_zero] at this
    exact sub_eq_zero.mp this

end SkewRestorationBash
