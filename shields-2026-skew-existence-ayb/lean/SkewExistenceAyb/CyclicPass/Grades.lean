/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The grade split of `eq:minimum-products`

`subsec:equal-head`, and `subsec:shifted-axis` for the layer at `n`.  The cyclic sum of
`eq:minimum-products` is split at a grade `v = n - u₀` into the higher grades (cost `u < u₀`), the
current grade and the lower grades (cost `u > u₀`).  `x u c` is the carrier entry `x_c^u`, and
`W z b` the opposite list `W_z(b)`.  A moving product is `x_c^u (W_z(b) - W_z(b + c + u))` with
`z = n - u`.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset

variable {K : Type*} [Field K]

/-- The moving product of the carrier `c` at cost `u` against the list `W_{n-u}` at the argument
`b`. -/
def mv (x W : ℕ → ℕ → K) (n u c b : ℕ) : K := x u c * (W (n - u) b - W (n - u) (b + c + u))

/-- The three moving products of one cost on the positions `i, j, k`. -/
def triple (x W : ℕ → ℕ → K) (n u i j k : ℕ) : K :=
  mv x W n u i j + mv x W n u j k + mv x W n u k i

/-- The left side of `eq:minimum-products`. -/
def cycSum (x W : ℕ → ℕ → K) (n i j k : ℕ) : K :=
  ∑ u ∈ range (n + 1), triple x W n u i j k

/-- Higher costs, the current cost `u₀`, and lower costs. -/
theorem cycSum_split (x W : ℕ → ℕ → K) {n u₀ : ℕ} (h : u₀ ≤ n) (i j k : ℕ) :
    cycSum x W n i j k = ∑ u ∈ range u₀, triple x W n u i j k + triple x W n u₀ i j k
      + ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u i j k := by
  unfold cycSum
  simp only [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le u₀) (show u₀ ≤ n + 1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show u₀ < n + 1 by omega)]
  ring

/-- A list of period `r` is invariant under every multiple of `r`. -/
theorem periodic_mul {α : Type*} {f : ℕ → α} {r : ℕ} (h : ∀ b, f (b + r) = f b) (t b : ℕ) :
    f (b + t * r) = f b := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← add_assoc, h, ih]

theorem periodic_of_dvd {α : Type*} {f : ℕ → α} {r : ℕ} (h : ∀ b, f (b + r) = f b) {s : ℕ}
    (hs : r ∣ s) (b : ℕ) : f (b + s) = f b := by
  obtain ⟨t, rfl⟩ := hs
  rw [mul_comm]
  exact periodic_mul h t b

/-- A list that is reflected about the box: `W_z(c) = -W_z(B - c - z)`.  It holds for
`W_z(c) = Y_{B-c, c+z}` when `Y` is skew. -/
def Reflect (W : ℕ → ℕ → K) (B : ℕ) : Prop :=
  ∀ z c, c + z ≤ B → W z c = - W z (B - c - z)

/-- The mate of a product on the third leg: `x_j^u (W_z(k) - W_z(k+j+u))` is the product of `j`
against the first leg. -/
theorem mv_mate (x W : ℕ → ℕ → K) {n B : ℕ} (refl : Reflect W B) {u a j k : ℕ} (hu : u ≤ n)
    (hk : a + j + k + n = B) : mv x W n u j k = mv x W n u j a := by
  unfold mv
  congr 1
  have h1 := refl (n - u) k (by omega)
  have h2 := refl (n - u) (k + j + u) (by omega)
  rw [show B - k - (n - u) = a + j + u by omega] at h1
  rw [show B - (k + j + u) - (n - u) = a by omega] at h2
  rw [h1, h2]
  ring

end SkewExistenceAyb.CyclicPass
