/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.PaddedArms

/-!
# Domains and the ordered identity in interval coordinates

A *domain* (`subsec:full-domains`, `subsec:shifted-short`) is a comparison of some span `l` and
reach `e` on which `eq:ordered` holds.  `Board` records its individual kernel, difference and
ordered derivative; `Coequal.board` builds one from two diagrams with equal cell Schur functions.
`Board.ent x j` is the individual entry `[C]_{x,j} = C_{x, l-j}`, and `Board.ordered_arms` is
`eq:ordered` at `(I, l-J, l-t)` with `I = x + t - e`, `J = x + T`, its linear part written as the
families of `eq:padded-arms`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb

variable {K : Type*} [CommRing K]

/-- The quadratic part of the right side of `eq:ordered` at `(a, b, k)`. -/
def quadPart (X : ℕ → ℕ → K) (a b k : ℕ) : K :=
  ∑ p ∈ Finset.range (k + 1), X a p * X (k - p) b
    + ∑ p ∈ Finset.range (b + 1), X a p * X (b - p) k
    - ∑ p ∈ Finset.range (a + 1), X (a - p) k * X p b

/-- A comparison of span `l` and reach `e` satisfying `eq:ordered`. -/
structure Board (K : Type*) [CommRing K] where
  l : ℕ
  e : ℕ
  C : ℕ → ℕ → K
  X : ℕ → ℕ → K
  deriv : ℕ → ℕ → ℕ → K
  skew : ∀ i j, X i j = -X j i
  reach : ∀ i j, i + j + e < l → X i j = 0
  X_supp : ∀ i j, l < j → X i j = 0
  ordered : ∀ a b k, a ≤ l → b ≤ l → k < l →
    deriv a b k = linearPart C X a b k + quadPart X a b k

namespace Board

variable (B : Board K)

/-- The individual entry `[C]_{x,j}` of the interval from `x` to `j`, zero off the domain. -/
def ent (x j : ℤ) : K := cint B.C x (B.l - j)

/-- `f_u(i) = [Y]_{i, i+e-u}`. -/
def arm (u i : ℕ) : K := armF B.X B.l B.e u i

theorem arm_eq_zero {u i : ℕ} (hu : B.e + i < u) : B.arm u i = 0 := by
  unfold arm armF
  split_ifs with h
  · exact B.X_supp _ _ (by omega)
  · rfl

/-- `f_u(l - e + u - i) = -f_u(i)` on actual pairs. -/
theorem arm_skew {u i j : ℕ} (h : i + j + B.e = B.l + u) : B.arm u i = -B.arm u j := by
  unfold arm armF
  rw [ite_eq_left (by omega), ite_eq_left (by omega), B.skew,
    show B.l + u - B.e - i = j by omega, show B.l + u - B.e - j = i by omega]

/-- The quadratic part vanishes on intervals longer than the reach. -/
theorem quadPart_eq_zero {a b k : ℕ} (h : a + b + k + 2 * B.e < 2 * B.l) :
    quadPart B.X a b k = 0 := by
  have z : ∀ i j i' j', i + j + i' + j' + 2 * B.e < 2 * B.l → B.X i j * B.X i' j' = 0 := by
    intro i j i' j' h'
    by_cases h1 : i + j + B.e < B.l
    · rw [B.reach _ _ h1, zero_mul]
    · rw [B.reach i' j' (by omega), mul_zero]
  unfold quadPart
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, sub_zero]
  all_goals
    intro p hp
    have := Finset.mem_range.1 hp
    exact z _ _ _ _ (by omega)

/-- The four families of `eq:padded-arms` at grade `u`. -/
def arms (x : ℤ) (T t I J u : ℕ) : K :=
  (B.arm u I + B.arm u (B.l - t)) * B.ent (x - u) J
    - (B.arm u (B.l - J) + B.arm u (B.l - t)) * B.ent I ((J : ℤ) + t - B.e + u)
    + B.arm u (B.l - J) * B.ent ((t : ℤ) - T - u) t
    - B.arm u I * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u)

/-- **`eq:ordered` at `(I, l-J, l-t)`**, with the linear part as `eq:padded-arms`. -/
theorem ordered_arms {x : ℤ} {T t I J U : ℕ} (hI : (I : ℤ) = x + t - B.e)
    (hJ : (J : ℤ) = x + T) (hIl : I ≤ B.l) (hJl : J ≤ B.l) (ht : 0 < t) (htl : t ≤ B.l)
    (hU : B.e + B.l < U) :
    B.deriv I (B.l - J) (B.l - t)
      = ∑ u ∈ Finset.range U, B.arms x T t I J u + quadPart B.X I (B.l - J) (B.l - t) := by
  rw [B.ordered _ _ _ hIl (Nat.sub_le _ _) (by omega),
    padded_arms B.C B.X B.skew B.reach hIl (Nat.sub_le _ _) (Nat.sub_le _ _)]
  congr 1
  set G : ℕ → K := fun u => B.arms x T t I J u with hG
  have cJ : ((B.l - J : ℕ) : ℤ) = (B.l : ℤ) - J := by omega
  have ct : ((B.l - t : ℕ) : ℤ) = (B.l : ℤ) - t := by omega
  have term : ∀ u : ℕ,
      (armF B.X B.l B.e u I + armF B.X B.l B.e u (B.l - t))
          * cint B.C ((I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u) (B.l - J : ℕ)
        - (armF B.X B.l B.e u (B.l - J) + armF B.X B.l B.e u (B.l - t))
          * cint B.C I (((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u)
        + armF B.X B.l B.e u (B.l - J)
          * cint B.C ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u) (B.l - t : ℕ)
        - armF B.X B.l B.e u I
          * cint B.C (B.l - t : ℕ) ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u)
      = G u := by
    intro u
    have e1 : (I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u = x - u := by omega
    have e2 : ((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u
        = (B.l : ℤ) - ((J : ℤ) + t - B.e + u) := by omega
    have e3 : (I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u = (t : ℤ) - T - u := by omega
    have e4 : (t : ℤ) - T - u = (B.l : ℤ) - ((B.l : ℤ) - t + T + u) := by omega
    rw [e1, e2, e3]
    simp only [hG, arms, arm, ent]
    rw [cJ, ct, ← e4]
  rw [Finset.sum_congr rfl fun u _ => term u]
  have zero : ∀ u, B.e + B.l < u → G u = 0 := by
    intro u hu
    have z : ∀ i, i ≤ B.l → B.arm u i = 0 := fun i hi => B.arm_eq_zero (by omega)
    simp only [hG, arms, z I hIl, z _ (Nat.sub_le B.l J), z _ (Nat.sub_le B.l t), add_zero,
      zero_mul, sub_zero]
  have cut : ∀ n, B.e + B.l < n →
      ∑ u ∈ Finset.range n, G u = ∑ u ∈ Finset.range (B.e + B.l + 1), G u := by
    intro n hn
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu => ?_).symm
    exact zero u (by simp only [Finset.mem_range] at hu; omega)
  rw [cut U hU, cut (2 * B.l + B.e + 1) (by omega)]

end Board

end SkewExistenceAyb.Placements
