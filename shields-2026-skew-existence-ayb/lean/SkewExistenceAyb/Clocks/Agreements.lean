/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Partners

/-!
# The agreements consumed by the two older sums

"The two older sums" compare two placements.  The products past both thresholds and the other
history agree there once the lists have the stated steps at the sites involved; this reduces the
`mid_translate`, `mid_probe`, `mid` and `second` inputs of the partner inductions to values of
the two tables at single sites.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K] {U V : ℤ → ℤ → K} {hU hV lam α β : ℤ}

/-- The grades of `U` which occur in a product past both thresholds. -/
def midGrades (hU hV lam α β : ℤ) : Finset ℤ :=
  (Icc (-hU) (lam + hV)).filter fun u => α ≤ u ∧ u ≤ lam - β

private theorem midSum_congr {i j l i' j' l' : ℤ}
    (h : ∀ u ∈ midGrades hU hV lam α β,
      U u i * (V (lam - u) j + V (lam - u) l) = U u i' * (V (lam - u) j' + V (lam - u) l')) :
    midSum U V hU hV lam α β i j l = midSum U V hU hV lam α β i' j' l' :=
  sum_congr rfl h

/-- **Agreement under the translation** of a partner site by `p`. -/
theorem midTotal_translate {p i j l : ℤ}
    (hUj : ∀ u ∈ midGrades hU hV lam α β, U u (j + p) = U u j)
    (hUl : ∀ u ∈ midGrades hU hV lam α β, U u (l - p) = U u l)
    (hVj : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) (j + p) = V (lam - u) j)
    (hVl : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) (l - p) = V (lam - u) l) :
    midTotal U V hU hV lam α β i j l = midTotal U V hU hV lam α β i (j + p) (l - p) := by
  unfold midTotal
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact midSum_congr fun u hu => by rw [hVj u hu, hVl u hu]
  · exact midSum_congr fun u hu => by rw [hUj u hu, hVl u hu]
  · exact midSum_congr fun u hu => by rw [hUl u hu, hVj u hu]

/-- **Agreement at the two probes** `(z + p, j, l)` and `(z, j + p, l)`. -/
theorem midTotal_probe {p z j l : ℤ}
    (hUz : ∀ u ∈ midGrades hU hV lam α β, U u (z + p) = U u z)
    (hVz : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) (z + p) = V (lam - u) z)
    (hUj : ∀ u ∈ midGrades hU hV lam α β, U u (j + p) = U u j)
    (hVj : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) (j + p) = V (lam - u) j) :
    midTotal U V hU hV lam α β (z + p) j l = midTotal U V hU hV lam α β z (j + p) l := by
  unfold midTotal
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact midSum_congr fun u hu => by rw [hUz u hu, hVj u hu]
  · exact midSum_congr fun u hu => by rw [hUj u hu, hVz u hu]
  · exact midSum_congr fun u hu => by rw [hVj u hu, hVz u hu]

/-- **Agreement at the two placements of an active carrier shift** `x`. -/
theorem midTotal_carrier {x y l : ℤ}
    (hUx : ∀ u ∈ midGrades hU hV lam α β, U u x = U u 0)
    (hUl : ∀ u ∈ midGrades hU hV lam α β, U u (l + x) = U u l)
    (hVx : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) x = V (lam - u) 0)
    (hVl : ∀ u ∈ midGrades hU hV lam α β, V (lam - u) (l + x) = V (lam - u) l) :
    midTotal U V hU hV lam α β x y l = midTotal U V hU hV lam α β 0 y (l + x) := by
  unfold midTotal
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact midSum_congr fun u hu => by rw [hUx u hu, hVl u hu]
  · exact midSum_congr fun u hu => by rw [hVl u hu, hVx u hu]
  · exact midSum_congr fun u hu => by rw [hUl u hu, hVx u hu]

/-- **Agreement of the other history** at the two placements: each of its terms has a vanishing
multiplier or a partner with that step. -/
theorem secondOld_carrier {x y : ℤ}
    (atx : ∀ v, v < β → v ≤ lam - α → V v x = 0 ∨ U (lam - v) (x + y + v) = U (lam - v) y)
    (at0 : ∀ v, v < β → v ≤ lam - α → V v 0 = 0 ∨ U (lam - v) (y + v) = U (lam - v) y) :
    secondOld U V hU hV lam α β x y = secondOld U V hU hV lam α β 0 y := by
  have z : ∀ i : ℤ, (∀ v, v < β → v ≤ lam - α →
      V v i = 0 ∨ U (lam - v) (i + y + v) = U (lam - v) y) →
      secondOld U V hU hV lam α β i y = 0 := fun i h => by
    refine sum_eq_zero fun v hv => ?_
    rw [mem_filter] at hv
    rcases h v hv.2.1 hv.2.2 with e | e
    · rw [e, zero_mul]
    · rw [e, sub_self, mul_zero]
  rw [z x atx, z 0 fun v h1 h2 => by simpa using at0 v h1 h2]

end SkewExistenceAyb
