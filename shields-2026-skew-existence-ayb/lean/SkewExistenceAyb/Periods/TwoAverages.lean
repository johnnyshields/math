/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The two averages in `lem:original-stop`

`G = qℤ/pℤ`, `Λ = Lℤ/pℤ`, `ξ` the unsafe class.  `C z` is the coefficient list at cost `z`,
`W m` the values of `Z^m` at the positive representatives and `c z` the class of `z`.  After
averaging both variables over `Λ`, `lem:skew-sums` kills every averaged product.
-/

namespace SkewExistenceAyb

open Finset

variable {G K : Type*} [AddCommGroup G]

/-- `D_r(i, j) = ∑_{z ≤ r} C_i^z (W_{r-z}(j) - W_{r-z}(j + i + z))`. -/
def foldSum [Ring K] (C W : ℕ → G → K) (c : ℕ → G) (r : ℕ) (i j : G) : K :=
  ∑ z ∈ range (r + 1), C z i * (W (r - z) j - W (r - z) (j + i + c z))

/-- **The two averages.**  Suppose the mean of `D_r(i, j) + D_r(j, i)` over every safe class of
the second variable vanishes, and every active shift of a smaller cost is a period of the lists of
the later ones.  Then every product of class sums vanishes: the class sum of `W_{r-z}` has as a
period every active shift `x + z` of the class sum of `C^z`. -/
theorem two_averages [Finite G] [Field K] [CharZero K] (Λ : AddSubgroup G) [Fintype Λ]
    (C W : ℕ → G → K) (c : ℕ → G) (ξ : G) (r : ℕ)
    (mean : ∀ i j, j - ξ ∉ Λ →
      ∑ k : Λ, (foldSum C W c r i (j + k) + foldSum C W c r (j + k) i) = 0)
    (strict : ∀ z w, z < w → w ≤ r → ∀ x, C z x ≠ 0 → ∀ y,
      W (r - w) (y + (x + c z)) = W (r - w) y) :
    ∀ z ≤ r, ∀ x y, (∑ k : Λ, C z (x + k))
      * ((∑ k : Λ, W (r - z) (y + x + c z + k)) - ∑ k : Λ, W (r - z) (y + k)) = 0 := by
  classical
  have := Fintype.ofFinite (G ⧸ Λ)
  have hrep : ∀ z : G, ∃ k : Λ, ((z : G ⧸ Λ)).out = z + k := fun z => by
    obtain ⟨k, hk⟩ := QuotientAddGroup.mk_out_eq_add Λ z
    exact ⟨k, hk⟩
  have shift : ∀ (F : G → K) (z : G) (k : Λ), ∑ j : Λ, F (z + k + j) = ∑ j : Λ, F (z + j) :=
    fun F z k => Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j => by simp [add_assoc]
  set Cbar : Fin (r + 1) → G ⧸ Λ → K := fun z q => ∑ k : Λ, C z (q.out + k) with hCbar
  set Wbar : Fin (r + 1) → G ⧸ Λ → K := fun z q => ∑ k : Λ, W (r - z) (q.out + k) with hWbar
  have Cmk : ∀ (z : Fin (r + 1)) (x : G), Cbar z (x : G ⧸ Λ) = ∑ k : Λ, C z (x + k) := by
    intro z x
    obtain ⟨k, hk⟩ := hrep x
    simp only [hCbar, hk]
    exact shift (C z) x k
  have Wmk : ∀ (z : Fin (r + 1)) (x : G),
      Wbar z (x : G ⧸ Λ) = ∑ k : Λ, W (r - z) (x + k) := by
    intro z x
    obtain ⟨k, hk⟩ := hrep x
    simp only [hWbar, hk]
    exact shift (W (r - z)) x k
  -- the class sums of one half
  have half : ∀ i j : G, ∑ a : Λ, ∑ b : Λ, foldSum C W c r (i + a) (j + b)
      = ∑ z : Fin (r + 1), Cbar z (i : G ⧸ Λ)
          * (Wbar z (j : G ⧸ Λ) - Wbar z ((j + i + c z : G) : G ⧸ Λ)) := by
    intro i j
    have inner : ∀ a : Λ, ∑ b : Λ, foldSum C W c r (i + a) (j + b)
        = ∑ z : Fin (r + 1), C z (i + a)
            * (Wbar z (j : G ⧸ Λ) - Wbar z ((j + i + c z : G) : G ⧸ Λ)) := by
      intro a
      unfold foldSum
      rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun z => ∑ b : Λ,
        C z (i + a) * (W (r - z) (j + b) - W (r - z) (j + b + (i + a) + c z)))]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, sum_sub_distrib, Wmk, Wmk]
      congr 2
      rw [← shift (W (r - z)) (j + i + c z) a]
      exact sum_congr rfl fun b _ => by
        congr 1
        abel
    rw [sum_congr rfl fun a _ => inner a, sum_comm]
    exact sum_congr rfl fun z _ => by rw [← sum_mul, Cmk]
  have key : ∀ i j : G, j - ξ ∉ Λ →
      ∑ z : Fin (r + 1), (Cbar z (i : G ⧸ Λ)
          * (Wbar z (j : G ⧸ Λ) - Wbar z ((j + i + c z : G) : G ⧸ Λ))
        + Cbar z (j : G ⧸ Λ)
          * (Wbar z (i : G ⧸ Λ) - Wbar z ((i + j + c z : G) : G ⧸ Λ))) = 0 := by
    intro i j hj
    rw [sum_add_distrib, ← half i j, ← half j i]
    rw [sum_comm (f := fun (a : Λ) (b : Λ) => foldSum C W c r (j + a) (i + b)),
      ← sum_add_distrib]
    simp only [← sum_add_distrib]
    exact sum_eq_zero fun a _ => mean (i + a) j hj
  have D_mk : ∀ (z : Fin (r + 1)) (x y : G),
      diffMatrix (Cbar z) (Wbar z) (c z : G ⧸ Λ) (x : G ⧸ Λ) (y : G ⧸ Λ)
        = Cbar z (x : G ⧸ Λ)
          * (Wbar z ((y + x + c z : G) : G ⧸ Λ) - Wbar z (y : G ⧸ Λ)) := by
    intro z x y
    rw [diffMatrix, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
  have hzero : ∀ z i j, diffMatrix (Cbar z) (Wbar z) (c z : G ⧸ Λ) i j = 0 := by
    refine skew_sum_eq_zero Cbar Wbar (fun z => (c z : G ⧸ Λ)) (ξ : G ⧸ Λ) ?_ ?_
    · intro i j hij
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective i
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective j
      have unsafeq : ∀ t : G, t - ξ ∈ Λ → (t : G ⧸ Λ) = ξ := fun t ht => by
        rw [QuotientAddGroup.eq, neg_add_eq_sub]
        simpa using Λ.neg_mem ht
      have main : ∑ z : Fin (r + 1), (Cbar z (x : G ⧸ Λ)
            * (Wbar z (y : G ⧸ Λ) - Wbar z ((y + x + c z : G) : G ⧸ Λ))
          + Cbar z (y : G ⧸ Λ)
            * (Wbar z (x : G ⧸ Λ) - Wbar z ((x + y + c z : G) : G ⧸ Λ))) = 0 := by
        by_cases hy : y - ξ ∈ Λ
        · have hx : x - ξ ∉ Λ := fun hx => hij (Prod.ext (unsafeq x hx) (unsafeq y hy))
          rw [← key y x hx]
          exact sum_congr rfl fun z _ => add_comm _ _
        · exact key x y hy
      rw [← neg_eq_zero, ← sum_neg_distrib, ← main]
      refine sum_congr rfl fun z _ => ?_
      rw [D_mk, D_mk]
      ring
    · intro z w hzw s hs i j
      have hper : ∀ t, Wbar w (t + s) = Wbar w t := by
        induction hs using AddSubgroup.closure_induction with
        | mem s hs =>
          obtain ⟨u, hu, rfl⟩ := hs
          obtain ⟨k, hk⟩ : ∃ k : Λ, C z (u.out + k) ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hu (by simp [hCbar, hcon])
          intro t
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
          have hu' : ((u.out + k : G) : G ⧸ Λ) = u := by
            rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff (k : G)).2 k.2,
              add_zero, QuotientAddGroup.out_eq']
          have e : (y : G ⧸ Λ) + (u + (c z : G ⧸ Λ))
              = ((y + (u.out + k + c z) : G) : G ⧸ Λ) := by
            rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hu']
          rw [e, Wmk, Wmk]
          refine sum_congr rfl fun j _ => ?_
          have h := strict z w hzw (by have := w.2; omega) _ hk (y + j)
          rwa [add_right_comm] at h
        | zero => simp
        | add s t _ _ hs ht => intro q; rw [← add_assoc, ht, hs]
        | neg s _ hs => intro q; rw [← hs (q + -s), neg_add_cancel_right]
      simp only [diffMatrix]
      rw [show j + s + i + (c w : G ⧸ Λ) = j + i + (c w : G ⧸ Λ) + s by abel, hper, hper]
  intro z hz x y
  have h := hzero ⟨z, by omega⟩ (x : G ⧸ Λ) (y : G ⧸ Λ)
  rw [D_mk, Cmk, Wmk, Wmk] at h
  exact h

/-- The hypotheses of `two_averages` are satisfiable with a nonzero coefficient list and a
nonconstant measured list. -/
example [Fintype (⊥ : AddSubgroup (ZMod 4))] :
    let C : ℕ → ZMod 4 → ℚ := fun _ => (![1, 0, 1, 0] : Fin 4 → ℚ)
    let W : ℕ → ZMod 4 → ℚ := fun _ => (![0, 1, 0, 1] : Fin 4 → ℚ)
    ∀ i j : ZMod 4, foldSum C W (fun _ => 0) 0 i j = 0 := by
  intro C W i j
  change Fin 4 at i j
  unfold foldSum
  rw [sum_range_one]
  fin_cases i <;> fin_cases j <;> first
    | exact zero_mul _
    | exact mul_eq_zero_of_right _ (sub_eq_zero.2 rfl)

end SkewExistenceAyb
