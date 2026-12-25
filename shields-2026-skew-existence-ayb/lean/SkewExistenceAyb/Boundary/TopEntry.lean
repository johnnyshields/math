/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Active

/-!
# Entry facts for a full first diagonal

Formalizes the entry of `sec:top` of `shields-2026-skew-existence-ayb.tex`: when the least total
of `X` is `N`, its first index `q` is the lag, `[X]` is lower triangular with diagonal
`a_i = X_{i,N-i}`, and `q`, `N - q` are scalar switches with `a_q = ±1`
(`ActiveFirst`); every common divisor of the support of `a` divides `N`, with `N / p ≥ 3`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

variable {N q p : ℕ}

namespace Coequal

variable {F G : Diagram}

theorem lower_of_vanishesBelow {h : Coequal F G N} (v : VanishesBelow (ent h.xM) N N) :
    h.Lower := fun i j hij hj => v i (N - j) (by omega) (Nat.sub_le _ _) (by omega)

theorem diagK_eq_diagList (h : Coequal F G N) {i : ℕ} (hi : i ≤ N) :
    h.diagK i = diagList (ent h.xM) N i := (ite_eq_left hi).symm

/-- **Entry.**  With the least total of `X` equal to `N` and `q` the least index of the first
diagonal, the pair is in the situation of `subsec:active-first` at `q`. -/
theorem activeFirst_of_top (h : Coequal F G N) (v : VanishesBelow (ent h.xM) N N) (hq0 : 0 < q)
    (hqN : q ≤ N) (hq : diagList (ent h.xM) N q ≠ 0)
    (hmin : ∀ i < q, diagList (ent h.xM) N i = 0) : ActiveFirst h q :=
  ⟨lower_of_vanishesBelow v, hq0,
    fun i hi => by rw [h.diagK_eq_diagList (by omega)]; exact hmin i hi,
    by rw [h.diagK_eq_diagList hqN]; exact hq⟩

/-- A common divisor `p` of the support of the first diagonal divides `q` and `N`, and
`3 p ≤ N`. -/
theorem top_divisors (h : Coequal F G N) (H : ActiveFirst h q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i) : p ∣ q ∧ p ∣ N ∧ 3 * p ≤ N := by
  have half := H.lag.1
  have hp := H.pos
  have pq : p ∣ q := grid q (by omega) H.active
  have mirror : h.diagK (N - q) ≠ 0 := by
    have e : h.diagK (N - q) = -h.diagK q := by
      unfold Coequal.diagK
      rw [show N - (N - q) = q by omega, h.ent_skew]
    rw [e, neg_ne_zero]; exact H.active
  have pN : p ∣ N := by
    have h1 : p ∣ N - q := grid _ (Nat.sub_le _ _) mirror
    have := Nat.dvd_add h1 pq
    rwa [Nat.sub_add_cancel (by omega : q ≤ N)] at this
  refine ⟨pq, pN, ?_⟩
  obtain ⟨k, hk⟩ := pq
  obtain ⟨M, hM⟩ := pN
  have p0 : 0 < p := Nat.pos_of_ne_zero fun c => by rw [c, zero_mul] at hk; omega
  have k0 : 0 < k := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hk; omega
  have h1 : p * (2 * k) < p * M := by
    rw [← hM, show p * (2 * k) = 2 * (p * k) by ring, ← hk]; exact half
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  have := Nat.mul_le_mul_left p (show 3 ≤ M by omega)
  omega

end Coequal

end SkewExistenceAyb
