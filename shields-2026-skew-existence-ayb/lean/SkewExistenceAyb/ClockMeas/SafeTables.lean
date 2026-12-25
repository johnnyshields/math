/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Terminal
import SkewExistenceAyb.ClockMeas.SafePeriod

/-!
# `eq:safe-postspan` from the chronological tables

The post-span lift of `subsec:clock-low` of `shields-2026-skew-existence-ayb.tex`.  At the total
`2 M₀ + l`, `l` above the span excess `N - M₀`, only the list `Z = U^l` against the grade
zero of `V` survives on two safe positions and a private third one, which gives
`(v_i + v_j) Z_{i+j} = v_i Z_j + v_j Z_i`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset

variable {K : Type*} [Field K] {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ} {v : ℤ → K} {L ρ : ℤ}
  {l : ℕ}

/-- **`eq:safe-postspan`** in the form used by `safe_period`, on the multiples of `b`: the
position `i` of the statement is the position `b i` of the tables.  `lit` identifies the grade
zero of `V` with the leading list, `old` says that the other products vanish with a safe position
in the list of `U`, and `third`, `thirdV` that the third position is private. -/
theorem safeEq_of_tables (P : ChronPair U V M₀ N hU hV) (hl : -hU ≤ l) (h0 : 0 ≤ hV)
    (el : (N : ℤ) - M₀ < l) {b e T : ℤ} (b0 : 0 < b) (be : b * e ≤ N - M₀)
    (bT : b * T ≤ N - l)
    (lit : ∀ i : ℤ, -e ≤ i → i ≤ T → V 0 (b * i) = literal v i)
    (old : ∀ i : ℤ, Safe L ρ i → ∀ u ∈ Icc (-hU) (l + hV), u ≠ (l : ℤ) → ∀ y,
      U u (b * i) * V (l - u) y = 0)
    (third : ∀ i j : ℤ, Safe L ρ i → Safe L ρ j → ∀ u ∈ Icc (-hU) (l + hV), u ≠ (l : ℤ) →
      ∀ y, U u (M₀ - l - b * i - b * j) * V (l - u) y = 0)
    (thirdV : ∀ i j : ℤ, Safe L ρ i → Safe L ρ j → V 0 (M₀ - l - b * i - b * j) = 0) :
    SafeEq v (fun i => U l (b * i)) L ρ e T := by
  intro i j si sj ei ej iT jT eij ijT
  have Ml := P.le
  have lo : ∀ x, -e ≤ x → (M₀ : ℤ) - N ≤ b * x := fun x h => by
    have := mul_le_mul_of_nonneg_left h b0.le
    rw [mul_neg] at this
    omega
  have hi : ∀ x, x ≤ T → b * x ≤ N - l := fun x h =>
    (mul_le_mul_of_nonneg_left h b0.le).trans bT
  have i1 := lo i ei
  have j1 := lo j ej
  have i2 := hi i iT
  have j2 := hi j jT
  have ij1 := lo (i + j) eij
  have ij2 := hi (i + j) ijT
  rw [mul_add] at ij1 ij2
  set k : ℤ := M₀ - l - b * i - b * j with hk
  have c := P.cyc l (b * i) (b * j) k i1 (by omega) j1 (by omega) (by omega) (by omega)
    (by omega)
  simp only at c
  have one : ∀ x y : ℤ, (∀ u ∈ Icc (-hU) (l + hV), u ≠ (l : ℤ) → U u x * V (l - u) y = 0) →
      pairSum U V hU hV l x y = U l x * V 0 y := by
    intro x y z
    unfold pairSum
    rw [sum_eq_single (l : ℤ)]
    · rw [sub_self]
    · exact fun u m ne => z u m ne
    · intro h
      exact absurd (mem_Icc.2 ⟨by omega, by omega⟩) h
  rw [one (b * i) (b * j) fun u m h => old i si u m h _,
    one (b * i) k fun u m h => old i si u m h k, one (b * j) k fun u m h => old j sj u m h k,
    one (b * j) (b * i) fun u m h => old j sj u m h _,
    one k (b * i) fun u m h => third i j si sj u m h _,
    one k (b * j) fun u m h => third i j si sj u m h _, thirdV i j si sj] at c
  have mirror : U l k = -U l (b * (i + j)) := by
    rw [P.reflU, show (M₀ : ℤ) - l - k = b * (i + j) by rw [mul_add]; omega]
  rw [mirror, lit i ei iT, lit j ej jT] at c
  linear_combination -c

end SkewExistenceAyb.ClockMeas
