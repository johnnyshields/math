-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPiCoord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPiCoord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPiCoord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosChart
import SkewRibbonRecognition.Completion.PosIndep
import SkewRibbonRecognition.Completion.PosPi

/-!
# The constant coefficient of the positive chart is nonzero

For `0 < t`, a chart `H P = Q` to degree `r - 1` has `P(0) = - g_{0,0}`, and `g_{0,0}` is the
`0`-coordinate of the solution of the level-zero system, which `coord_zero_ne_zero` shows is nonzero
when the two level-zero determinants are.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type} [Field K] [Algebra ℚ K]

/-- **`P(0) ≠ 0` for `t = 0`**: `0 ∉ C₀` leaves `π = 1`. -/
theorem posPi_t_zero {C : Finset ℕ} (h0 : 0 ∉ C) (g : ℕ → ℕ → K) : posPi C 0 g = 1 := by
  simp [posPi, h0]

/-- **The level-zero row equations** in Jacobi--Trudi form, read off the chart. -/
theorem pos_levelZero_eqs {r t : ℕ} {h : ℕ → K} (hl : ℤ → K) (hl_nat : ∀ n : ℕ, hl n = h n)
    (hl_neg : ∀ n : ℤ, n < 0 → hl n = 0) {I C : Finset ℤ}
    (hI : ∀ x ∈ I, 0 ≤ x ∧ x < r) (hC0 : ∀ y ∈ C, 0 ≤ y) {g q : ℕ → ℕ → K}
    (hrec : ChartRecurrenceP r 0 t (C.image Int.toNat) (I.image Int.toNat) h g q) :
    ∀ a ∈ I, ∑ e ∈ C, hl (a - e) * g e.toNat 0 = hl (a - t) := by
  classical
  intro a ha
  obtain ⟨ha0, har⟩ := hI a ha
  have hn : a.toNat < r := by omega
  have hmod : a.toNat % r = a.toNat := Nat.mod_eq_of_lt hn
  have hdiv : a.toNat / r = 0 := Nat.div_eq_of_lt hn
  have hmem : a.toNat ∈ I.image Int.toNat := Finset.mem_image_of_mem _ ha
  have := hrec a.toNat (by
    have : a.toNat ≤ r - 1 := by omega
    simpa using this)
  rw [hmod, if_pos hmem] at this
  unfold posS at this
  rw [hdiv] at this
  simp only [zero_add, Finset.sum_range_one, zero_mul, add_zero] at this
  have hinj : Set.InjOn Int.toNat (C : Set ℤ) := fun x hx y hy hxy => by
    have := hC0 x hx; have := hC0 y hy; omega
  rw [Finset.sum_image hinj] at this
  have hat : (a - t : ℤ) = ((a.toNat : ℤ) - t) := by omega
  have e1 : Hl h ((a.toNat : ℤ) - t) = hl (a - t) := by
    unfold Hl
    split_ifs with h1
    · rw [hl_neg _ (by omega)]
    · have : a - t = ((a.toNat - t : ℤ).toNat : ℤ) := by omega
      rw [this, hl_nat]
  rw [e1] at this
  have e2 : ∀ e ∈ C, (if e.toNat ≤ a.toNat then g e.toNat 0 * h (a.toNat - e.toNat) else 0)
      = hl (a - e) * g e.toNat 0 := by
    intro e he
    have := hC0 e he
    by_cases hle : e ≤ a
    · rw [if_pos (by omega), show a - e = (((a - e).toNat : ℕ) : ℤ) by omega, hl_nat]
      have : (a - e).toNat = a.toNat - e.toNat := by omega
      rw [this]; ring
    · rw [if_neg (by omega), hl_neg _ (by omega)]; ring
  rw [Finset.sum_congr rfl e2] at this
  exact (sub_eq_zero.mp this).symm

/-- **`P(0) ≠ 0`** at `t > 0`: `P(0) = - g_{0,0}` with `0 ∈ C₀`. -/
theorem posPi_ne_zero {r t : ℕ} (ht : 0 < t) {h : ℕ → K} (hl : ℤ → K)
    (hl_nat : ∀ n : ℕ, hl n = h n) (hl_neg : ∀ n : ℤ, n < 0 → hl n = 0) {I C : Finset ℤ} {k : ℕ}
    (hIc : I.card = k) (hCc : C.card = k) (hI : ∀ x ∈ I, 0 ≤ x ∧ x < r) (hC0 : ∀ y ∈ C, 0 ≤ y)
    (h0C : 0 ∈ C) (htC : (t : ℤ) ∉ C) (hdet : jtDet hl I C ≠ 0)
    (hdet' : jtDet hl I (insert (t : ℤ) (C.erase 0)) ≠ 0) {g q : ℕ → ℕ → K}
    (hrec : ChartRecurrenceP r 0 t (C.image Int.toNat) (I.image Int.toNat) h g q) :
    posPi (C.image Int.toNat) t g ≠ 0 := by
  have hx := pos_levelZero_eqs hl hl_nat hl_neg hI hC0 hrec
  have := coord_zero_ne_zero hl hIc hCc hC0 h0C (t : ℤ) htC hdet hdet' (fun n => g n 0) hx
  have h0 : 0 ∈ C.image Int.toNat := Finset.mem_image.2 ⟨0, h0C, rfl⟩
  unfold posPi
  rw [if_neg (by omega), if_pos h0]
  simpa using this

end SkewRibbonRecognition
