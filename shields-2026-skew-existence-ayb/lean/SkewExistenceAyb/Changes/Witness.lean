/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Changes.Decrease
import SkewExistenceAyb.Changes.NextComponent

/-!
# Instances of the hypotheses

Nonzero instances of the hypotheses of the statements of `SkewExistenceAyb.Changes`.
-/

namespace SkewExistenceAyb.Changes

open Finset

/-- `∑` of the six products vanishes when `Y` lives on multiples of the period of an odd pair. -/
private theorem cyc_of_support {m : ℕ} (X Y : ZMod m → ℚ) {s : ZMod m}
    (h : ∀ i j l, i + j + l = s → Y i * (X j + X l) = 0) :
    ∀ i j l, i + j + l = s →
      X i * (Y j + Y l) + X j * (Y l + Y i) + X l * (Y i + Y j) = 0 := by
  intro i j l e
  have a := h i j l e
  have b := h j l i (by rw [← e]; ring)
  have c := h l i j (by rw [← e]; ring)
  linear_combination a + b + c

/-- **Strict decrease, the interchanging branch.**  On `ZMod 36` with `a = -3`, `b = E = 0`: the
hypotheses of `strict_decrease` hold with a nonzero average modulo `12` and `12 ∤ a`. -/
theorem strict_decrease_witness :
    ∃ (P Q : ZMod 36 → ℚ) (a b E : ℤ), a ≤ E ∧ b ≤ E ∧ (∀ x, P (-(b : ZMod 36) - x) = -P x) ∧
      (∀ x, Q (-(a : ZMod 36) - x) = -Q x) ∧
      (∀ i j l : ZMod 36, i + j + l = -(a : ZMod 36) + -(b : ZMod 36) →
        Q i * (P j + P l) + Q j * (P l + P i) + Q l * (P i + P j) = 0) ∧
      (∀ p, Function.Periodic P p → p = 0) ∧ Q ≠ 0 ∧ Blank P 1 (E - b) ∧ Blank Q 1 (E - a) ∧
      liftSum 12 P ≠ 0 ∧ ¬(12 : ℤ) ∣ a := by
  set c := ZMod.castHom (show 12 ∣ 36 by norm_num) (ZMod 12) with hc
  set c3 := ZMod.castHom (show 3 ∣ 36 by norm_num) (ZMod 3) with hc3
  set q : ZMod 12 → ℚ := fun x => if x = 6 then 1 else if x = 9 then -1 else 0 with hq
  set p3 : ZMod 3 → ℚ := fun x => if x = 1 then 1 else if x = 2 then -1 else 0 with hp3
  set R : ZMod 36 → ℚ := fun x => if x = 12 then 1 else if x = 24 then -1 else 0 with hR
  set P : ZMod 36 → ℚ := fun x => p3 (c3 x) + R x with hP
  set Q : ZMod 36 → ℚ := fun x => q (c x) with hQ
  have qodd : ∀ x : ZMod 12, q (3 - x) = -q x := by
    intro x
    have : ∀ x : ZMod 12, (3 - x = 6 ↔ x = 9) ∧ (3 - x = 9 ↔ x = 6) ∧ ¬(x = 6 ∧ x = 9) := by
      decide
    obtain ⟨h1, h2, h3⟩ := this x
    simp only [hq, h1, h2]
    by_cases u : x = 6
    · have v : x ≠ 9 := fun v => h3 ⟨u, v⟩
      simp [u, show (6 : ZMod 12) ≠ 9 by decide]
    · by_cases v : x = 9 <;> simp [u, v, show (9 : ZMod 12) ≠ 6 by decide]
  have podd : ∀ x : ZMod 3, p3 (-x) = -p3 x := by
    intro x
    have h1 : -(1 : ZMod 3) = 2 := by decide
    have h2 : -(2 : ZMod 3) = 1 := by decide
    have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases this x with rfl | rfl | rfl <;>
      simp [hp3, h1, h2, show (2 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 1 by decide,
        show (0 : ZMod 3) ≠ 2 by decide]
  have Rodd : ∀ x : ZMod 36, R (-x) = -R x := by
    intro x
    have : ∀ x : ZMod 36, (-x = 12 ↔ x = 24) ∧ (-x = 24 ↔ x = 12) := by decide
    obtain ⟨h1, h2⟩ := this x
    simp only [hR, h1, h2]
    by_cases u : x = 12
    · simp [u, show (12 : ZMod 36) ≠ 24 by decide]
    · by_cases v : x = 24 <;> simp [u, v, show (24 : ZMod 36) ≠ 12 by decide]
  have c3n : c3 3 = 0 := by
    rw [show (3 : ZMod 36) = ((3 : ℕ) : ZMod 36) by norm_num, map_natCast]
    decide
  have cn3 : c 3 = 3 := by
    rw [show (3 : ZMod 36) = ((3 : ℕ) : ZMod 36) by norm_num, map_natCast]
    norm_num
  have Pper : ∀ p, Function.Periodic P p → p = 0 := by
    intro p hp
    have h0 := hp 0
    have h1 := hp 12
    have h2 := hp 24
    revert h0 h1 h2
    have : ∀ p : ZMod 36, p = 0 ∨ ¬(P (0 + p) = P 0 ∧ P (12 + p) = P 12 ∧ P (24 + p) = P 24) := by
      have key : ∀ p : ZMod 36, p = 0 ∨
          ¬((c3 (0 + p), decide (0 + p = 12), decide (0 + p = 24)) = (c3 0, false, false)
            ∧ (c3 (12 + p), decide (12 + p = 12), decide (12 + p = 24))
              = (c3 12, true, false)) := by
        decide
      intro p
      rcases key p with k | k
      · exact Or.inl k
      by_cases z : p = 0
      · exact Or.inl z
      refine Or.inr fun ⟨e0, e1, _⟩ => ?_
      have all : ∀ p : ZMod 36, p ≠ 0 →
          P (0 + p) ≠ P 0 ∨ P (12 + p) ≠ P 12 := by
        intro p pz
        have v : ∀ x : ZMod 36, P x = p3 (c3 x) + R x := fun _ => rfl
        have c30 : c3 0 = 0 := map_zero _
        have c312 : c3 12 = 0 := by
          rw [show (12 : ZMod 36) = 3 * 4 by decide, map_mul, c3n, zero_mul]
        have P0 : P 0 = 0 := by
          simp [v, c30, hp3, hR, show (0 : ZMod 3) ≠ 1 by decide,
            show (0 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 36) ≠ 12 by decide,
            show (0 : ZMod 36) ≠ 24 by decide]
        have P12 : P 12 = 1 := by
          simp [v, c312, hp3, hR, show (0 : ZMod 3) ≠ 1 by decide,
            show (0 : ZMod 3) ≠ 2 by decide]
        rw [zero_add, P0, P12]
        have tri : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        have nz : P p = 0 → P (12 + p) = 1 → False := by
          intro a b
          rw [v] at a b
          rw [map_add, c312, zero_add] at b
          have n12 : (12 : ZMod 36) + p ≠ 12 := fun d => pz (by linear_combination d)
          by_cases u : p = 12
          · subst u
            rw [show (12 : ZMod 36) + 12 = 24 by decide] at b
            simp [c312, hp3, hR, show (0 : ZMod 3) ≠ 1 by decide,
              show (0 : ZMod 3) ≠ 2 by decide, show (24 : ZMod 36) ≠ 12 by decide] at b
            norm_num at b
          by_cases w : p = 24
          · have c324 : c3 24 = 0 := by
              rw [show (24 : ZMod 36) = 3 * 8 by decide, map_mul, c3n, zero_mul]
            subst w
            simp [c324, hp3, hR, show (0 : ZMod 3) ≠ 1 by decide,
              show (0 : ZMod 3) ≠ 2 by decide, show (24 : ZMod 36) ≠ 12 by decide] at a
          have Rp : R p = 0 := by simp [hR, u, w]
          have R12 : R (12 + p) = 0 ∨ R (12 + p) = -1 := by
            by_cases d : 12 + p = 24
            · exact Or.inr (by rw [d]; simp [hR, show (24 : ZMod 36) ≠ 12 by decide])
            · exact Or.inl (by simp [hR, n12, d])
          rw [Rp, add_zero] at a
          rcases R12 with r | r <;> rw [r, a] at b <;> norm_num at b
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact nz h.1 h.2
      rcases all p z with a | a
      · exact a e0
      · exact a e1
    intro h0 h1 h2
    exact (this p).resolve_right (fun n => n ⟨h0, h1, h2⟩)
  refine ⟨P, Q, -3, 0, 0, by norm_num, le_rfl, fun x => ?_, fun x => ?_, ?_, Pper, ?_, ?_, ?_,
    ?_, by norm_num⟩
  · simp only [Int.cast_zero, neg_zero, zero_sub, hP, map_neg, podd, Rodd]
    ring
  · have e : (-((-3 : ℤ) : ZMod 36)) = 3 := by push_cast; ring
    simp only [e, hQ, map_sub, cn3, qodd]
  · intro i j l s
    have s3 : i + j + l = 3 := by rw [s]; push_cast; ring
    have main : ∀ i j l : ZMod 36, i + j + l = 3 →
        Q i * (p3 (c3 j) + p3 (c3 l)) + Q j * (p3 (c3 l) + p3 (c3 i))
          + Q l * (p3 (c3 i) + p3 (c3 j)) = 0 := by
      have one : ∀ i j l : ZMod 36, i + j + l = 3 → Q i * (p3 (c3 j) + p3 (c3 l)) = 0 := by
        intro i j l e
        by_cases z : Q i = 0
        · rw [z, zero_mul]
        have i3 : c3 i = 0 := by
          have : ∀ i : ZMod 36, c i = 6 ∨ c i = 9 → c3 i = 0 := by decide
          refine this i ?_
          by_contra d
          rw [not_or] at d
          exact z (by simp [hQ, hq, d.1, d.2])
        have e3 := congrArg c3 e
        rw [map_add, map_add, c3n, i3, zero_add] at e3
        rw [show c3 l = -c3 j by linear_combination e3, podd, add_neg_cancel, mul_zero]
      intro i j l e
      linear_combination one i j l e + one j l i (by rw [← e]; ring)
        + one l i j (by rw [← e]; ring)
    have rest := cyc_of_support Q R (s := 3) (fun i j l e => by
      by_cases z : R i = 0
      · rw [z, zero_mul]
      have ci : c i = 0 := by
        have : ∀ i : ZMod 36, i = 12 ∨ i = 24 → c i = 0 := by decide
        refine this i ?_
        by_contra d
        rw [not_or] at d
        exact z (by simp [hR, d.1, d.2])
      have e3 := congrArg c e
      rw [map_add, map_add, cn3, ci, zero_add] at e3
      simp only [hQ]
      rw [show c l = 3 - c j by linear_combination e3, qodd, add_neg_cancel, mul_zero])
    have m := main i j l s3
    have r := rest i j l s3
    simp only [hP]
    linear_combination m + r
  · intro z
    have := congrFun z 6
    have e : c 6 = 6 := by
      rw [show (6 : ZMod 36) = ((6 : ℕ) : ZMod 36) by norm_num, map_natCast]
      norm_num
    simp [hQ, hq, e] at this
  · intro x x0 x1
    omega
  · intro x x0 x1
    have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have v : ∀ n : ℕ, Q (n : ZMod 36) = q n := fun n => by simp only [hQ, map_natCast]
    have key : q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [hq, show (1 : ZMod 12) ≠ 6 by decide, show (1 : ZMod 12) ≠ 9 by decide,
          show (2 : ZMod 12) ≠ 6 by decide, show (2 : ZMod 12) ≠ 9 by decide,
          show (3 : ZMod 12) ≠ 6 by decide, show (3 : ZMod 12) ≠ 9 by decide]
    rcases this with rfl | rfl | rfl
    · simpa using (v 1).trans (by simpa using key.1)
    · simpa using (v 2).trans (by simpa using key.2.1)
    · simpa using (v 3).trans (by simpa using key.2.2)
  · intro z
    have := congrFun z 1
    have e : ∀ a ∈ range (36 / 12), P (1 + a * (12 : ℕ)) = 1 := by
      intro a ha
      have : a = 0 ∨ a = 1 ∨ a = 2 := by
        have := mem_range.1 ha
        omega
      have m : c3 (1 + (a : ZMod 36) * (12 : ℕ)) = 1 := by
        rw [map_add, map_mul, map_one, map_natCast, map_natCast]
        rw [show ((12 : ℕ) : ZMod 3) = 0 by decide, mul_zero, add_zero]
      have r : R (1 + (a : ZMod 36) * (12 : ℕ)) = 0 := by
        have n : ∀ x : ZMod 36, c3 x = 1 → x ≠ 12 ∧ x ≠ 24 := by decide
        obtain ⟨n1, n2⟩ := n _ m
        simp only [hR, ite_eq_right n1, ite_eq_right n2]
      simp only [hP, m, r, add_zero]
      simp [hp3]
    rw [liftSum, sum_congr rfl e] at this
    norm_num at this

/-- **A restart at a proper divisor.**  On `ZMod 12` with `γ = 3`, `w = 0`: the hypotheses of
`restart_of_nonpos`, the blank of `C` included, hold with nonzero lists. -/
theorem restart_witness :
    ∃ (F C : ZMod 12 → ℚ), (∀ x, F (-x) = -F x) ∧ (∀ x, C (3 - x) = -C x) ∧
      (∀ i j l : ZMod 12, i + j + l = 3 →
        F i * (C j + C l) + F j * (C l + C i) + F l * (C i + C j) = 0) ∧
      (∀ p, Function.Periodic C p → p = 0) ∧ F ≠ 0 ∧ Blank F (-0) (-1) ∧ Blank C 1 (0 + 3) := by
  set c3 := ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) with hc3
  set p3 : ZMod 3 → ℚ := fun x => if x = 1 then 1 else if x = 2 then -1 else 0 with hp3
  set C : ZMod 12 → ℚ := fun x => if x = 6 then 1 else if x = 9 then -1 else 0 with hC
  have podd : ∀ x : ZMod 3, p3 (-x) = -p3 x := by
    intro x
    have h1 : -(1 : ZMod 3) = 2 := by decide
    have h2 : -(2 : ZMod 3) = 1 := by decide
    have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases this x with rfl | rfl | rfl <;>
      simp [hp3, h1, h2, show (2 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 1 by decide,
        show (0 : ZMod 3) ≠ 2 by decide]
  have c3n : c3 3 = 0 := by
    rw [show (3 : ZMod 12) = ((3 : ℕ) : ZMod 12) by norm_num, map_natCast]
    decide
  refine ⟨fun x => p3 (c3 x), C,
    fun x => show p3 (c3 (-x)) = -p3 (c3 x) by rw [map_neg, podd],
    fun x => ?_, ?_, fun p hp => ?_,
    fun z => ?_, fun x x0 x1 => by omega, fun x x0 x1 => ?_⟩
  · have : ∀ x : ZMod 12, (3 - x = 6 ↔ x = 9) ∧ (3 - x = 9 ↔ x = 6) := by decide
    obtain ⟨h1, h2⟩ := this x
    simp only [hC, h1, h2]
    by_cases u : x = 6
    · simp [u, show (6 : ZMod 12) ≠ 9 by decide]
    · by_cases v : x = 9 <;> simp [u, v, show (9 : ZMod 12) ≠ 6 by decide]
  · intro i j l e
    refine cyc_of_support (fun x => p3 (c3 x)) C (s := 3) (fun i j l e => ?_) i j l e
    by_cases z : C i = 0
    · rw [z, zero_mul]
    have i3 : c3 i = 0 := by
      have : ∀ i : ZMod 12, i = 6 ∨ i = 9 → c3 i = 0 := by decide
      refine this i ?_
      by_contra d
      rw [not_or] at d
      exact z (by simp [hC, d.1, d.2])
    have e3 := congrArg c3 e
    rw [map_add, map_add, c3n, i3, zero_add] at e3
    rw [show c3 l = -c3 j by linear_combination e3, podd, add_neg_cancel, mul_zero]
  · have h6 := hp 6
    have six : C 6 = 1 := by simp [hC]
    rw [six] at h6
    have : 6 + p = 6 := by
      by_contra d
      by_cases e : 6 + p = 9
      · rw [e] at h6
        simp [hC, show (9 : ZMod 12) ≠ 6 by decide] at h6
        norm_num at h6
      · simp [hC, d, e] at h6
    linear_combination this
  · have := congrFun z 1
    simp [hp3] at this
  · have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [hC, show (1 : ZMod 12) ≠ 6 by decide, show (1 : ZMod 12) ≠ 9 by decide,
        show (2 : ZMod 12) ≠ 6 by decide, show (2 : ZMod 12) ≠ 9 by decide,
        show (3 : ZMod 12) ≠ 6 by decide, show (3 : ZMod 12) ≠ 9 by decide]

/-- **The new least period.**  On `ZMod 4` with `r = 2`, `β = c = 3`: the hypotheses of
`next_component_exit` hold with nonzero lists. -/
theorem next_component_witness :
    ∃ F C : ZMod 4 → ℚ, (∀ x, F (((2 : ℤ) : ZMod 4) - x) = -F x) ∧
      (∀ x, C (-((3 : ℤ) : ZMod 4) - x) = -C x) ∧ C ≠ 0 ∧
      (∀ i j l : ZMod 4, i + j + l = -((3 : ℤ) : ZMod 4) + ((2 : ℤ) : ZMod 4) →
        C i * (F j + F l) + C j * (F l + F i) + C l * (F i + F j) = 0) ∧
      (∀ p, Function.Periodic F p → p = 0) ∧ Blank C (-3) (-3 - 1) := by
  set A : Fin 4 → ℚ := ![-1, 1, -1, 1] with hA
  set B : Fin 4 → ℚ := ![-1, 0, 1, 0] with hB
  refine ⟨(B : Fin 4 → ℚ), (A : Fin 4 → ℚ), ?_, ?_, ?_, ?_, ?_, fun x x0 x1 => by omega⟩
  · change ∀ x : Fin 4, B (2 - x) = -B x
    intro x
    fin_cases x <;> simp [hB]
  · change ∀ x : Fin 4, A (1 - x) = -A x
    intro x
    fin_cases x <;> simp [hA]
  · intro z
    have : A (1 : Fin 4) = 0 := congrFun z (1 : Fin 4)
    simp [hA] at this
  · change ∀ i j l : Fin 4, i + j + l = 3 →
      A i * (B j + B l) + A j * (B l + B i) + A l * (B i + B j) = 0
    intro i j l e
    have : l = 3 - i - j := by rw [← e]; abel
    subst this
    fin_cases i <;> fin_cases j <;> simp [hA, hB]
  · change ∀ p : Fin 4, (∀ y : Fin 4, B (y + p) = B y) → p = 0
    intro p hp
    have h0 := hp 0
    rw [zero_add] at h0
    fin_cases p <;> simp [hB] at h0 ⊢; norm_num at h0

end SkewExistenceAyb.Changes
