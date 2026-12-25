/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.MeasuredArms

/-!
# The generators of the measured period

`subsec:after-change` of `shields-2026-skew-existence-ayb.tex`, the end of the positive-reach
argument: "At grade zero use active lifts `δ < i < h` and `i + h` ... The shifts generate `a`
together with `P`, by their difference `h` and reflection about `δ`."  Together with the
definition of `l` as the gcd of `a` and the exponents of the counted pairs this gives the
generation hypothesis of `SmallSquareData.positive_period`.
-/

namespace SkewExistenceAyb.AfterChange

open Function

variable {K : Type*} [Field K]

/-- The pulse component at positive reach: `f` has period `h ≤ P / 2`, is odd about `δ / 2`
(`f (δ - x) = -f x`), is blank on `[0, δ]`, is nonzero, agrees with the leading list `Z₀` on
`(δ, P)`, and `a = gcd (h, supp f)`. -/
structure LeadingComponent (δ P h : ℤ) (a : ℕ) (f Z₀ : ℤ → K) : Prop where
  δ_pos : 0 < δ
  h_pos : 0 < h
  two_h : 2 * h ≤ P
  periodic : Periodic f h
  odd : ∀ x, f (δ - x) = -f x
  blank : ∀ x, 0 ≤ x → x ≤ δ → f x = 0
  nonzero : ∃ x, f x ≠ 0
  agree : ∀ x, δ < x → x < P → Z₀ x = f x
  a_dvd_h : (a : ℤ) ∣ h
  a_dvd : ∀ x, f x ≠ 0 → (a : ℤ) ∣ x
  a_mem : (a : ℤ) ∈ AddSubgroup.closure (insert h {x | f x ≠ 0})

namespace LeadingComponent

variable {δ P h : ℤ} {a : ℕ} {f Z₀ : ℤ → K}

/-- Every active residue has its representative strictly between `δ` and `h`. -/
theorem active_rep (C : LeadingComponent δ P h a f Z₀) {x : ℤ} (hx : f x ≠ 0) :
    δ < x % h ∧ x % h < h ∧ f (x % h) ≠ 0 := by
  have e : f (x % h) = f x := by
    have := C.periodic.sub_int_mul_eq (x := x) (x / h)
    rwa [Int.cast_id, mul_comm, ← Int.emod_def] at this
  have ne : f (x % h) ≠ 0 := by rwa [e]
  refine ⟨?_, Int.emod_lt_of_pos x C.h_pos, ne⟩
  by_contra c
  exact ne (C.blank _ (Int.emod_nonneg x C.h_pos.ne') (not_lt.1 c))

theorem δ_lt (C : LeadingComponent δ P h a f Z₀) : δ < h := by
  obtain ⟨x, hx⟩ := C.nonzero
  have := C.active_rep hx
  omega

theorem a_pos (C : LeadingComponent δ P h a f Z₀) : 0 < a := by
  refine Nat.pos_of_ne_zero fun c => C.h_pos.ne' ?_
  have := C.a_dvd_h
  rwa [c, Nat.cast_zero, zero_dvd_iff] at this

theorem a_dvd_δ (C : LeadingComponent δ P h a f Z₀) : (a : ℤ) ∣ δ := by
  obtain ⟨x, hx⟩ := C.nonzero
  have := (C.a_dvd x hx).add (C.a_dvd (δ - x) (by rw [C.odd]; exact neg_ne_zero.2 hx))
  rwa [add_sub_cancel] at this

theorem a_le_δ (C : LeadingComponent δ P h a f Z₀) : (a : ℤ) ≤ δ :=
  Int.le_of_dvd C.δ_pos C.a_dvd_δ

theorem δ_le (C : LeadingComponent δ P h a f Z₀) : δ ≤ P := by
  have := C.δ_lt
  have := C.two_h
  have := C.h_pos
  omega

end LeadingComponent

namespace SmallSquareData

variable {N H δ P l h : ℤ} {a : ℕ} {W Z : ℕ → ℤ → K} {f : ℤ → K}

/-- A leading lift `δ < i < P` with `i - δ < P` is a counted pair: the position and its mirror are
unexcluded. -/
theorem lift_mem (D : SmallSquareData N H δ P l a W Z) (C : LeadingComponent δ P h a f (Z 0))
    {i : ℤ} (iδ : δ < i) (iP : i < P) (ne : f i ≠ 0) : i - δ ∈ countedShifts N H δ P a Z := by
  have room := D.room
  have hP := D.P_pos
  have hδ := C.δ_pos
  refine ⟨0, i, C.a_pos, by omega, by omega, by push_cast; omega, by push_cast; omega,
    by rwa [C.agree i iδ iP], fun e => absurd e.2 (not_le.2 iP), fun e => ?_,
    by rw [Nat.cast_zero, add_zero]⟩
  have : P ∣ i - δ := by
    have := D.P_dvd.sub e.1
    rwa [show N - H - (N + δ - ((0 : ℕ) : ℤ) - i - H) = i - δ by push_cast; ring] at this
  have := Int.le_of_dvd (by omega) this
  omega

/-- **The generation of `a`** by `P` and the shifts of the leading lifts `i`, `i + h` and of their
reflections. -/
theorem a_mem_counted (D : SmallSquareData N H δ P l a W Z)
    (C : LeadingComponent δ P h a f (Z 0)) :
    (a : ℤ) ∈ AddSubgroup.closure (insert P (countedShifts N H δ P a Z)) := by
  set G := AddSubgroup.closure (insert P (countedShifts N H δ P a Z)) with hG
  have lifts : ∀ x, f x ≠ 0 → x % h - δ ∈ G ∧ x % h + h - δ ∈ G := by
    intro x hx
    obtain ⟨lo, hi, ne⟩ := C.active_rep hx
    have two := C.two_h
    have hδ := C.δ_pos
    exact ⟨AddSubgroup.subset_closure (.inr (D.lift_mem C lo (by omega) ne)),
      AddSubgroup.subset_closure (.inr (D.lift_mem C (by omega) (by omega)
        (by rwa [C.periodic])))⟩
  have hh : h ∈ G := by
    obtain ⟨x, hx⟩ := C.nonzero
    have := G.sub_mem (lifts x hx).2 (lifts x hx).1
    rwa [show x % h + h - δ - (x % h - δ) = h by ring] at this
  have active : ∀ x, f x ≠ 0 → x ∈ G := by
    intro x hx
    have mul : ∀ q : ℤ, h * q ∈ G := fun q => by
      have := G.zsmul_mem hh q
      rwa [smul_eq_mul, mul_comm] at this
    have first := (lifts x hx).1
    have second := (lifts (δ - x) (by rw [C.odd]; exact neg_ne_zero.2 hx)).1
    have hδG : δ ∈ G := by
      -- `x % h - δ` and `(δ - x) % h - δ` sum to `-δ` modulo `h`
      have := G.sub_mem (G.neg_mem (G.add_mem first second))
        (mul (x / h + (δ - x) / h))
      rwa [show -(x % h - δ + ((δ - x) % h - δ)) - h * (x / h + (δ - x) / h) = δ by
        rw [Int.emod_def, Int.emod_def]
        ring] at this
    have := G.add_mem (G.add_mem first hδG) (mul (x / h))
    rwa [show x % h - δ + δ + h * (x / h) = x by rw [Int.emod_def]; ring] at this
  refine (AddSubgroup.closure_le G).2 ?_ C.a_mem
  rintro x (rfl | hx)
  exacts [hh, active x hx]

variable [CharZero K]

/-- **`PositivePeriod` for the measured `l`.**  `l` is the gcd of `a` and the exponents of the
counted pairs: `l ∣ a`, `l` is generated by them (`gen`), and it divides each of them on the
positions concerned (the field `grid`). -/
theorem positive_period_of_component {l : ℕ} (D : SmallSquareData N H δ P l a W Z)
    (C : LeadingComponent δ P h a f (Z 0)) (hla : (l : ℤ) ∣ (a : ℤ))
    (gen : (l : ℤ) ∈ AddSubgroup.closure (insert (a : ℤ) (countedShifts N H δ P a Z))) :
    PositivePeriod N l W := by
  refine D.positive_period C.a_le_δ C.δ_le C.a_pos hla ?_
  refine (AddSubgroup.closure_le _).2 ?_ gen
  rintro x (rfl | hx)
  exacts [D.a_mem_counted C, AddSubgroup.subset_closure (.inr hx)]

end SmallSquareData

/-- **`P' ∣ l`**, from the through-span grid of the last no-failure test: `P'` divides `a` and every
counted exponent.  Those two hypotheses are not produced here. -/
theorem dvd_measured {N H δ P P' l : ℤ} {a : ℕ} {Z : ℕ → ℤ → K} (ha : P' ∣ (a : ℤ))
    (grid : ∀ c ∈ SmallSquareData.countedShifts N H δ P a Z, P' ∣ c)
    (gen : l ∈ AddSubgroup.closure
      (insert (a : ℤ) (SmallSquareData.countedShifts N H δ P a Z))) : P' ∣ l := by
  refine Int.mem_zmultiples_iff.1 ((AddSubgroup.closure_le _).2 ?_ gen)
  rintro x (rfl | hx)
  exacts [Int.mem_zmultiples_iff.2 ha, Int.mem_zmultiples_iff.2 (grid x hx)]

end SkewExistenceAyb.AfterChange
