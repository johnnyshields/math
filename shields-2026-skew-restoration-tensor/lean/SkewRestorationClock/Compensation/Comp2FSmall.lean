/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FSmall.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Windows.BordersDeriv
import SkewRestorationClock.Windows.BordersLoc

/-!
# Differentiating a congruence modulo a prime along a direction that varies it

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "Differentiate it logarithmically by `f°_{a,v}`", for the
congruence `eq:normal-border` modulo `(f, z^{m+1})` at a maximum normal `f = h_S + γ`.

`FSmall.deriv` (Windows) differentiates a congruence modulo `f` along a derivation `D` of `Λ`
with `D f = 0`.  For `D f ≠ 0` a congruence is not preserved: `z = f` is `FSmall f` and `D z = D f`
need not be (`FSmall` of a nonzero constant is false).  The exact statement is the correction
formula: every `FSmall f` element is `z = f q` with `q` regular at `f` (`FSmall.exists_reg`), and
`D z - (D f) q` is again `FSmall f` (`FSmall.deriv_correction`).  Hence the derivative of a
congruence is a congruence exactly when `(D f) q` is `FSmall f` for the quotient `q`, in particular
when `D f` is itself `FSmall f` (the direction is tangent to the normal: `FSmall.deriv_of_tangent`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon

variable {f : Lambda}

/-- `q ∈ Λ_{(f)}`: a fraction with denominator outside `(f)`. -/
def Reg (f : Lambda) (q : LambdaField) : Prop :=
  ∃ c b : Lambda, b ∉ Ideal.span {f} ∧ q * algebraMap Lambda LambdaField b =
    algebraMap Lambda LambdaField c

theorem Reg.of_lambda (hf : Prime f) (c : Lambda) : Reg f (algebraMap Lambda LambdaField c) := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  exact ⟨c, 1, fun h => hprime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem nonmem_ne_zero {b : Lambda} (hb : b ∉ Ideal.span {f}) : b ≠ 0 := by
  rintro rfl
  exact hb (Ideal.zero_mem _)

/-- **A small element is `f` times a regular one.** -/
theorem FSmall.exists_reg {z : LambdaField} (hz : FSmall f z) :
    ∃ q, Reg f q ∧ z = algebraMap Lambda LambdaField f * q := by
  obtain ⟨a, b, ha, hb, hzb⟩ := hz
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  have hb0 : algebraMap Lambda LambdaField b ≠ 0 := by
    intro h
    exact nonmem_ne_zero hb ((IsFractionRing.injective Lambda LambdaField)
      (by rw [h, map_zero]))
  refine ⟨algebraMap Lambda LambdaField g / algebraMap Lambda LambdaField b,
    ⟨g, b, hb, div_mul_cancel₀ _ hb0⟩, ?_⟩
  rw [mul_div_assoc', eq_div_iff hb0, hzb, map_mul]
  ring

/-- `f · q` is small for `q` regular. -/
theorem FSmall.mul_reg_self (hf : Prime f) {q : LambdaField} (hq : Reg f q) :
    FSmall f (algebraMap Lambda LambdaField f * q) := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨c, b, hb, hqb⟩ := hq
  refine ⟨f * c, b, ?_, hb, ?_⟩
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
  · rw [map_mul]; linear_combination (algebraMap Lambda LambdaField f) * hqb

/-- A small element times a regular one is small. -/
theorem FSmall.mul_reg (hf : Prime f) {x q : LambdaField} (hx : FSmall f x) (hq : Reg f q) :
    FSmall f (x * q) := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨a, b, ha, hb, hxb⟩ := hx
  obtain ⟨c, b', hb', hqb⟩ := hq
  refine ⟨a * c, b * b', Ideal.mul_mem_right _ _ ha, fun h => ?_, ?_⟩
  · rcases hprime.mem_or_mem h with h | h
    · exact hb h
    · exact hb' h
  · rw [map_mul, map_mul]
    linear_combination (q * algebraMap Lambda LambdaField b') * hxb +
      (algebraMap Lambda LambdaField a) * hqb

theorem FSmall.add (hf : Prime f) {x y : LambdaField} (hx : FSmall f x) (hy : FSmall f y) :
    FSmall f (x + y) := by
  have := FSmall.sub hf hx (FSmall.sub hf (FSmall.zero hf) hy)
  simpa using this

/-- A derivation of `Frac Λ` is *local at `f`* when it maps `Λ` into the fractions with denominator
prime to `f`.  (The derivations of the variations `D 𝓗 = 𝓗 f°` of the head coefficients are
`Frac Λ`-valued, not `Λ`-valued; their values on the letters are regular at `f` when the head
entries are.) -/
def LocDer (f : Lambda) (D : DerOn LambdaField) : Prop :=
  ∀ a : Lambda, FLoc f (D (algebraMap Lambda LambdaField a))

/-- **A local derivation maps regular elements to regular elements.** -/
theorem FLoc.deriv_of_loc (hf : Prime f) {D : DerOn LambdaField} (hD : LocDer f D)
    {x : LambdaField} (hx : FLoc f x) : FLoc f (D x) := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨a, b, hb, hxb⟩ := hx
  have hb0 : algebraMap Lambda LambdaField b ≠ 0 := by
    intro h
    exact nonmem_ne_zero hb ((IsFractionRing.injective Lambda LambdaField)
      (by rw [h, map_zero]))
  have h1 : D x * algebraMap Lambda LambdaField b =
      D (algebraMap Lambda LambdaField a) - x * D (algebraMap Lambda LambdaField b) := by
    have := congrArg D hxb
    rw [derOn_mul] at this
    linear_combination this
  have hy : FLoc f (D (algebraMap Lambda LambdaField a) - x * D (algebraMap Lambda LambdaField b)) :=
    by simpa [sub_eq_add_neg] using FLoc.add hf (hD a) (FLoc.neg (FLoc.mul hf ⟨a, b, hb, hxb⟩ (hD b)))
  obtain ⟨c, e, he, hye⟩ := hy
  refine ⟨c, b * e, fun h => ?_, ?_⟩
  · rcases hprime.mem_or_mem h with h | h
    · exact hb h
    · exact he h
  · rw [map_mul]
    calc D x * (algebraMap Lambda LambdaField b * algebraMap Lambda LambdaField e)
        = (D x * algebraMap Lambda LambdaField b) * algebraMap Lambda LambdaField e := by ring
      _ = algebraMap Lambda LambdaField c := by rw [h1]; exact hye

/-- **The derivative of a congruence modulo `f` along a local `D` with `D f ≠ 0`.**  For `z` small,
`z = f q` with `q` regular, and `D z - (D f) q` is again `FSmall f`. -/
theorem FSmall.deriv_correction (hf : Prime f) {D : DerOn LambdaField} (hD : LocDer f D)
    {z : LambdaField} (hz : FSmall f z) :
    ∃ q, Reg f q ∧ z = algebraMap Lambda LambdaField f * q ∧
      FSmall f (D z - D (algebraMap Lambda LambdaField f) * q) := by
  obtain ⟨q, hq, rfl⟩ := FSmall.exists_reg hz
  refine ⟨q, hq, rfl, ?_⟩
  have h1 : D (algebraMap Lambda LambdaField f * q) - D (algebraMap Lambda LambdaField f) * q =
      algebraMap Lambda LambdaField f * D q := by
    rw [derOn_mul]; ring
  rw [h1]
  exact FSmall.mul_reg_self hf (FLoc.deriv_of_loc hf hD hq)

/-- **Tangent directions preserve the congruence.**  If `D f` is itself small (the direction keeps
the normal `f = 0`), the derivative of a small element is small. -/
theorem FSmall.deriv_of_tangent (hf : Prime f) {D : DerOn LambdaField} (hD : LocDer f D)
    (htan : FSmall f (D (algebraMap Lambda LambdaField f))) {z : LambdaField} (hz : FSmall f z) :
    FSmall f (D z) := by
  obtain ⟨q, hq, -, hc⟩ := FSmall.deriv_correction hf hD hz
  have h := FSmall.add hf hc (FSmall.mul_reg hf htan hq)
  simpa using h

/-- **The obstruction.**  Without tangency the derivative of a small element need not be small:
`f` is small, and `D f` is small only if `D f ∈ (f)`. -/
theorem fsmall_self (hf : Prime f) : FSmall f (algebraMap Lambda LambdaField f) := by
  have := FSmall.mul_reg_self hf (Reg.of_lambda hf (1 : Lambda))
  simpa using this

end SkewRestorationClock.Compensation
