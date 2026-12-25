/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersLift.lean (cited clock)
import SkewRestorationClock.Windows.BordersLoc

/-!
# Congruences in the letters below a large prime are identities

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent and in the proper parts of
the children, so the products use only `h_1, …, h_{p-1}` and lift off the normal."

If `f` is prime and involves the letter `h_s`, an element `a / b` of `Frac Λ` with `a` free of `h_s`
that lies in `f Λ_{(f)}` is zero (`fsmall_free_eq_zero`): a nonzero polynomial free of `h_s` is not
divisible by `f`.  Hence a congruence modulo `f` between elements built from letters different from
`h_s` is an equality (`eq_of_fsmall_sub`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators MvPolynomial

/-- A nonzero polynomial free of a letter of `f` is not divisible by `f`. -/
theorem not_dvd_of_free {f a : Lambda} {s : ℕ+} (hs : s ∈ f.vars) (ha : s ∉ a.vars)
    (ha0 : a ≠ 0) : a ∉ Ideal.span {f} := by
  intro h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have hf0 : f ≠ 0 := fun h0 => by rw [h0] at hs; simp at hs
  have hg0 : g ≠ 0 := fun h0 => ha0 (by rw [h0, zero_mul])
  have := degreeOf_mul_eq (n := s) hg0 hf0
  have h1 : (g * f).degreeOf s = 0 := by
    by_contra hne
    exact ha (mem_vars_iff_degreeOf_ne_zero.2 hne)
  have h2 : f.degreeOf s ≠ 0 := mem_vars_iff_degreeOf_ne_zero.1 hs
  omega

/-- **An `f`-small element built from letters other than `h_s` vanishes.** -/
theorem fsmall_free_eq_zero {f : Lambda} (hf : Prime f) {s : ℕ+} (hs : s ∈ f.vars) {a b : Lambda}
    (ha : s ∉ a.vars) (hb : b ≠ 0) {x : LambdaField}
    (hx : x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a)
    (hsm : FSmall f x) : x = 0 := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨a', b', ha', hb', hxb⟩ := hsm
  have key : algebraMap Lambda LambdaField (a * b') = algebraMap Lambda LambdaField (a' * b) := by
    simp only [map_mul]
    rw [← hx, ← hxb]; ring
  have key' := (IsFractionRing.injective Lambda LambdaField) key
  have hmem : a * b' ∈ Ideal.span {f} := by
    rw [key']; exact Ideal.mul_mem_right _ _ ha'
  have ha0 : a = 0 := by
    by_contra hne
    rcases hprime.mem_or_mem hmem with h | h
    · exact not_dvd_of_free hs ha hne h
    · exact hb' h
  have : algebraMap Lambda LambdaField b ≠ 0 := fun h =>
    hb ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  rw [ha0, map_zero] at hx
  exact (mul_eq_zero.1 hx).resolve_right this

/-- Two elements of `Frac Λ` of the form `a / b` with `a` free of `h_s` that differ by an `f`-small
element are equal. -/
theorem eq_of_fsmall_sub {f : Lambda} (hf : Prime f) {s : ℕ+} (hs : s ∈ f.vars)
    {x y : LambdaField} {a b : Lambda} (ha : s ∉ a.vars) (hb : b ≠ 0)
    (hxy : (x - y) * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a)
    (hsm : FSmall f (x - y)) : x = y :=
  sub_eq_zero.1 (fsmall_free_eq_zero hf hs ha hb hxy hsm)

end SkewRestorationClock.Windows
