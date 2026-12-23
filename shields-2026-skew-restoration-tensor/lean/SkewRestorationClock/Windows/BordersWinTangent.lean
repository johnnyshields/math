/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinTangent.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersLift
import SkewRestorationClock.Windows.BordersDeriv
import SkewRestorationClock.Ribbon.Letters

/-!
# A direction fixing `χ` is tangent to the normal of the prime, for derivations of the fraction field

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "tangency from `D χ = 0`".

`fsmall_deriv_of_chi_zero`: let `f` be prime, `g = ∂_S f ∉ (f)`, and `D` a derivation of
`Frac Λ` with `D (f / g) = 0` and `D g` integral at `f`.  Then `D f` lies in `f Λ_{(f)}`
(`FSmall`).  This is `fsmall_deriv_of_chi_fixed` for derivations of the fraction field rather than
of `Λ`: the values `D h_k` of a variation `D H = H f°` are coefficients of a series over `Frac Λ`,
not elements of `Λ`, so a `Λ`-valued `D` need not exist.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem fsmall_deriv_of_chi_zero {f : Lambda} (hf : Prime f) {S : ℕ+}
    (hd : MvPolynomial.pderiv S f ∉ Ideal.span {f}) (D : DerOn LambdaField)
    (hχ : D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField
      (MvPolynomial.pderiv S f)) = 0)
    (hloc : FLoc f (D (algebraMap Lambda LambdaField (MvPolynomial.pderiv S f)))) :
    FSmall f (D (algebraMap Lambda LambdaField f)) := by
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hg0 : MvPolynomial.pderiv S f ≠ 0 := fun h => hd (h ▸ Ideal.zero_mem _)
  have hg : algebraMap Lambda LambdaField (MvPolynomial.pderiv S f) ≠ 0 :=
    fun h => hg0 ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  set F := algebraMap Lambda LambdaField f with hF
  set g := algebraMap Lambda LambdaField (MvPolynomial.pderiv S f) with hgdef
  have hFg : F = (F / g) * g := by field_simp
  have hDF : D F = F / g * D g := by
    have h1 := congrArg D hFg
    rw [derOn_mul, hχ] at h1
    simpa using h1
  obtain ⟨a1, b1, hb1, h1⟩ := hloc
  refine ⟨f * a1, MvPolynomial.pderiv S f * b1, Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self f), fun h => ?_, ?_⟩
  · rcases hprime.mem_or_mem h with h | h
    · exact hd h
    · exact hb1 h
  · rw [map_mul, map_mul, hDF, ← hgdef]
    calc F / g * D g * (g * algebraMap Lambda LambdaField b1)
        = F * (D g * algebraMap Lambda LambdaField b1) := by field_simp
      _ = F * algebraMap Lambda LambdaField a1 := by rw [h1]
