/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilMain.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CeilArith

/-!
# `lem:ceiling` from the long-component inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`).  The proof of the paper has three parts.

1. *Reach bound* (proved here, `CeilTop`, `CeilReach`, `CeilBound`, `CeilArith`): `OrderedStep` at
   `T = U` gives a greatest corner with simultaneous ends, a cut after `w` bounds it, and
   `U ≤ max {w, p + w - 2 (k + 1) q}`; with `x ≤ 2 (k + 1) q` this gives `U ≤ h + L₁`.
2. *The long component* (`CeilSymmetric`, a named input): when `x > 2 (k + 1) q` the greatest
   corner `[γ, y]` satisfies `U > (p + w)/2`; it is the one such component and equals its
   reflection, `γ + y = p + w`.
3. *The copy identity* (`CeilCopy`, a named input): `eq:copy` `Z^{[h]}(γ + n) = Z^{[h]}(n)` for
   `0 < n < U - h`; with `n = x - γ` it gives `θ_x = θ_n = 0`, a contradiction
   (proved here from the two inputs).

`ceiling_of` assembles these: `Ceiling` follows from `OrderedStep`, the level skew of `Z`,
`CeilSymmetric` and `CeilCopy`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **The long component is symmetric** (input).  If `U > h + L₁`, `U ≥ q`, `U > (p + w)/2`, a greatest
corner `(a, c)`, `c - a = U`, `a > w`, of the `t = 0` inverse of one of the four strips has
`a + c = p + w`:
there is one component this long, and it coincides with its reflection. -/
def CeilSymmetric : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
    ((h : ℤ) + depthL1 p w q h b x < indU S₁ S₂ S₃ S₄) →
    ∀ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) →
    ∀ a c : Fin p, (a : ℕ) + indU S₁ S₂ S₃ S₄ = c → constM S.L a c ≠ 0 →
    q ≤ indU S₁ S₂ S₃ S₄ → w < (a : ℕ) →
    p + w < 2 * indU S₁ S₂ S₃ S₄ → (a : ℕ) + c = p + w

/-- **`eq:copy`** (input).  For the symmetric greatest component `[γ, y]` (`γ = a`, `y = c`,
`γ + y = p + w`, `w < γ`, `q ∣ γ`, `2 γ < x`) of a failing context, `Z^{[h]}(γ + n) = Z^{[h]}(n)`
for `0 < n < U - h`, where `Z^{[h]}(m) = Z_{-h}(h + m)`. -/
def CeilCopy : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
    ((h : ℤ) + depthL1 p w q h b x < indU S₁ S₂ S₃ S₄) →
    ∀ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) →
    ∀ a c : Fin p, (a : ℕ) + indU S₁ S₂ S₃ S₄ = c → constM S.L a c ≠ 0 →
    (a : ℕ) + c = p + w → w < (a : ℕ) → q ∣ (a : ℕ) → 2 * (a : ℕ) < x →
    ∀ n : ℕ, 0 < n → n + h < indU S₁ S₂ S₃ S₄ →
      sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) = sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n)

/-- **`lem:ceiling`**, from `OrderedStep`, the level skew of `Z`, and the two long-component
inputs. -/
theorem ceiling_of (hSk : LevelSkewHorizon) (hO : OrderedStep) (hSym : CeilSymmetric)
    (hCopy : CeilCopy) : Ceiling := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  by_contra hgt
  push Not at hgt
  have hs := ctx.setting
  have hZsk := (hSk p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have hq2 := hs.hq
  have hq : 0 < q := by omega
  have h2q := two_mul_le_of_dvd_lt hq hs.hqp hs.hqd
  have hwp := hs.hw
  have e1 := Nat.div_add_mod w q
  have e2 : w % q < q := Nat.mod_lt _ hq
  have e3 : 2 * (w / q + 1) * q = 2 * (q * (w / q)) + 2 * q := by ring
  by_cases hxk : x ≤ 2 * (w / q + 1) * q
  · -- first case: the reach bound alone
    have hL1 : (q : ℤ) ≤ depthL1 p w q h b x := by
      by_cases hHM : HeadMeets (redMat S₁ S₂ S₃) h q w
      · exact depthL1_ge_q_head hs (hs.chosen.2.1 hHM)
      · obtain ⟨h2x, hpriv⟩ := private_lt_reflect hs hZsk hHM
        exact depthL1_ge_q_private hs h2x hpriv
    have hUq : q ≤ indU S₁ S₂ S₃ S₄ := by omega
    exact absurd (case1_arith hq h2q hwp hxp hxk (top_reach_bound hO ctx hUq)) (not_le.mpr hgt)
  · -- second case: the long component
    push Not at hxk
    have hHM : ¬ HeadMeets (redMat S₁ S₂ S₃) h q w := fun hm => by
      have := hs.chosen.2.1 hm
      rw [e3] at hxk
      omega
    obtain ⟨h2x, hpriv⟩ := private_lt_reflect hs hZsk hHM
    rw [e3] at hxk
    have hxw : w < x := by omega
    have hx2q : 2 * q ≤ x := by omega
    have hL1 := depthL1_ge_reflect (b := b) hxw hx2q hxh
    have hUgt : (p : ℤ) + w - x < indU S₁ S₂ S₃ S₄ := by omega
    have hUq : q ≤ indU S₁ S₂ S₃ S₄ := by omega
    have hU2 : p + w < 2 * indU S₁ S₂ S₃ S₄ := by omega
    obtain ⟨S, hSm, -, a, c, hac, hne, hsim⟩ := top_corner hO ctx (by omega)
    obtain ⟨hbw, hbU⟩ := hsim hUq
    obtain ⟨h1, h2, h3, h4⟩ := strip_headData ctx
    have hHD : HeadData w S := by
      rcases hSm with rfl | rfl | rfl | rfl <;> assumption
    have hwa : w < (a : ℕ) := by
      by_contra hcon
      push Not at hcon
      have hcw : (c : ℕ) ≤ w := by
        by_contra h'
        push Not at h'
        exact hne (L0_cut_zero hHD hcon h')
      omega
    have hsym := hSym p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hgt S hSm a c hac hne hUq hwa hU2
    have hqa : q ∣ (a : ℕ) := by
      have haZ : ((a : ℕ) : ℤ) ≡ 0 [ZMOD q] := by
        have h1 : ((a : ℕ) : ℤ) = (c : ℕ) - (indU S₁ S₂ S₃ S₄ : ℕ) := by omega
        rw [h1]
        have := hbU.sub_right ((indU S₁ S₂ S₃ S₄ : ℕ) : ℤ)
        simpa using this
      have := Int.modEq_zero_iff_dvd.mp haZ
      exact_mod_cast this
    have h2a : 2 * (a : ℕ) < x := by omega
    have hcp := hCopy p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hgt S hSm a c hac hne hsym hwa hqa
      h2a (x - a) (by omega) (by omega)
    -- the shift `n = x - a` is a multiple of `q` below the least active shift
    have hqn : q ∣ x - (a : ℕ) := Nat.dvd_sub hqx hqa
    have hθn : theta (redMat S₁ S₂ S₃) h q (x - a) = 0 := by
      by_contra hne'
      have hact : ActiveShift (redMat S₁ S₂ S₃) h q (x - a) := ⟨by omega, by omega, hne'⟩
      have := hs.chosen.2.2 hHM _ hact
      omega
    have hθn' : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + (x - a)) = 0 := by
      have := hθn
      unfold theta at this
      rwa [if_pos hqn] at this
    rw [hθn'] at hcp
    have hxa : h + (a : ℕ) + (x - a) = h + x := by omega
    rw [hxa] at hcp
    have hθx := hs.chosen.1.2.2
    unfold theta at hθx
    rw [if_pos hqx] at hθx
    exact hθx hcp

end SkewRestorationClock.Domino
