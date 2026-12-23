/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsPole

/-!
# From equal pole values to equal selections

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "The corresponding individual mate matrices therefore coincide at
this heat.  Undo their common invertible gauges.  The two membership tests (`eq:flags`) remain valid
on the regular squares, so their integer flags agree.  This restores equality at the original
heat."

Two heads `Gl Λ_1 Gr`, `Gl Λ_k Gr` with common regular invertible gauges (with regular inverses) and
padded inverses `Λ_1`, `Λ_k` of a regular square `M` for the selections `(C_1, I_1)`, `(C_k, I_k)`.
If their pole values agree, the pole values of `Λ_1`, `Λ_k` agree (`pv_eq_of_heads`); the diagonals
of `Λ M` and `M Λ` are the indicators of the selections (`IsPaddedInverse.flags_left`,
`IsPaddedInverse.flags_right`), integers, so the selections agree, the padded inverses are equal by
uniqueness, and so are the heads (`heads_eq_of_pv_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {ι : K →+* LaurentSeries F}

/-- The pole value of the diagonal entry of `L M` is the indicator of the selection. -/
theorem pv_flags_left {M L : Matrix n n K} {C I : Finset n} (h : IsPaddedInverse M L C I)
    (j : n) : pv ι (L * M) j j = if j ∈ C then 1 else 0 := by
  have := h.flags_left j
  simp only [pv, Matrix.of_apply, this]
  split_ifs <;> simp

/-- The pole value of the diagonal entry of `M L` is the indicator of the selection. -/
theorem pv_flags_right {M L : Matrix n n K} {C I : Finset n} (h : IsPaddedInverse M L C I)
    (j : n) : pv ι (M * L) j j = if j ∈ I then 1 else 0 := by
  have := h.flags_right j
  simp only [pv, Matrix.of_apply, this]
  split_ifs <;> simp

/-- Equal pole values of two gauged heads give equal pole values of the padded inverses. -/
theorem pv_eq_of_heads {Gl Gr Gl' Gr' L L' : Matrix n n K} (hGl : Gl' * Gl = 1)
    (hGr : Gr * Gr' = 1) (rGl' : RegMat ι Gl') (rGr' : RegMat ι Gr') (rGl : RegMat ι Gl)
    (rGr : RegMat ι Gr) (rL : RegMat ι L) (rL' : RegMat ι L')
    (h : pv ι (Gl * L * Gr) = pv ι (Gl * L' * Gr)) : pv ι L = pv ι L' := by
  have e : ∀ Q : Matrix n n K, Gl' * (Gl * Q * Gr) * Gr' = Q := by
    intro Q
    calc Gl' * (Gl * Q * Gr) * Gr' = (Gl' * Gl) * Q * (Gr * Gr') := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [hGl, hGr, Matrix.one_mul, Matrix.mul_one]
  have key : ∀ Q : Matrix n n K, RegMat ι Q → pv ι Q = pv ι Gl' * pv ι (Gl * Q * Gr) * pv ι Gr' := by
    intro Q rQ
    conv_lhs => rw [← e Q]
    rw [pv_mul (rGl'.mul (rGl.mul rQ |>.mul rGr)) rGr', pv_mul rGl' ((rGl.mul rQ).mul rGr)]
  rw [key L rL, key L' rL', h]

/-- **Equal pole values of the two gauged heads give equal selections and equal heads.** -/
theorem heads_eq_of_pv_eq {M Gl Gr Gl' Gr' L L' : Matrix n n K} {C I C' I' : Finset n}
    (hL : IsPaddedInverse M L C I) (hL' : IsPaddedInverse M L' C' I') (hGl : Gl' * Gl = 1)
    (hGr : Gr * Gr' = 1) (rGl' : RegMat ι Gl') (rGr' : RegMat ι Gr') (rGl : RegMat ι Gl)
    (rGr : RegMat ι Gr) (rL : RegMat ι L) (rL' : RegMat ι L') (rM : RegMat ι M)
    (h : pv ι (Gl * L * Gr) = pv ι (Gl * L' * Gr)) :
    C = C' ∧ I = I' ∧ Gl * L * Gr = Gl * L' * Gr := by
  have hp := pv_eq_of_heads hGl hGr rGl' rGr' rGl rGr rL rL' h
  have hC : C = C' := by
    ext j
    have e1 := pv_flags_left (ι := ι) hL j
    have e2 := pv_flags_left (ι := ι) hL' j
    rw [pv_mul rL rM, hp, ← pv_mul rL' rM] at e1
    rw [e1] at e2
    by_cases h1 : j ∈ C <;> by_cases h2 : j ∈ C' <;> simp_all
  have hI : I = I' := by
    ext j
    have e1 := pv_flags_right (ι := ι) hL j
    have e2 := pv_flags_right (ι := ι) hL' j
    rw [pv_mul rM rL, hp, ← pv_mul rM rL'] at e1
    rw [e1] at e2
    by_cases h1 : j ∈ I <;> by_cases h2 : j ∈ I' <;> simp_all
  subst hC hI
  have : L = L' := hL.unique hL'
  subst this
  exact ⟨rfl, rfl, rfl⟩

end SkewRestorationClock.Operators
