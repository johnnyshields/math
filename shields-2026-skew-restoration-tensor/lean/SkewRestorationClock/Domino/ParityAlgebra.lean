/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ParityAlgebra.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.MixedChain
import SkewRestorationClock.Domino.ExpAlgebra

/-!
# `eq:parity` from the sign-conjugation identity at `exp z`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`), the displayed parity `eq:parity`.

`TildeAtExp` is the identity `Ã = 1 - S A S` at `𝓗 = exp z`, entrywise in positive indices: the
two projections of a `MixedContrast` evaluate there, and the evaluations satisfy
`Ã_ij = δ_ij - (-1)^{i+j} A_ij`.  `parity_core` shows that this identity, together with the
lower triangular difference with diagonal `(-1)^i`, gives `A_ii = [i even]` and `A_ij = 0` for
`i < j`, `i ≡ j (mod 2)`; `expParity_of_tilde` assembles `ExpParity` from it.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- `(-1)^n` evaluates to itself. -/
theorem evaluates_negOnePow (n : ℕ) : Evaluates ((-1 : LambdaField) ^ n) ((-1 : ℚ) ^ n) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow]; exact Evaluates.one
  · rw [h.neg_one_pow, h.neg_one_pow]; exact Evaluates.one.neg

/-- The identity `Ã = 1 - S A S` at `𝓗 = exp z`, for the two projections of a mixed contrast. -/
def TildeAtExp : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → SignalInversionConcl S T →
      ∀ i j : Fin p, 0 < (i : ℕ) → 0 < (j : ℕ) →
        ∃ a b : ℚ, Evaluates (projConst S i j) a ∧ Evaluates (projConst T i j) b ∧
          b = (if i = j then 1 else 0) - (-1) ^ ((i : ℕ) + j) * a

/-- The parity of `X` from the relation `Y = 1 - S X S` at `exp z` and `X - Y` lower triangular
with diagonal `(-1)^i`. -/
theorem parity_core {p : ℕ} {X Y : Matrix (Fin p) (Fin p) LambdaField}
    (hlow : IsLower (X - Y)) (hdiag : ∀ i : Fin p, (X - Y) i i = (-1) ^ (i : ℕ))
    (hrel : ∀ i j : Fin p, 0 < (i : ℕ) → 0 < (j : ℕ) →
      ∃ a b : ℚ, Evaluates (X i j) a ∧ Evaluates (Y i j) b ∧
        b = (if i = j then 1 else 0) - (-1) ^ ((i : ℕ) + j) * a) :
    ParityAt X := by
  constructor
  · intro i hi
    obtain ⟨a, b, ha, hb, hab⟩ := hrel i i hi hi
    have hd : Evaluates ((X - Y) i i) (a - b) := by
      rw [Matrix.sub_apply]; exact ha.sub hb
    rw [hdiag i] at hd
    have := hd.unique (evaluates_negOnePow i)
    rw [if_pos rfl] at hab
    have hsq : (-1 : ℚ) ^ ((i : ℕ) + i) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsq] at hab
    have ha' : a = if Even (i : ℕ) then 1 else 0 := by
      rcases Nat.even_or_odd (i : ℕ) with h | h
      · rw [h.neg_one_pow] at this; rw [if_pos h]; linarith
      · rw [h.neg_one_pow] at this; rw [if_neg (Nat.not_even_iff_odd.mpr h)]; linarith
    rw [← ha']; exact ha
  · intro i j hi hij hpar
    have hj : 0 < (j : ℕ) := lt_of_lt_of_le hi (le_of_lt hij)
    obtain ⟨a, b, ha, hb, hab⟩ := hrel i j hi hj
    have hd : Evaluates ((X - Y) i j) (a - b) := by
      rw [Matrix.sub_apply]; exact ha.sub hb
    rw [hlow i j hij] at hd
    have := hd.unique Evaluates.zero
    rw [if_neg (ne_of_lt hij), hpar.neg_one_pow] at hab
    have ha0 : a = 0 := by linarith
    rw [← ha0]; exact ha

/-- **`ExpParity`** from the identity `Ã = 1 - S A S` at `exp z`. -/
theorem expParity_of_tilde (h : TildeAtExp) : ExpParity := by
  intro p r PF PG χ χ' S T hC hSig
  have hrel := h p r PF PG χ χ' S T hC hSig
  have hlow := hC.lower
  have hdiag := hC.diag
  constructor
  · intro hS
    have hT : T.isInp = true := by
      have := hC.kinds_ne
      cases hT' : T.isInp <;> cases hS' : S.isInp <;> simp_all
    refine parity_core (X := projConst S) (Y := projConst T) hlow (fun i => ?_) hrel
    rw [hdiag i, hS, hT]; simp
  · intro hT
    have hS : S.isInp = true := by
      have := hC.kinds_ne
      cases hT' : T.isInp <;> cases hS' : S.isInp <;> simp_all
    refine parity_core (X := projConst T) (Y := projConst S) ?_ (fun i => ?_) ?_
    · intro i j hij
      have := hlow i j hij
      rw [Matrix.sub_apply] at this ⊢
      linear_combination -this
    · have := hdiag i
      rw [Matrix.sub_apply] at this ⊢
      rw [hS, hT] at this
      simp at this
      linear_combination -this
    · intro i j hi hj
      obtain ⟨a, b, ha, hb, hab⟩ := hrel i j hi hj
      refine ⟨b, a, hb, ha, ?_⟩
      have hs : ((-1 : ℚ) ^ ((i : ℕ) + j)) * (-1) ^ ((i : ℕ) + j) = 1 := by
        rw [← mul_pow]; norm_num
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl] at hab ⊢
        have hsq : (-1 : ℚ) ^ ((i : ℕ) + i) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hsq] at hab ⊢; linarith
      · rw [if_neg hij] at hab ⊢
        linear_combination ((-1 : ℚ) ^ ((i : ℕ) + j)) * hab - a * hs

end SkewRestorationClock.Domino
