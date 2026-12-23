/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsEnter.lean (prime occurrences)
import SkewRestorationClock.Operators.Heads
import SkewRestorationClock.Operators.Border

/-!
# The decomposition of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`).

Write `B^σ = B_i^σ`, `A^σ` for the internal and initial head projections of the reading `σ = ±`,
`f_σ = e_0^T B^σ`.  If the first rows of `A^±` vanish and the nonfirst differences are opposite
(`B^+ - A^+` and `B^- - A^-` have opposite rows `i ≥ 1`, the consequence of `lem:include` on the
source), then `B^± - A^± = e f_± ± X` with `e_0^T X = 0` (`enter_decomposition`).  With the
paired entering derivative `Q^+ + Q^- = 0` the commutator identity `eq:comm` follows
(`lem_enter_comm`).

`eq:polar` is not proved: it needs the polarization of `eq:energy` at the entering edge.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **`lem:enter`, decomposition.** -/
theorem enter_decomposition (Bp Bm Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0)
    (hopp : ∀ i, i ≠ 0 → ∀ j, (Bp - Ap) i j + (Bm - Am) i j = 0) :
    ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K, (∀ j, X 0 j = 0) ∧
      Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X ∧
      Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X := by
  classical
  refine ⟨Matrix.of fun i j => if i = 0 then 0 else (Bp - Ap) i j, fun j => by simp, ?_, ?_⟩
  · ext i j
    rw [coeffVec_one_eq_single]
    by_cases hi : i = 0
    · subst hi; simp [Matrix.vecMulVec, hAp]
    · simp [Matrix.vecMulVec, hi]
  · ext i j
    rw [coeffVec_one_eq_single]
    by_cases hi : i = 0
    · subst hi; simp [Matrix.vecMulVec, hAm]
    · have := hopp i hi j
      simp only [Matrix.sub_apply] at this ⊢
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply, hi, if_false,
        zero_mul, zero_add, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination this

/-- **`lem:enter`, `eq:comm`.** -/
theorem lem_enter_comm (Bp Bm Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0)
    (hopp : ∀ i, i ≠ 0 → ∀ j, (Bp - Ap) i j + (Bm - Am) i j = 0)
    (hpair : ∀ u : K⟦X⟧, entering Bp (Bp - Ap) u + entering Bm (Bm - Am) u = 0) :
    ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K, (∀ j, X 0 j = 0) ∧
      Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X ∧
      Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X ∧
      ∀ u x : K⟦X⟧,
        ((Bp - Bm) * mulMat w (act X x) - mulMat w (act X x) * (Bp - Bm)) *ᵥ coeffVec w u =
          ((Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm)) *ᵥ coeffVec w x := by
  obtain ⟨X, hX0, hp, hm⟩ := enter_decomposition Bp Bm Ap Am hAp hAm hopp
  exact ⟨X, hX0, hp, hm, comm_identity Bp Bm Ap Am X _ _ hp hm hpair⟩

end SkewRestorationClock.Operators
