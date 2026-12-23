/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSwapAssemble.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSwapRef
import SkewRestorationClock.Operators.HeadsPerIndex

/-!
# The mate reference is a source head modulo `E_0`, from first-row data

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:transverse`): "Any included head whose reflection is included
differs from its reference by a multiple of `E_0`" and "the source has its own references".

`hswap_core`: for a reference `A` and a source head `X` with partner `Y` (the other reading), if `A
- X` is
a first-row matrix, `X + Y` differs from `A + A^*` in the first row only, and `Y = X^* + c E_0`,
then
`A = X + c' E_0`.  `hswap_plain` and `hswap_turned` supply `Y = X^* + c E_0` from the star duality
of the
source and the shift of its heads between the internal windows `1` and `M - 1` modulo `K E_0`
(`HeadsSourceShift`), with `X = F_1^+` and `X = F_1^-`.  `rowdiff_of_init` gives the first-row form
of
`A - X` from the first-row forms of the mate head at `s₀` and of the source head at the window `1`
against
a common initial block, which is the form the board lemmas `enter_zero_of_plus` and the equal
initial
blocks supply.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

theorem hswap_core (hW : constantCoeff W ≠ 0) (A X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (δ ψ : Fin (w + 1) → K) (hAX : A - X = Matrix.vecMulVec (e0 w) δ)
    (hXY : (X + Y) - (A + adj (gram w W) A) = Matrix.vecMulVec (e0 w) ψ)
    (hYX : ∃ c : K, Y = adj (gram w W) X + c • E0 w W) :
    ∃ c : K, A = X + c • E0 w W := by
  obtain ⟨c, hc⟩ := hYX
  refine ref_eq_of_firstRow hW A X δ (c • rhoRow w W - ψ) hAX ?_
  have hE : E0 w W = Matrix.vecMulVec (e0 w) (rhoRow w W) := rfl
  have h1 : (A + adj (gram w W) A) - (X + adj (gram w W) X) =
      c • E0 w W - ((X + Y) - (A + adj (gram w W) A)) := by
    rw [hc]; abel
  rw [h1, hXY, hE]
  ext i j
  simp [Matrix.vecMulVec_apply, mul_sub]
  ring

/-- **`hswap`, plain reading.** -/
theorem hswap_plain (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hP : ∃ c : K, Fp (M - 1) = Fp 1 + c • E0 w W)
    (hstar : Fp (M - 1) = adj (gram w W) (Fm 1))
    (δ ψ : Fin (w + 1) → K) (hAX : A - Fp 1 = Matrix.vecMulVec (e0 w) δ)
    (hXY : (Fp 1 + Fm 1) - (A + adj (gram w W) A) = Matrix.vecMulVec (e0 w) ψ) :
    ∃ c : K, A = Fp 1 + c • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  obtain ⟨c, hc⟩ := hP
  refine hswap_core hW A (Fp 1) (Fm 1) δ ψ hAX hXY ⟨c, ?_⟩
  have : Fm 1 = adj (gram w W) (Fp (M - 1)) := by rw [hstar, adj_adj hGu hsym]
  rw [this, hc, adj_add, adj_smul, adj_E0 hW]

/-- **`hswap`, turned reading.** -/
theorem hswap_turned (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hM : ∃ c : K, Fm (M - 1) = Fm 1 + c • E0 w W)
    (hstar : Fp 1 = adj (gram w W) (Fm (M - 1)))
    (δ ψ : Fin (w + 1) → K) (hAX : A - Fm 1 = Matrix.vecMulVec (e0 w) δ)
    (hXY : (Fm 1 + Fp 1) - (A + adj (gram w W) A) = Matrix.vecMulVec (e0 w) ψ) :
    ∃ c : K, A = Fm 1 + c • E0 w W := by
  obtain ⟨c, hc⟩ := hM
  refine hswap_core hW A (Fm 1) (Fp 1) δ ψ hAX hXY ⟨c, ?_⟩
  rw [hstar, hc, adj_add, adj_smul, adj_E0 hW]

/-- **The first-row form of `A - X` from a common initial block.**  If the mate head `B` at `s₀` and
the
source head `X` both differ from `P0` in the first row only, and `A = B + c E_0`, then `A - X` is a
first-row matrix. -/
theorem rowdiff_of_init (P0 B X A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K)
    (δ₁ δ₂ : Fin (w + 1) → K) (hB : B - P0 = Matrix.vecMulVec (e0 w) δ₁)
    (hX : X - P0 = Matrix.vecMulVec (e0 w) δ₂) (hA : A = B + c • E0 w W) :
    A - X = Matrix.vecMulVec (e0 w) (δ₁ - δ₂ + c • rhoRow w W) := by
  have hE : E0 w W = Matrix.vecMulVec (e0 w) (rhoRow w W) := rfl
  have h1 : B = P0 + Matrix.vecMulVec (e0 w) δ₁ := by rw [← hB]; abel
  have h2 : X = P0 + Matrix.vecMulVec (e0 w) δ₂ := by rw [← hX]; abel
  rw [hA, h1, h2, hE]
  ext i j
  simp [Matrix.vecMulVec_apply, mul_add, mul_sub]
  ring

end SkewRestorationClock.Operators
