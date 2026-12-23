/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2TwoFrames.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.LastColumn

/-!
# `eq:two-frames` from the initial and terminal sums

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "For positive width let `A, B = A^*` be a neutral projection and its turned choice
through `K`, and `A', B' = (A')^*` such a pair through `E`. ... The initial and terminal sums are
common on the two originals, and each neutral agrees with its initial off the first row and with its
terminal on `R_0`.  Hence `A + B - A' - B' = α E_0`."

Let `I`, `J` be the initial heads of the two readings of the first original (through `K`) and
`I'`, `J'` those of the second (through `E`); the terminal heads are `T = J^*`, `T^- = I^*`
(reflection).  The hypotheses:

* `hsum`: the initial sums agree, `I + J = I' + J'`;
* `hoff`: each neutral agrees with the initial head of its reading off the first row
  (`A = I`, `B = J`, `A' = I'`, `B' = J'` in the rows `i ≠ 0`);
* `hterm`: each neutral agrees with the terminal head of its reading on `R_0`
  (`A x = J^* x`, `B x = I^* x`, `A' x = J'^* x`, `B' x = I'^* x`).

Then `A + B - A' - B'` vanishes off the first row and on `R_0` (by `adj` of `hsum`), so it is a
multiple of `E_0` (`two_frames`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **`eq:two-frames`.** -/
theorem two_frames {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A B A' B' I J I' J' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hsum : I + J = I' + J')
    (hA : ∀ i j, i ≠ 0 → A i j = I i j) (hB : ∀ i j, i ≠ 0 → B i j = J i j)
    (hA' : ∀ i j, i ≠ 0 → A' i j = I' i j) (hB' : ∀ i j, i ≠ 0 → B' i j = J' i j)
    (tA : ∀ x, rhoRow w W ⬝ᵥ x = 0 → A *ᵥ x = adj (gram w W) J *ᵥ x)
    (tB : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B *ᵥ x = adj (gram w W) I *ᵥ x)
    (tA' : ∀ x, rhoRow w W ⬝ᵥ x = 0 → A' *ᵥ x = adj (gram w W) J' *ᵥ x)
    (tB' : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B' *ᵥ x = adj (gram w W) I' *ᵥ x) :
    ∃ α : K, A + B - A' - B' = α • E0 w W := by
  set Δ := A + B - A' - B' with hΔ
  have hoff : ∀ i j, i ≠ 0 → Δ i j = 0 := by
    intro i j hi
    simp only [hΔ, Matrix.sub_apply, Matrix.add_apply, hA i j hi, hB i j hi, hA' i j hi,
      hB' i j hi]
    have := congrFun (congrFun hsum i) j
    simp only [Matrix.add_apply] at this
    linear_combination this
  have hker : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Δ *ᵥ x = 0 := by
    intro x hx
    have h1 : adj (gram w W) I + adj (gram w W) J - adj (gram w W) I' - adj (gram w W) J' = 0 := by
      have e : adj (gram w W) I + adj (gram w W) J = adj (gram w W) I' + adj (gram w W) J' := by
        rw [← adj_add, ← adj_add, hsum]
      calc _ = (adj (gram w W) I + adj (gram w W) J) - (adj (gram w W) I' + adj (gram w W) J') := by
            abel
        _ = 0 := by rw [e, sub_self]
    have : Δ *ᵥ x = (adj (gram w W) I + adj (gram w W) J - adj (gram w W) I' -
        adj (gram w W) J') *ᵥ x := by
      simp only [hΔ, Matrix.sub_mulVec, Matrix.add_mulVec, tA x hx, tB x hx, tA' x hx, tB' x hx]
      abel
    rw [this, h1, Matrix.zero_mulVec]
  have hrank := free_action_rank_one hW Δ hker
  refine ⟨Δ 0 (Fin.last w) / constantCoeff W, ?_⟩
  ext i j
  have h1 := congrFun (hrank (Pi.single j 1)) i
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h1
  have hρ : rhoRow w W ⬝ᵥ (Pi.single j (1 : K)) = rhoRow w W j := by simp [dotProduct_single]
  rw [hρ] at h1
  have hlast : (Δ *ᵥ lastVec w) i = Δ i (Fin.last w) := by
    rw [lastVec, mulVec_single_apply]
  rw [hlast] at h1
  simp only [Matrix.smul_apply, E0, Matrix.vecMulVec_apply, e0, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi
    have : Δ 0 j = rhoRow w W j / constantCoeff W * Δ 0 (Fin.last w) := by
      simpa [Matrix.col_apply] using h1
    simp only [Pi.single_eq_same, one_mul]
    rw [show Δ 0 j = Δ 0 j from rfl, this]
    field_simp
  · rw [hoff i j hi]
    have h2 : Δ i (Fin.last w) = 0 := hoff i _ hi
    simp [Pi.single_apply, hi]
