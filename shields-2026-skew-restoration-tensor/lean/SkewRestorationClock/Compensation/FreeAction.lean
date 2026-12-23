/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/FreeAction.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.LastColumn

/-!
# Agreement on `R_0` and the native head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action` and the paragraph after `lem:last-column`): "In either read,
if `J_a` is free with `a = 1` or `a = t`, its principal projection agrees on `R_0` with a native
neutral projection." and "If `J_t` is doubly free and not already native, `lem:free-action` gives
`X_t = y ρ`. ... Hence `J_t` is native".

`AgreesOnR0 W N B` says that the head block `B` agrees with `N` on `R_0 = ker ρ`.  The native
neutral projections differ only by multiples of `E_0`, which vanishes on `R_0`, so agreement with
either one is agreement with `A + c E_0` for some `c`.  For a head block `B = A + λ E_0 + X` of
`eq:head-split` agreement on `R_0` is exactly the vanishing of the deviation `X` on `R_0`
(`agreesOnR0_iff`), and `native_head_of_free_action` closes the paragraph after `lem:last-column`:
a free head with that agreement at the last internal index, forming a single-pair run with a stop
and satisfying the row test, equals the native head `A + λ E_0`.

`free_head_action_of_sum` records how `eq:two-frames` converts the differentiated border identity
`P v + B v = (A' + B') v` into the agreement `P v = A v` on `R_0`.

The content of `lem:free-action` itself (that the principal projection of a free head `J_a`,
`a ∈ {1, t}`, has this agreement, and that both ratios are gridded through `S` when `J_t` is
covered) is a statement about the boards of the mate and is not proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- The head block `B` agrees with `N` on `R_0 = ker ρ`. -/
def AgreesOnR0 (W : K⟦X⟧) (N B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Prop :=
  ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → B *ᵥ v = N *ᵥ v

theorem E0_mulVec_of_mem (W : K⟦X⟧) (v : Fin (w + 1) → K) (hv : rhoRow w W ⬝ᵥ v = 0) :
    E0 w W *ᵥ v = 0 := by
  rw [E0_mulVec, rhoLin_apply, hv, zero_smul]

/-- For a head `A + λ E_0 + X`, agreement on `R_0` with `A + c E_0` is the vanishing of `X` on
`R_0`. -/
theorem agreesOnR0_iff (W : K⟦X⟧) (A Xd : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (lam c : K) :
    AgreesOnR0 W (A + c • E0 w W) (A + lam • E0 w W + Xd) ↔
      ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → Xd *ᵥ v = 0 := by
  constructor
  · intro h v hv
    have := h v hv
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, E0_mulVec_of_mem W v hv] using this
  · intro h v hv
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, E0_mulVec_of_mem W v hv, h v hv]

/-- **The action of a free head on `R_0` from the paired sum.**  If `P v + B v = (A' + B') v` on
`R_0` (the differentiated normal border identity: the two source ends give `-(A' + B') v`, the
opposite child `-B v` and the free head `-P v`) and `A + B - A' - B' = α E_0` (`eq:two-frames`),
then `P` agrees with the reference `A` on `R_0`. -/
theorem free_head_action_of_sum (W : K⟦X⟧) (P A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (α : K) (htwo : A + B - A' - B' = α • E0 w W)
    (hsum : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → P *ᵥ v + B *ᵥ v = (A' + B') *ᵥ v) :
    AgreesOnR0 W A P := by
  intro v hv
  have h1 := hsum v hv
  have h2 : (A + B) *ᵥ v = (A' + B') *ᵥ v := by
    have e : A + B = A' + B' + α • E0 w W := by
      rw [← htwo]; abel
    rw [e, Matrix.add_mulVec, Matrix.smul_mulVec, E0_mulVec_of_mem W v hv, smul_zero, add_zero]
  rw [Matrix.add_mulVec] at h2
  have h3 : P *ᵥ v + B *ᵥ v = A *ᵥ v + B *ᵥ v := h1.trans h2.symm
  exact add_right_cancel h3

/-- **A free head at the last index is native.**  If the head block `B_t^+` of `eq:head-split`
agrees on `R_0` with a native neutral projection `A + c E_0`, forms a single-pair run with a stop
and satisfies the row test, then `B_t^+ = A + λ_t^+ E_0`, that is `X_t = 0`. -/
theorem native_head_of_free_action [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (t : ℕ) (R : RunData S S.X t 1) (hreach : FirstRowReach (S.X t))
    (c : K) (hagree : AgreesOnR0 W (S.A + c • E0 w W) (S.Bp t)) :
    S.Bp t = S.A + S.lamP t • E0 w W := by
  have hX : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X t *ᵥ v = 0 :=
    (agreesOnR0_iff W S.A (S.X t) (S.lamP t) c).mp (by rw [← S.plus t]; exact hagree)
  have h0 := native_of_free_action hW S S.X t R hreach hX
  rw [S.plus t, h0, add_zero]

end SkewRestorationClock.Compensation
