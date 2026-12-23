/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEntranceFrom.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEdgeRef
import SkewRestorationClock.Compensation.Comp2EnteringEdge
import SkewRestorationClock.Operators.HeadsNeighborsAssemble

/-!
# The entrance from the paired edge value at the entering edge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» (`lem:last-column`): "The
remaining contribution of `X_i, -X_i` in `eq:local-motion` is `-X_i U_u x`".

`enteringEdgeEntrance_of_pair`: let `j` be the predecessor of the run start `k` (a native or covered head
with `X_j = 0`), `d` the driver head, whose deviation vanishes on `R_0`.  If the paired edge value of the
edge `j → k` agrees with that of the references modulo `K E_0` for every `u ∈ R_0` (`EdgePairMod S u j d k`),
then the entrance holds at `k`: `X_k U_u x = 0` for `u, x ∈ R_0`.  Every other term of `eq:transverse` is a
multiple of `E_0` or of a deviation that vanishes, and `E_0 x = 0` for `x ∈ R_0`.

With `edgePairMod_of_common` (the paired edge value of the mate equals the source's, the Schur equality)
and `hsrc`, the entrance on the boards of a mate reduces to `hsrc` at the entering edge.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem enteringEdgeEntrance_of_pair {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (j d k : ℕ) (hXj : S.X j = 0)
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hPair : ∀ u : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u j d k) :
    EnteringEdgeEntrance S k := by
  intro u x hu hx
  obtain ⟨c, hc⟩ := transverse_identity S u hu j d k (hPair u hu)
  rw [act_eq_zero_of_vanish (S.X d) hXd u hu, mulMat_zero_series, hXj] at hc
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero, smul_zero, sub_zero, zero_smul,
    mul_zero, zero_add, zero_sub] at hc
  have e : E0 w W *ᵥ coeffVec w x = 0 := by
    rw [E0_mulVec, rhoLin_apply, hx, zero_smul]
  have e2 : (S.X k * mulMat w u * E0 w W) *ᵥ coeffVec w x = 0 := by
    rw [← Matrix.mulVec_mulVec, e]; simp
  have h1 := congrArg (fun N => N *ᵥ coeffVec w x) hc
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, e, e2, smul_zero, add_zero] at h1
  rw [Matrix.mulVec_mulVec]
  exact h1

end SkewRestorationClock.Compensation
