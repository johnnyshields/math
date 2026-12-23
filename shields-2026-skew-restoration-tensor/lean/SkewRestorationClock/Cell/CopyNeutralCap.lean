/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyNeutralCap.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyNeutral
import SkewRestorationClock.Cell.CopyWindow

/-!
# The neutral-head step of the paired sum from one cap pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`eq:free-first`): "On the source a free neutral head and the terminal head act alike on
`R_0`, and the terminal sum is common by `lem:paired`."

`neutral_eq_adj_of_cap`: if `Nt = N^*` and the turned neutral head `Nt` agrees off the first row
with a turned initial head `J` (`InitialCap J Nt`), then `N x = J^* x` on `R_0`.
`hneut_of_cap_pair`: the neutral pair `N, Nt` of one reading agrees on `R_0` with the terminal sum
`E.T(1) + E.T(-1)` of the end heads of the mate, when the initial caps `InitialCap I N`,
`InitialCap J Nt` hold for initial heads `I, J` of an original with `E.A(1) + E.A(-1) = I + J`
(the common initial sum, `Compensation.hsum_of_profiles'`): no second neutral pair is needed.
For a strip source the inputs are `capIdentification_strip_pair` (`cA`: `.2.1`, `cB`: `.1`),
`neutralHeadTurn_eq_adj` (`hBA`), `N = neutralHead ω R p a`, `Nt = neutralHeadTurn ω R p k`,
`I = neutralHead ω A p 0`, `J = neutralHeadTurn ω A p 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Compensation Matrix PowerSeries

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **A turned cap gives the neutral head on `R_0`.** -/
theorem neutral_eq_adj_of_cap (hW : constantCoeff W ≠ 0)
    (N Nt J : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hBA : Nt = adj (gram w W) N)
    (cB : InitialCap J Nt) (x : Fin (w + 1) → K) (hx : rhoRow w W ⬝ᵥ x = 0) :
    N *ᵥ x = adj (gram w W) J *ᵥ x := by
  have hG := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) W
  have h1 : N = adj (gram w W) Nt := by rw [hBA, adj_adj hG hs]
  have h2 : adj (gram w W) (Nt - J) *ᵥ x = 0 :=
    adj_first_row_kills W (Nt - J) (fun i j hi => by
      simp only [Matrix.sub_apply, cB i j hi, sub_self]) x hx
  rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at h2
  rw [h1]; exact h2

/-- **`hneut` from one cap pair.** -/
theorem hneut_of_cap_pair (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (N Nt I J : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hBA : Nt = adj (gram w W) N)
    (cA : InitialCap I N) (cB : InitialCap J Nt) (hsum : E.A 1 + E.A (-1) = I + J)
    (x : Fin (w + 1) → K) (hx : rhoRow w W ⬝ᵥ x = 0) :
    (N + Nt) *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hG := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) W
  have hNN : N = adj (gram w W) Nt := by rw [hBA, adj_adj hG hs]
  have e1 := neutral_eq_adj_of_cap hW N Nt J hBA cB x hx
  have e2 := neutral_eq_adj_of_cap hW Nt N I hNN cA x hx
  have hT1 : E.T 1 = adj (gram w W) (E.A (-1)) := E.turn 1
  have hT2 : E.T (-1) = adj (gram w W) (E.A 1) := by
    have := E.turn (-1); rwa [neg_neg] at this
  rw [Matrix.add_mulVec, e1, e2, hT1, hT2, ← Matrix.add_mulVec, ← adj_add, ← adj_add,
    add_comm (E.A (-1)) (E.A 1), hsum, add_comm J I]

end SkewRestorationClock.Cell
