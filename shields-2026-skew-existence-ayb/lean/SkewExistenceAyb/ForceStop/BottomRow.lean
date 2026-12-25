/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceStop.Cycle

/-!
# `subsec:bottom-row`: the contradiction on the final class

The last step of `lem:force-stop`, from the row identity at the selected offset.  The inputs are the
outputs of the earlier subsections, stated on the cycle.
-/

namespace SkewExistenceAyb.ForceStop

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

/-- **The final class** (`subsec:bottom-row`).  At the address `x` (`-v` in the paper), with `a` the
shift `z` on the cycle, `n = D/z` and `R = (z/m') α_x Γ ≠ 0`:

* `edge`: all edges of the `D`-class except the one at `x` have increment `-R`
  (`subsec:edge-selection`);
* `eq`, `mean`: the full-window equation `E + L = 0` holds on the class except at `x`, and the
  visible part `E` has mean zero there;
* `transfer`, `lower`: the row identity `E_{x+v}(-v) = α_x E_v(-v)` and `E_v(-v) = 0`;
* `post`: the post part `L` is `Δ_z P + R'` with `R'` the short vector, equal to `R` at `x`, and
  `L` is constant on the class.

These are contradictory. -/
theorem false_of_bottom_row (H : AddSubgroup G) [Fintype H] (two : 1 < Fintype.card H)
    (E E' L P : G → K) (a x : G) (α R : K) {n : ℕ} (n0 : 0 < n) (R0 : R ≠ 0)
    (start : x + a + (n - 1) • a = x)
    (edge : ∀ k < n - 1, P (x + a + (k + 1) • a) - P (x + a + k • a) = -R)
    (eq : ∀ g : H, g ≠ 0 → E (x + g) + L (x + g) = 0) (mean : ∑ g : H, E (x + g) = 0)
    (transfer : E x = α * E' x) (lower : E' x = 0)
    (const : ∀ g ∈ H, L (x + g) = L x) (post : L x = (P (x + a) - P x) + R) : False := by
  have charged : P (x + a) - P x = ((n : K) - 1) * R := by
    have h := missing_edge P a (x + a) R n0 edge
    rwa [start] at h
  have lost : E (x + ((0 : H) : G)) = 0 := by
    rw [ZeroMemClass.coe_zero, add_zero, transfer, lower, mul_zero]
  have zero := post_eq_zero_of_punctured_mean H two E L x 0 eq mean lost const
  rw [post, charged] at zero
  have h : (n : K) * R = 0 := by rw [← zero]; ring
  exact (mul_eq_zero.1 h).elim (fun h => by exact_mod_cast n0.ne' (by exact_mod_cast h)) R0

/-- The hypotheses of `false_of_bottom_row` other than the row identity are satisfiable with
nonzero data: the cycle `ℤ/2`, `n = 2`, `R = 1`. -/
example : ∃ (E L P : ZMod 2 → ℚ),
    P (0 + 1 + 1 • 1) - P (0 + 1 + 0 • 1) = -1 ∧ (∀ g : ZMod 2, g ≠ 0 → E g + L g = 0) ∧
      E 0 + E 1 = 0 ∧ (∀ g, L g = L 0) ∧ L 0 = (P (0 + 1) - P 0) + 1 := by
  refine ⟨![2, -2], ![2, 2], ![0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · have h : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h]
  · intro g hg
    fin_cases g
    · exact absurd rfl hg
    · simp
  · simp
  · intro g
    fin_cases g <;> simp
  · simp; norm_num

end SkewExistenceAyb.ForceStop
