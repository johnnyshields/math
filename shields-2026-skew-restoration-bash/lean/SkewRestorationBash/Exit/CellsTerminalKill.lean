/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFull
import SkewRestorationBash.Exit.CellsExitAlgebra

/-!
# The boundary column of `K_d` below the terminal width

For every shift `d`, the last column of `K_d = T' D_0 + Ω` is supported on `[w - L, w]` whenever the
last column of `D_0` is and `(D_0)_{0w} = 0`.  A matrix that kills every standard vector supported
there therefore kills `K_d e_w`, which is the form in which `cells_entering_matrix` and
`cells_exit_matrix` consume the boundary input.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section TerminalKill

variable {w : ℕ}

/-- A matrix kills every standard vector supported on the terminal interval `[w - L, w]`. -/
def TerminalKill (L : ℕ) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) : Prop :=
  ∀ u : Fin (w + 1), w ≤ u.val + L → A *ᵥ (Pi.single u 1 : Fin (w + 1) → CohField) = 0

theorem Kd_last_col_support (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) (hd : d < w + 1) (i : Fin (w + 1)) (hi : i.val + L < w) :
    (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D +
        connMat (D *ᵥ tdVec w d hd ρ)) *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) i = 0 := by
  rw [Matrix.mulVec_single_one]
  have hil : i ≠ Fin.last w := by
    intro h'; subst h'; simp at hi
  have h : ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D +
      terminalMult (D *ᵥ (Pi.single ⟨d, hd⟩ (1 : CohField) -
        ρ ⟨d, hd⟩ • Pi.single (Fin.last w) (1 : CohField)))) i (Fin.last w) =
      (ordinaryStrideShift CohField (w + 1) d * D) i (Fin.last w) := by
    have := terminal_U_last_col D h0w ρ ⟨d, hd⟩ i
    rw [ite_eq_right hil, add_zero] at this
    exact this
  have e : connMat (D *ᵥ tdVec w d hd ρ) = terminalMult (D *ᵥ (Pi.single ⟨d, hd⟩ (1 : CohField) -
        ρ ⟨d, hd⟩ • Pi.single (Fin.last w) (1 : CohField))) := rfl
  rw [e]
  refine h.trans ?_
  rw [shift_mul_apply]
  split
  · exact hsupp _ (by simp only; omega)
  · rfl

/-- **`K_d e_w` is killed by a matrix that kills the terminal interval.** -/
theorem kill_Kd_last_col {L : ℕ} (A D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : TerminalKill L A) (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) (hd : d < w + 1) :
    A *ᵥ (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D +
        connMat (D *ᵥ tdVec w d hd ρ)) *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0 := by
  set y := ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D +
        connMat (D *ᵥ tdVec w d hd ρ)) *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) with hy
  have hdec : y = ∑ u : Fin (w + 1), y u • (Pi.single u 1 : Fin (w + 1) → CohField) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.mulVec_smul]
  by_cases hu : w ≤ u.val + L
  · rw [hA u hu, smul_zero]
  · rw [hy, Kd_last_col_support D L h0w hsupp ρ d hd u (by omega), zero_smul]

end TerminalKill

end SkewRestorationBash
