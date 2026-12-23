/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFull
import SkewRestorationBash.Exit.CellsSpanningZero

/-!
# The terminal width of a run is that of the wider native direction

The paper: ``Let \(L<w\) be the larger span of the two genuine native components ending at \(w\), with
span 0 if there is only a unit or absence. At a shift \(d\ge L\), the exact boundary vector
\((TD_0+\Omega)e_w\) is zero'' and ``Choose the native direction with a terminal component on
\([w-L,w]\).''

The native zero boards of the two directions are half-turns of each other, `D_0 = N.zeroModel -
O.zeroModel`, and the last column of the inverse of each board starts at its own first nonzero output
`s_N`, `s_O`.  The last column of `D_0` is then supported on `[w - L, w]` with
`L = max (w - s_N) (w - s_O)`, so `K_d e_w = 0` for every `d ≥ L`.  And `L` is the width of the
terminal component of at least one of the two directions: the run is read in that direction, or in
the half-turned run when it is the other.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Wide

variable {w : ℕ}

/-- **The boundary vector of `K_d` vanishes from the larger terminal width.** -/
theorem Kd_last_col_zero_wide (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (sN sO : ℕ) (hsN : sN ≤ w) (hsO : sO ≤ w)
    (hN : ∀ b : Fin (w + 1), b.val < sN → N.zero.physicalInverse b (Fin.last w) = 0)
    (hO : ∀ b : Fin (w + 1), b.val < sO → O.zero.physicalInverse b (Fin.last w) = 0) :
    (∀ a : Fin (w + 1), a.val + max (w - sN) (w - sO) < w →
      (N.zeroModel - O.zeroModel) a (Fin.last w) = 0) ∧
    ∀ (d : ℕ) (hd : d < w + 1), max (w - sN) (w - sO) ≤ d → ∀ ρ : Fin (w + 1) → CohField,
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
          (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = 0 := by
  obtain ⟨h0w, -, hΨ⟩ := D0_facts_of_turn N O hg0 hh0 hturn
  have hsupp : ∀ a : Fin (w + 1), a.val + max (w - sN) (w - sO) < w →
      (N.zeroModel - O.zeroModel) a (Fin.last w) = 0 := by
    intro a ha
    rw [Matrix.sub_apply]
    unfold H8NativeRead.zeroModel
    rw [normalized_last_col_support N.gauge _ (w - sN) (fun b hb => hN b (by omega)) a
        (by have := le_max_left (w - sN) (w - sO); omega),
      normalized_last_col_support O.gauge _ (w - sO) (fun b hb => hO b (by omega)) a
        (by have := le_max_right (w - sN) (w - sO); omega), sub_zero]
  refine ⟨hsupp, fun d hd hLd ρ => ?_⟩
  have hLw : max (w - sN) (w - sO) ≤ w := max_le (Nat.sub_le _ _) (Nat.sub_le _ _)
  ext i
  rw [Matrix.mulVec_single_one]
  have := terminal_U_last_col_zero_of_reflection O.gauge N.gauge
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (N.zeroModel - O.zeroModel) _ hLw h0w hsupp hΨ ρ ⟨d, hd⟩ hLd i
  simpa [tdVec, connMat, terminalMult] using this

/-- **The wider direction.**  With `L = max (w - s_N) (w - s_O)` the boundary vector vanishes at every
shift `d ≥ L`, and `L` is the terminal width of the direction `N` or of the direction `O`, namely of
the one whose last component is the wider; the terminal-block theorems are applied to the run read in
that direction (the half-turned run when it is `O`). -/
theorem wide_direction (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (sN sO : ℕ) (hsN : sN ≤ w) (hsO : sO ≤ w)
    (hN : ∀ b : Fin (w + 1), b.val < sN → N.zero.physicalInverse b (Fin.last w) = 0)
    (hO : ∀ b : Fin (w + 1), b.val < sO → O.zero.physicalInverse b (Fin.last w) = 0) :
    ((w - sO ≤ w - sN ∧ max (w - sN) (w - sO) = w - sN) ∨
      (w - sN ≤ w - sO ∧ max (w - sN) (w - sO) = w - sO)) ∧
    ∀ (d : ℕ) (hd : d < w + 1), max (w - sN) (w - sO) ≤ d → ∀ ρ : Fin (w + 1) → CohField,
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
          (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = 0 := by
  refine ⟨?_, (Kd_last_col_zero_wide N O hg0 hh0 hturn sN sO hsN hsO hN hO).2⟩
  rcases le_total (w - sO) (w - sN) with h | h
  · exact Or.inl ⟨h, max_eq_left h⟩
  · exact Or.inr ⟨h, max_eq_right h⟩

end Wide

end SkewRestorationBash
