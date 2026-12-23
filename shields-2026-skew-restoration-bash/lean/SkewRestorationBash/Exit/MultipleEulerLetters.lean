/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSelfZero
import SkewRestorationBash.ResidueCoarsePivots
import SkewCornerDescent.Matrix.OriginalResidueChartGradient

/-!
# The Euler derivation on the low letters of the residue field

The same-index equation at shift one (`residue_pair_self_one`) needs a derivation of the residue
field that fixes `h_0 = 1` and sends every low letter `h_r`, `1 ≤ r < M`, to itself.  With `M` at
most the selected top, the chart derivatives `∂_k`, `1 ≤ k < M`, are derivations of the residue field
(the selected top has no chart direction), each with `∂_k h_r = [r = k]` for `r` below the top.  Their
sum with the letters as coefficients is the total-degree derivation on the low letters.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

/-- A chart derivative of a low letter is the Kronecker delta. -/
theorem residueChartDeriv_low_letter (j : ℕ+) (r : ℕ) (hr : r < (c.top : ℕ)) :
    residueChartDeriv c.top j (residuePhysicalLetters c r) = if r = (j : ℕ) then 1 else 0 := by
  have h := c.residue_hh_chart_derivative j (r : ℤ)
  have hne : (r : ℤ) ≠ (c.top : ℤ) := by
    have : (r : ℕ) ≠ (c.top : ℕ) := ne_of_lt hr
    exact_mod_cast this
  rw [if_neg hne, mul_zero, sub_zero] at h
  simpa only [residuePhysicalLetters, Int.natCast_inj] using h

/-- **The total-degree derivation on the low letters.** -/
theorem exists_euler_low_derivation (M : ℕ) (hM : M ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      ∀ r : ℕ, 1 ≤ r → r < M → δ (residuePhysicalLetters c r) = residuePhysicalLetters c r := by
  classical
  let δ : Derivation ℚ (OtherField c.top) (OtherField c.top) :=
    ∑ k ∈ Finset.range (M - 1), residuePhysicalLetters c (k + 1) •
      residueChartDeriv c.top (Nat.succPNat k)
  have happ : ∀ x, δ x = ∑ k ∈ Finset.range (M - 1), residuePhysicalLetters c (k + 1) *
      residueChartDeriv c.top (Nat.succPNat k) x := by
    intro x
    let ev : Derivation ℚ (OtherField c.top) (OtherField c.top) →+ OtherField c.top :=
      ⟨⟨fun f => f x, rfl⟩, fun _ _ => Derivation.add_apply x⟩
    change ev (∑ k ∈ Finset.range (M - 1), residuePhysicalLetters c (k + 1) •
      residueChartDeriv c.top (Nat.succPNat k)) = _
    rw [map_sum]
    rfl
  refine ⟨δ, fun r hr1 hrM => ?_⟩
  rw [happ, Finset.sum_eq_single (r - 1)]
  · rw [residueChartDeriv_low_letter c (Nat.succPNat (r - 1)) r (by omega)]
    have : r = ((Nat.succPNat (r - 1) : ℕ+) : ℕ) := by
      rw [Nat.succPNat_coe]; omega
    have e : r - 1 + 1 = r := by omega
    rw [if_pos this, mul_one, e]
  · intro k hk hkr
    rw [residueChartDeriv_low_letter c (Nat.succPNat k) r (by omega)]
    have : ¬ (r = ((Nat.succPNat k : ℕ+) : ℕ)) := by
      rw [Nat.succPNat_coe]; omega
    rw [if_neg this, mul_zero]
  · intro hk
    exfalso
    exact hk (Finset.mem_range.mpr (by omega))

end SkewRestorationBash
