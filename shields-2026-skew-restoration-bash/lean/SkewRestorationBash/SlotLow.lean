/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotResidual
import SkewRestorationBash.ResidueProbeMonic

/-!
# The protected spectator is a derivation that fixes the low raw letters

The compensated spectator moves only generators strictly above the selected prime, so it kills every
raw letter of index at most the prime, and it is a derivation of the residue field.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

namespace Rational

/-- The protected spectator as a derivation in the sense of `IsDer`. -/
theorem protected_spectator_isDer {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {I : Type*} [Fintype I] (index : I → ℕ+)
    (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) :
    IsDer (fun x : OtherField c.top => protectedResidueSpectator c index hindex weight x) :=
  ⟨fun a b => (protectedResidueSpectator c index hindex weight).map_add a b,
    fun a b => by simp [smul_eq_mul]⟩

/-- Every raw letter of index at most the selected prime is a constant of the spectator. -/
theorem protected_spectator_low_letter {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX) {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) {k : ℕ}
    (hk : k ≤ (c.top : ℕ)) :
    protectedResidueSpectator c index hindex weight (residuePhysicalLetters c k) = 0 := by
  rw [protected_residue_spectator_raw]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (c.top : ℕ) < (index i : ℕ) := hindex i
  rw [ite_eq_right (by omega)]

end Rational

end SkewRestorationBash
