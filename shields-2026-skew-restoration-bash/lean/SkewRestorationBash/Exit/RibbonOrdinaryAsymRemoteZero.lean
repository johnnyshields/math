/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCutBoard
import SkewRestorationBash.OrdinaryRemoteActualWeakLift

/-!
# The regular value of the nonspanning zero reference in the original field

The actual cap's gauge is the image of a polynomial gauge, and a nonspanning zero board has a
polynomial physical inverse.  Their normalized product is therefore the image of a polynomial
matrix, which is the regular value of the zero reference in the original derivative field.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kp" => PhysicalCoframeField

/-- A gap board of the raw matrix with a nonspanning flag pattern has a polynomial physical
inverse in the pole variable. -/
theorem board_physicalInverse_polynomial
    (B : OrdinaryGapBoard (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp))
    (hZ : (0 : Fin (w + 1)) ∉ B.cols ∨ Fin.last w ∉ B.rows ∨ B.HasZeroCut) :
    ∃ Ph : Matrix (Fin (w + 1)) (Fin (w + 1)) Low[X],
      B.physicalInverse = Ph.map (markedCapRawEval w) := by
  have hC : ∀ l : Low, markedCapRawEval w (C l) = algebraMap Low Kp l := fun l => by
    simp [markedCapRawEval]
  have lift : ∀ P₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) Low,
      B.physicalInverse = P₀.map (algebraMap Low Kp) →
      ∃ Ph : Matrix (Fin (w + 1)) (Fin (w + 1)) Low[X],
        B.physicalInverse = Ph.map (markedCapRawEval w) := by
    intro P₀ hP
    refine ⟨P₀.map (C : Low →+* Low[X]), ?_⟩
    rw [hP, Matrix.map_map]
    congr 1
    funext l
    exact (hC l).symm
  rcases hZ with h | h | h
  · obtain ⟨P₀, hP⟩ := board_physicalInverse_lower B (Or.inl h)
    exact lift P₀ hP
  · obtain ⟨P₀, hP⟩ := board_physicalInverse_lower B (Or.inr h)
    exact lift P₀ hP
  · exact board_physicalInverse_polynomial_of_cut B h

/-- Normalizing the image of a polynomial matrix by an image of a polynomial gauge, then
including into the original field, gives the image of a polynomial matrix. -/
theorem normalized_liveGauge_poly (g : (PowerSeries Low[X])ˣ)
    (Ph : Matrix (Fin (w + 1)) (Fin (w + 1)) Low[X]) :
    ∃ N : Matrix (Fin (w + 1)) (Fin (w + 1)) Low[X],
      (normalizedInverse (liveGauge w (markedCapRawEval w) g)
        (Ph.map (markedCapRawEval w))).map positiveRawEmbedding =
      N.map (noTailTopEval w) := by
  let f := markedCapRawEval w
  refine ⟨powerSeriesToeplitz w (↑g⁻¹ : PowerSeries Low[X]) * Ph *
    powerSeriesToeplitz w (g : PowerSeries Low[X]), ?_⟩
  change ((powerSeriesToeplitz w (↑g⁻¹ : PowerSeries Low[X])).map f * Ph.map f *
    (powerSeriesToeplitz w (g : PowerSeries Low[X])).map f).map positiveRawEmbedding = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_map]
  rfl

/-- The hypothesis `hZero` of the actual weak lift, for every nonspanning zero board. -/
theorem remote_zero_value_of_cap {D : Diagram} (A : OneTailActualCap D w)
    (Z : OrdinaryGapBoard (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp))
    (hZ : (0 : Fin (w + 1)) ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) (α : Low) :
    ∃ Z₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) Low,
      RemoteMatrixValue (w := w) (noTailTopEval w) α
        ((normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse).map
          positiveRawEmbedding) Z₀ := by
  obtain ⟨Ph, hPh⟩ := board_physicalInverse_polynomial Z hZ
  unfold originalPhysicalMarkedGauge
  rw [hPh]
  obtain ⟨N, hN⟩ := normalized_liveGauge_poly _ Ph
  exact ⟨N.map (evalRingHom α), RemoteMatrixValue.of_exact N hN.symm rfl⟩

end SkewRestorationBash
