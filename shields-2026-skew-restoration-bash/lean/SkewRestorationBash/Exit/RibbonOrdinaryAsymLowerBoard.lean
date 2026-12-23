/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSubfield
import SkewRestorationBash.Exit.RibbonOrdinaryAsymGauge
import SkewRestorationBash.OrdinaryBalancedCalibration

/-!
# Boards that miss the corner have their inverse over the lower field

Every entry of the physical raw matrix other than the terminal-row, initial-column corner is the
image of a lower-field element.  A gap board whose flags omit that corner therefore has a raw
submatrix over the lower field, and by the two inverse equations its inverse is over the lower
field as well.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w

/-- Every entry of the raw matrix except the corner is the image of a lower-field element. -/
theorem rawBeforePole_entry_lower (i j : Fin (w + 1)) (h : ¬ (i = Fin.last w ∧ j = 0)) :
    (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp) i j =
      algebraMap Low Kp (markedCapLowerRaw w ((i : ℤ) - j)) := by
  unfold rawBeforePole
  rw [Shields.toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ i
  · rw [if_pos hji]
    have hi := i.isLt
    have hd : (i : ℕ) - j < w := by
      by_contra hge
      apply h
      constructor
      · exact Fin.ext (by rw [Fin.val_last]; omega)
      · exact Fin.ext (by rw [Fin.val_zero]; omega)
    by_cases h0 : (i : ℕ) - j = 0
    · have hz : ((i : ℤ) - j) = 0 := by omega
      simp [markedCapLowerRaw, hz, h0]
    · have hpos : 0 < ((i : ℤ) - j) ∧ ((i : ℤ) - j) < w := by omega
      rw [markedCapLowerRaw, dif_pos hpos]
      have : ((i : ℤ) - j).toNat = (i : ℕ) - j := by omega
      simp [this]
  · rw [if_neg hji]
    have hneg : ((i : ℤ) - j) < 0 := by omega
    have : markedCapLowerRaw w ((i : ℤ) - j) = 0 := by
      rw [markedCapLowerRaw, dif_neg (by omega), if_neg (by omega)]
    rw [this, map_zero]

/-- The embedded negative inverse commutes with ring homomorphisms. -/
theorem embeddedNegativeInverse_map' {ι I C R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    [Fintype C] [CommRing R] [CommRing S] (f : R →+* S) (rows : I ↪ ι) (cols : C ↪ ι)
    (B : Matrix C I R) :
    (embeddedNegativeInverse rows cols B).map f =
      embeddedNegativeInverse rows cols (B.map f) := by
  change (-(((1 : Matrix ι ι R).submatrix cols id).transpose * B *
      (1 : Matrix ι ι R).submatrix rows id)).map f =
    -(((1 : Matrix ι ι S).submatrix cols id).transpose * B.map f *
      (1 : Matrix ι ι S).submatrix rows id)
  rw [Matrix.map_neg, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    ← Matrix.submatrix_map, ← Matrix.submatrix_map, Matrix.map_one f (map_zero f) (map_one f)]
  intro a
  exact map_neg f a

/-- A gap board of the raw matrix whose flags omit the corner has a physical inverse over the
lower field. -/
theorem board_physicalInverse_lower (B : OrdinaryGapBoard (rawBeforePole w : Matrix (Fin (w + 1))
    (Fin (w + 1)) Kp))
    (hmiss : (0 : Fin (w + 1)) ∉ B.cols ∨ Fin.last w ∉ B.rows) :
    ∃ P₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) Low,
      B.physicalInverse = P₀.map (algebraMap Low Kp) := by
  classical
  let S : Matrix B.rows B.cols Low :=
    Matrix.of fun i c => markedCapLowerRaw w ((i.1 : ℤ) - c.1)
  have hS : S.map (algebraMap Low Kp) =
      (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp).submatrix
        (Function.Embedding.subtype _) (Function.Embedding.subtype _) := by
    apply Matrix.ext
    intro i c
    have hne : ¬ (i.1 = Fin.last w ∧ c.1 = 0) := by
      rintro ⟨hi, hc⟩
      rcases hmiss with h | h
      · exact h (hc ▸ c.2)
      · exact h (hi ▸ i.2)
    exact (rawBeforePole_entry_lower i.1 c.1 hne).symm
  obtain ⟨T, hT⟩ := two_sided_inverse_in_subfield (algebraMap Low Kp) S B.inverse
    (by rw [hS]; exact B.raw_mul_inverse) (by rw [hS]; exact B.inverse_mul_raw)
  refine ⟨embeddedNegativeInverse (Function.Embedding.subtype _)
    (Function.Embedding.subtype _) T, ?_⟩
  rw [embeddedNegativeInverse_map', ← hT]
  rfl

end SkewRestorationBash
