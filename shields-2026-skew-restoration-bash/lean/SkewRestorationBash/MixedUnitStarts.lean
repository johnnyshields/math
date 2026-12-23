/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductCoherentEmbedding

/-!
# Genuine unit starts in the parity embedding

The odd raw of index one occurs as a diagonal factor precisely at the original
isolated scalar units. Their actual component starts double, including after
reflection. No common beta inside a positive component is counted as a unit.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix

private theorem birth_parity_interiorCuts {n : ℕ} (P : Profile n) :
    interiorCuts (birthParityProfile P) = interiorCuts P := by
  ext i
  simp only [interiorCuts, Finset.mem_filter, Finset.mem_univ, true_and,
    birth_parity_xi, birth_parity_zeta]
  omega

private theorem birth_parity_interiorBlockLast {n : ℕ} (P : Profile n) (i : Fin n) :
    interiorBlockLast (birthParityProfile P) i = interiorBlockLast P i := by
  have h (j : Fin n) : interiorBlock (birthParityProfile P) j = interiorBlock P j := by
    unfold interiorBlock
    rw [birth_parity_interiorCuts]
  have he : interiorBlockFiber (birthParityProfile P) i = interiorBlockFiber P i := by
    ext j
    simp only [mem_interiorBlockFiber, h]
  unfold interiorBlockLast
  simp only [he]

private theorem actual_birth_start_cast {n : ℕ} (P : Profile n) (b : Fin n) :
    ((actualBirthPlacement P).start b : ℤ) = P.zeta b.rev.castSucc := by
  change ((P.zeta b.rev.castSucc - P.zeta (Fin.last n)).toNat : ℤ) = _
  rw [P.zeta_last, sub_zero, Int.toNat_of_nonneg (P.zeta_nonneg _)]

/-- The same placed proper component has the same index in the parity profile;
its least physical column is doubled. -/
theorem birth_parity_block_and_start {n : ℕ} (P : Profile n) (b : Fin n) :
    (actualBirthPlacement (birthParityProfile P)).block b = (actualBirthPlacement P).block b ∧
      ((actualBirthPlacement (birthParityProfile P)).start b : ℤ) =
        2 * ((actualBirthPlacement P).start b : ℤ) := by
  constructor
  · change (interiorBlockLast (birthParityProfile P) b).rev = (interiorBlockLast P b).rev
    rw [birth_parity_interiorBlockLast]
  · rw [actual_birth_start_cast, actual_birth_start_cast, birth_parity_zeta]

/-- An actual scalar unit, and only such a unit, becomes an isolated length-one
block at the corresponding least column. Rows and columns keep their literal
placement; all positive original diagonals become strictly longer. -/
theorem birth_parity_unit_block_iff {n : ℕ} (P : Profile n) (b : Fin n) :
    ((actualBirthPlacement (birthParityProfile P)).block b.rev = b ∧
      (birthParityProfile P).xi b.rev.succ = (birthParityProfile P).zeta b.rev.castSucc + 1) ↔
      coherentUnitBirthBlock P b := by
  unfold coherentUnitBirthBlock
  rw [(birth_parity_block_and_start P b.rev).1, birth_parity_xi, birth_parity_zeta]
  omega

/-- The full set of least columns of physical length-one components is the
image of the coherent unit starts under doubling. -/
theorem birth_parity_unit_starts {n : ℕ} (P : Profile n) :
    let Q := birthParityProfile P
    let active : Fin n → Prop := fun b => (actualBirthPlacement Q).block b.rev = b ∧
      Q.xi b.rev.succ = Q.zeta b.rev.castSucc + 1
    letI : DecidablePred active := Classical.decPred _
    letI : DecidablePred (coherentUnitBirthBlock P) := Classical.decPred _
    coframeBirthStartSet (actualBirthPlacement Q) active =
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).image (2 * ·) := by
  classical
  intro Q active
  ext x
  simp only [coframeBirthStartSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(actualBirthPlacement P).start b, ⟨b, (birth_parity_unit_block_iff P b).mp hb, rfl⟩,
      (birth_parity_block_and_start P b).2.symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, (birth_parity_unit_block_iff P b).mpr hb, (birth_parity_block_and_start P b).2⟩

end SkewRestorationBash
