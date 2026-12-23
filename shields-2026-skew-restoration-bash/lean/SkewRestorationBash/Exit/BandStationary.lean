/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapMoveInputs
import SkewRestorationBash.Exit.FlagReconstructionNoTail

/-!
# Band stationarity from upper agreement

The bands of a ribbon-grid read at two interior pins are equal as soon as they agree on and above
the diagonal (`oneTailBand_eq_of_upper`, with the cuts supplied by the grid).  Applied to the
half-turned mate at pins \(j\) and \(M-j\), this is the form in which the stationarity hypothesis
`hstat` of `mixed_c_cap_move_inputs` follows from an upper agreement of the turned band between the
two pins.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem band_stationary_of_upper {D : Diagram} {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j₁ j₂ : ℕ} (hj₁ : 0 < j₁) (hj₁M : j₁ < M)
    (hj₂ : 0 < j₂) (hj₂M : j₂ < M)
    (hup : ∀ i k : Fin (w + 1), i ≤ k →
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j₁ i k =
        oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j₂ i k) :
    oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j₁ = oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j₂ := by
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := fun i hi => by
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  exact oneTailBand_eq_of_upper ⟨D, hT⟩ (hfit j₁ hj₁M) (hfit j₂ hj₂M)
    (cD.1 j₁ hj₁ hj₁M.le) (by simpa [add_assoc] using cD.2 j₁ hj₁M)
    (cD.1 j₂ hj₂ hj₂M.le) (by simpa [add_assoc] using cD.2 j₂ hj₂M) hup

end SkewRestorationBash
