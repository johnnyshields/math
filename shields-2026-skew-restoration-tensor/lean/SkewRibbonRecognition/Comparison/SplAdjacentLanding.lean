-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplAdjacentLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplAdjacentLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplAdjacentLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplAdjacent
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The adjacent prefix identity and `J_1 = 0` at a landing

`landing_dup` is `dup_relations_of_coequal` for the two coarse profiles of a landing, read as the
column and row relations of `landingArray`; from it `landing_adjacentPrefix` (`Ĵ_a = J_{a+1}`,
`1 ≤ a < M`) and `landing_jacobi_one` (`J_1 = 0`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset SkewGluing

variable {L : LandingData}

/-- **The duplicate relations of a landing.** -/
theorem landing_dup (s : ℕ) :
    (∀ k₀ < L.M, ∑ j ∈ Icc 1 L.M, landingArray L s j k₀ *
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) j = 0) ∧
    (∀ j₀ ∈ Icc 1 L.M, ∑ k ∈ range L.M, landingArray L s j₀ k *
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) ((L.M : ℤ) - k) = 0) := by
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  exact dup_relations_of_coequal (evalOne (landingEv L s)) (cellProfile L.V).2 (cellProfile L.V').2
    hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ)

/-- **`Ĵ_a = J_{a+1}` at a landing**, `1 ≤ a < M`. -/
theorem landing_adjacentPrefix (s a : ℕ) (ha1 : 1 ≤ a) (haM : a < L.M) :
    AdjacentPrefixInput L s a := by
  obtain ⟨hcol, hrow⟩ := landing_dup (L := L) s
  have h := adjacent_prefix_of_dup L.M a ha1 haM (landingArray L s)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) (fun l hl => by simp [show ¬ 1 ≤ l by omega])
    hcol hrow
  unfold AdjacentPrefixInput
  rw [← h]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_Icc.mp hn
  simp [show 1 ≤ (n : ℤ) by omega]

/-- **`J_1 = 0` at a landing.** -/
theorem landing_jacobi_one (s : ℕ) :
    jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0 := by
  obtain ⟨hcol, hrow⟩ := landing_dup (L := L) s
  have hM3 : 3 ≤ L.M := L.span_ge
  have hM : 1 ≤ L.M := by omega
  exact jacobiForm_one _ _ L.M hM (hcol 0 (by omega))
    (hrow L.M (by simp only [mem_Icc]; omega))

end SkewRibbonRecognition.Comparison
