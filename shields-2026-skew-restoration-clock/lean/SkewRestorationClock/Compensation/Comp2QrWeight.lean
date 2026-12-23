/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2QrSolution
import SkewRestorationClock.Domino.UOne
import SkewRestorationClock.Domino.EulerCoord
import SkewRestorationClock.Domino.EulerSum

/-!
# The weight of the solution `û'` of the rotated solve

For a cyclic padded inverse `L'` of the phase matrix of `𝓗`, the coefficients `û'_k`, `k < p`, of the
signal `û' = cycSig L' 𝓗 0` are the coordinates of the finite unit signal of the constant padded inverse
`constM L'`, so they have weight `k` for the Euler derivation and lie in the field of the first
`p - 1` letters.

* `qr_weight`: `eulerF û'_k = k û'_k` and `û'_k ∈ letterField p`, `k < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Matrix

theorem qr_weight {m : ℕ} (hp : 0 < m + 1)
    {L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (phaseMat (m + 1) jtSeries) L' C I) {k : ℕ} (hk : k < m + 1) :
    eulerF (coeff k (cycSig L' jtSeries ⟨0, hp⟩)) =
        (k : LambdaField) * coeff k (cycSig L' jtSeries ⟨0, hp⟩) ∧
      coeff k (cycSig L' jtSeries ⟨0, hp⟩) ∈ letterField (m + 1) := by
  have hSc := IsPaddedInverse.constM hL
  have hvec : coeff k (cycSig L' jtSeries ⟨0, hp⟩) =
      (Pi.single (⟨0, hp⟩ : Fin (m + 1)) 1 -
        constM L' *ᵥ (toep (m + 1) jtSeries *ᵥ Pi.single (⟨0, hp⟩ : Fin (m + 1)) 1) :
          Fin (m + 1) → LambdaField) ⟨k, hk⟩ := congrFun (vecOf_cycSig L' ⟨0, hp⟩) ⟨k, hk⟩
  have hmul : constM (phaseMat (m + 1) (jtSeries : LambdaField⟦X⟧)) = mulMat m jtSeries := by
    ext i j
    rw [constM_phaseMat, mulMat_apply]
  have hLf : IsPaddedInverse (mulMat m jtSeries) (constM L') C I := by rw [← hmul]; exact hSc
  have hU : coeff k (cycSig L' jtSeries ⟨0, hp⟩) = coeff k (unitU m (constM L') jtSeries) := by
    rw [hvec, coeff_unitU_vec (constM L') hk]
    have h0 : (⟨0, hp⟩ : Fin (m + 1)) = 0 := rfl
    have ht : toep (m + 1) (jtSeries : LambdaField⟦X⟧) = mulMat m jtSeries := hmul
    rw [ht, h0]
  refine ⟨?_, ?_⟩
  · rw [hU]
    exact eulerF_coeff_unitU hLf hk
  · have hLm : ∀ c i, constM L' c i ∈ letterField (m + 1) :=
      paddedInverse_mem hSc (letterField (m + 1)) (fun i c => mem_letterField_toep i c)
    rw [hvec, Pi.sub_apply]
    refine Subfield.sub_mem _ (single_mem _ _ _) (mulVec_mem hLm (fun j => ?_) _)
    exact mulVec_mem (fun i c => mem_letterField_toep i c) (fun l => single_mem _ _ _) j

end SkewRestorationClock.Compensation
