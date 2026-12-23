/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Proposition
import SkewCoframeRigidity.Coframe.Coherent

/-!
# The whole terminal transfer for generic letters

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`).

The statement `s_A = s_B ↔ det T_{A,m} = det T_{B,m} ∧ ρ_A = ρ_B` is proved for generic letters:
letters `ℓ` of a commutative ring `R` embedded in a field `K` such that the letter `ℓ_M` can be
specialized to any value of `K` with every other letter fixed (a polynomial ring in independent
letters has this property).  The physical normalization `h_0 = 1` over `ℚ[h_1, h_2, …]` is
`schur_eq_iff_transfer_physical`; the coherent ring `ℚ[ϑ, H_1, …]` is
`schur_eq_iff_transfer_coherent`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

variable {n : ℕ}

theorem schurOf_map {R K : Type*} [CommRing R] [CommRing K] (ι : R →+* K) (ℓ : ℕ → R)
    {m : ℕ} (D : BetaDiagram m) : schurOf (fun j => ι (ℓ j)) D = ι (schurOf ℓ D) := by
  unfold schurOf
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact letterOf_map ι (map_zero _) ℓ _

/-- **Whole terminal transfer, abstract generic form.**  The letter `ℓ_M` can be specialized to
any value of `K` with the other letters fixed (`hspec`), which is what extracting `h_M` from a
polynomial identity uses. -/
theorem schur_eq_iff_transfer_of_free {R K : Type*} [CommRing R] [Field K] {M l u : ℕ}
    {A B : BetaDiagram (n + 1)} (H : TransferHyp M l u A B) (ℓ : ℕ → R) (ι : R →+* K)
    (hι : Function.Injective ι)
    (hspec : ∀ t : K, ∃ ψ : R →+* K, (∀ k, k ≠ M → ψ (ℓ k) = ι (ℓ k)) ∧ ψ (ℓ M) = t)
    (hTA : (properMatrixOf (fun j => ι (ℓ j)) A).det ≠ 0)
    (hTB : (properMatrixOf (fun j => ι (ℓ j)) B).det ≠ 0) :
    schurOf ℓ A = schurOf ℓ B ↔
      middleDet (l : ℤ) u (fun j => ι (ℓ j)) A = middleDet (l : ℤ) u (fun j => ι (ℓ j)) B ∧
        wholeTransfer (l : ℤ) u (fun j => ι (ℓ j)) A =
          wholeTransfer (l : ℤ) u (fun j => ι (ℓ j)) B := by
  constructor
  · intro hs
    refine H.transfer_of_schur_eq_free _ hTA hTB fun t => ?_
    obtain ⟨ψ, hψ, hψM⟩ := hspec t
    have e : (fun j => ψ (ℓ j)) = Function.update (fun j => ι (ℓ j)) M t := by
      funext j
      by_cases hj : j = M
      · subst hj; simp [hψM]
      · rw [Function.update_of_ne hj]; exact hψ j hj
    rw [← e, schurOf_map, schurOf_map, hs]
  · rintro ⟨hm, hρ⟩
    apply hι
    rw [← schurOf_map, ← schurOf_map]
    exact H.schur_eq_of_transfer _ hTA hTB hm hρ

end SkewCoframeRigidity.Transfer
