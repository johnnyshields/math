/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Generic

/-!
# Whole terminal transfer

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`).

Let `A`, `B` be connected normalized diagrams of common span `M` and row count `r` whose row and
column flags agree through `l` and strictly after `u` (`0 ≤ l ≤ u < M`) and which both have
boundary height one at `l` and `u` (`TransferHyp`).  Split the proper matrix, the restriction of
column zero to the proper rows and the restriction of row `M` to the proper columns along the
intervals `[0,l]`, `(l,u]`, `(u,M]`.  The three diagonal blocks are square
(`TransferHyp.square_left`, `TransferHyp.square_right`) and nonsingular.  With `ρ_D`
(`wholeTransfer`) the transfer of `sc:whole-terminal-transfer`:

* `schur_eq_iff_transfer_physical`: `s_A = s_B` in `ℚ[h_1, h_2, …]` if and only if
  `det T_{A,m} = det T_{B,m}` and `ρ_A = ρ_B` (physical letters `h_0 = 1`, in the field of
  fractions);
* `schur_eq_iff_transfer_coherent`: the same for the coherent letters `ℚ[ϑ, H_1, …]`.

The statement does not assume Schur equality, and it assumes nothing about the cross blocks
`P_D`, `Q_D`, `f_D`, `b_D`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

variable {n : ℕ}

section Physical

/-- The generic physical letters `h_k` (`h_0 = 1`) as elements of the field of fractions of
`ℚ[h_1, h_2, …]`. -/
noncomputable def physLetters : ℕ → FractionRing CompleteRing :=
  fun k => algebraMap CompleteRing (FractionRing CompleteRing) (complete (k : ℤ))

/-- The physical letters as elements of the polynomial ring. -/
noncomputable def physRingLetters : ℕ → CompleteRing := fun k => complete (k : ℤ)

theorem letterOf_physRingLetters (z : ℤ) : letterOf physRingLetters z = complete z := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [letterOf_of_neg _ hz, complete_of_neg hz]
  · rw [letterOf_of_nonneg _ hz]
    simp [physRingLetters, Int.toNat_of_nonneg hz]

theorem schurOf_physRingLetters {m : ℕ} (D : BetaDiagram m) :
    schurOf physRingLetters D = D.schur := by
  unfold schurOf BetaDiagram.schur
  congr 1
  ext i j
  simp [fullMatrixOf, BetaDiagram.matrix, letterOf_physRingLetters]

theorem properMatrixOf_physRingLetters (D : BetaDiagram (n + 1)) :
    properMatrixOf physRingLetters D = D.cornerBoard := by
  ext i j
  simp [properMatrixOf, BetaDiagram.cornerBoard, betaBoard, letterOf_physRingLetters]

theorem properDet_physLetters_ne_zero {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    (properMatrixOf (fun j => algebraMap CompleteRing (FractionRing CompleteRing)
      (physRingLetters j)) D).det ≠ 0 := by
  have : properMatrixOf (fun j => algebraMap CompleteRing (FractionRing CompleteRing)
      (physRingLetters j)) D =
      (algebraMap CompleteRing (FractionRing CompleteRing)).mapMatrix D.cornerBoard := by
    rw [← properMatrixOf_physRingLetters]
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact letterOf_map _ (map_zero _) physRingLetters _
  rw [this, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CompleteRing (FractionRing CompleteRing))).2
    (D.cornerPolynomial_ne_zero hD)

theorem physicalLetter_pnat (p : ℕ+) :
    physRingLetters (p : ℕ) = (MvPolynomial.X p : CompleteRing) := by
  simp [physRingLetters]

theorem physical_spec {M : ℕ} (hM : 0 < M) (t : FractionRing CompleteRing) :
    ∃ ψ : CompleteRing →+* FractionRing CompleteRing,
      (∀ k, k ≠ M → ψ (physRingLetters k) =
        algebraMap CompleteRing (FractionRing CompleteRing) (physRingLetters k)) ∧
      ψ (physRingLetters M) = t := by
  classical
  let ι := algebraMap CompleteRing (FractionRing CompleteRing)
  let a : ℕ+ → FractionRing CompleteRing :=
    fun k => Function.update (fun j => ι (physRingLetters j)) M t (k : ℕ)
  let ψ : CompleteRing →+* FractionRing CompleteRing :=
    MvPolynomial.eval₂Hom (algebraMap ℚ (FractionRing CompleteRing)) a
  have hψ : ∀ p : ℕ+, ψ (MvPolynomial.X p) = a p := fun p => MvPolynomial.eval₂_X _ _ _
  refine ⟨ψ, ?_, ?_⟩
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [physRingLetters]
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = k := ⟨⟨k, hk0⟩, rfl⟩
      rw [physicalLetter_pnat, hψ]
      simp only [a]
      rw [Function.update_of_ne hk, physicalLetter_pnat]
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = M := ⟨⟨M, hM⟩, rfl⟩
    rw [physicalLetter_pnat, hψ]
    simp [a]

/-- **Whole terminal transfer** (`sc:middle-transfer`), physical letters.  For connected
normalized diagrams `A`, `B` of common span `M` and row count whose flags agree through `l` and
strictly after `u` and which have height one at `l` and `u`, the Jacobi–Trudi functions are equal
if and only if the middle determinants and the transfers `ρ` agree. -/
theorem schur_eq_iff_transfer_physical {M l u : ℕ} {A B : BetaDiagram (n + 1)}
    (H : TransferHyp M l u A B) :
    A.schur = B.schur ↔
      middleDet (l : ℤ) u physLetters A = middleDet (l : ℤ) u physLetters B ∧
        wholeTransfer (l : ℤ) u physLetters A = wholeTransfer (l : ℤ) u physLetters B := by
  rw [← schurOf_physRingLetters, ← schurOf_physRingLetters]
  exact schur_eq_iff_transfer_of_free H physRingLetters
    (algebraMap CompleteRing (FractionRing CompleteRing))
    (IsFractionRing.injective CompleteRing (FractionRing CompleteRing))
    (physical_spec (by have := H.le_cut; have := H.cut_lt_span; omega))
    (properDet_physLetters_ne_zero H.connected_left)
    (properDet_physLetters_ne_zero H.connected_right)

end Physical

section Coherent

/-- **Whole terminal transfer** (`sc:middle-transfer`), coherent letters `ℚ[ϑ, H_1, …]`. -/
theorem schur_eq_iff_transfer_coherent {M l u : ℕ} {A B : BetaDiagram (n + 1)}
    (H : TransferHyp M l u A B) :
    cohSchur A = cohSchur B ↔
      middleDet (l : ℤ) u cohLetters A = middleDet (l : ℤ) u cohLetters B ∧
        wholeTransfer (l : ℤ) u cohLetters A = wholeTransfer (l : ℤ) u cohLetters B := by
  refine schur_eq_iff_transfer_of_free H (MvPolynomial.X : ℕ → CohRing)
    (algebraMap CohRing CohField) (IsFractionRing.injective CohRing CohField) ?_
    (properDet_cohLetters_ne_zero H.connected_left)
    (properDet_cohLetters_ne_zero H.connected_right)
  intro t
  classical
  refine ⟨(MvPolynomial.aeval (Function.update cohLetters M t) : CohRing →ₐ[ℚ] CohField), ?_, ?_⟩
  · intro k hk
    simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    rw [Function.update_of_ne hk]
    rfl
  · simp

end Coherent

end SkewCoframeRigidity.Transfer
