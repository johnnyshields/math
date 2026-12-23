/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteDriverMotion
import SkewRestorationBash.OrdinaryRemoteOriginalCaller

/-!
# The original remote-then-adjacent marked return

Calibrated zero references give the actual remote derivative. Its
exact pole values give the interior graph, which supplies the full
rational period to the original adjacent loops.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {L : Type*} [Field L] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S
local notation "Vec" S => Seat → S
local notation "e₀" S => (Pi.single (0 : Seat) (1 : S) : Vec S)
local notation "eₜ" S => (Pi.single (Fin.last w) (1 : S) : Vec S)

private def remoteChoice (b : Bool) : L := if b then 1 else 0

private theorem remote_choice_map (e : L[X] →+* CohField) (b : Bool) :
    e (C (remoteChoice (L := L) b)) = eloopBit b := by
  cases b <;> simp [remoteChoice, eloopBit]

private theorem remote_actual_shift_value (e : L[X] →+* CohField) (α : L) :
    RemoteMatrixValue (w := w) e α (ordinaryStrideShift CohField (w + 1) w)
      (ordinaryStrideShift L (w + 1) w) := by
  have h := RemoteMatrixValue.constant e α (ordinaryStrideShift L (w + 1) w)
  have hm : (ordinaryStrideShift L (w + 1) w).map (e.comp (C : L →+* L[X])) =
      ordinaryStrideShift CohField (w + 1) w := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, ordinaryStrideShift, Matrix.of_apply]
    split_ifs <;> simp only [map_zero, map_one]
  rwa [hm] at h

/-- From the original calibrated nonspanning head frames and the actual two
specialized weak flag lists, return the northeast defects on the unchanged
original marked grid. Neither EZZ, its graph period, nor a cyclic derivative
is assumed. The frame's common outgoing row is exactly the shared
cap-slope receipt, while the two actual connections remain separate. -/
theorem ordinary_original_remote_marked_return {F H : Diagram} {N M p a : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (e : L[X] →+* CohField) (he : Function.Injective e) (α : L)
    (b bF : Bool → ℕ → Bool) (X₀ : ℕ → Mat L) (X : ℕ → Mat CohField)
    (ρ : Vec CohField) (ρ₀ : Vec L) (hρ : ρ (Fin.last w) = 1) (hρ₀ : ρ₀ (Fin.last w) = 1)
    (R : Mat CohField)
    (A AF : Bool → RemoteNativeEdgeFrame (w := w) e α (ordinaryStrideShift CohField (w + 1) w)
      (Matrix.vecMulVec (e₀ CohField) ρ) R)
    (hConn : ∀ σ, (A σ).connection =
      Shields.toeplitzLower (columnCoefficients ((A σ).zero *ᵥ eₜ CohField)) (w + 1))
    (hConnF : ∀ σ, (AF σ).connection =
      Shields.toeplitzLower (columnCoefficients ((AF σ).zero *ᵥ eₜ CohField)) (w + 1))
    (hU : RemoteMatrixValue (w := w) e α (Matrix.vecMulVec (e₀ CohField) ρ)
      (Matrix.vecMulVec (e₀ L) ρ₀))
    (hValues : ∀ k, 0 < k → k < M → RemoteMatrixValue (w := w) e α (X k) (X₀ k))
    (hZeroCorner : ∀ k, 0 < k → k < M → X k 0 (Fin.last w) = 0)
    (ha : 0 < a) (haM : a < M) (hAs : eloopSignedBit b a ≠ 0)
    (hReflect : ∀ t, 0 < t → t < M → eloopSignedBit b (M - t) = -eloopSignedBit b t)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k))
    (hWeak : RemoteOriginalWeakLift (w := w) M
      (fun k => b false k = true ∨ b true k = true) X₀ X) :
    let U := (e (Polynomial.X - C α))⁻¹ • Matrix.vecMulVec (e₀ CohField) ρ
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (∀ σ k, 0 < k → k < M → oneTailBand (h σ) p w k =
      (A σ).zero - eloopBit (b σ k) • U + (if σ then -X k else X k)) →
    (∀ σ k, 0 < k → k < M → oneTailBand (f σ) p w k =
      (AF σ).zero - eloopBit (bF σ k) • U) →
    ∀ j, 0 < j → j < M → ∀ i k : Seat, i ≤ k → X j i k = 0 := by
  intro U f h hD hDF
  let T := ordinaryStrideShift CohField (w + 1) w
  let T₀ := ordinaryStrideShift L (w + 1) w
  let E := Matrix.vecMulVec (e₀ CohField) ρ
  let E₀ := Matrix.vecMulVec (e₀ L) ρ₀
  let P := Matrix.vecMulVec (e₀ L) (e₀ L)
  let V := Matrix.vecMulVec (eₜ L) ρ₀
  let χ := e (Polynomial.X - C α)
  have hχ : χ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨_, _, hProd, _⟩ := ordinary_remote_tensor_projections ρ hρ
  obtain ⟨hET, hTE, _, hAnnihilate⟩ := ordinary_remote_tensor_projections ρ₀ hρ₀
  have hT : RemoteMatrixValue (w := w) e α T T₀ := remote_actual_shift_value e α
  let R₀ := E₀ * T₀ * (A false).zeroAt + E₀ * (A false).connectionAt
  have hR : RemoteMatrixValue (w := w) e α R R₀ := by
    have h := RemoteMatrixValue.add hχ
      (RemoteMatrixValue.mul (RemoteMatrixValue.mul hU hT) (A false).zero_value)
      (RemoteMatrixValue.mul hU (A false).connection_value)
    rw [(A false).outgoing] at h
    exact h
  have hUnit : E₀ 0 (Fin.last w) = 1 := by
    simp only [E₀, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, hρ₀]
  have hCorner (k : ℕ) (hk : 0 < k) (hkM : k < M) : P * X₀ k * V = 0 :=
    hAnnihilate (X₀ k) (ordinary_remote_value_zero_corner he (hValues k hk hkM)
      (hZeroCorner k hk hkM))
  have hEZZ (i k : ℕ) (hi : 0 < i) (hik : i < k) (hkM : k < M)
      (htAs : eloopSignedBit b (k - i) ≠ 0) :
      remoteSignedAllocation (L := L) b (k - i) • (X₀ k - X₀ i) +
        remoteSignedAllocation (L := L) b k • (P * X₀ i) +
        remoteSignedAllocation (L := L) b i • (X₀ k * V) = 0 := by
    let t := k - i
    have ht : 0 < t := by change 0 < k - i; omega
    have htM : t < M := by change k - i < M; omega
    have hIt : i + t = k := by change i + (k - i) = k; omega
    have hKt := hWeak.known_zero t ht htM (by
      unfold eloopSignedBit at htAs
      change eloopBit (b false t) - eloopBit (b true t) ≠ 0 at htAs
      cases h₀ : b false t <;> cases h₁ : b true t <;> simp_all [eloopBit])
    let bit (σ : Bool) (j : ℕ) := remoteChoice (L := L) (b σ j)
    let bitF (σ : Bool) (j : ℕ) := remoteChoice (L := L) (bF σ j)
    have hBits : bit false k + bit true k = bitF false k + bitF true k := by
      apply (e.comp (C : L →+* L[X])).injective
      simp only [map_add, RingHom.comp_apply, bit, bitF, remote_choice_map]
      exact hCount k (by omega) hkM
    have hbH (σ : Bool) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
        oneTailBand (h σ) p w j = (A σ).zero + (if σ then -X j else X j) -
          (e (C (bit σ j)) / χ) • E := by
      rw [hD σ j hj hjM]
      simp only [U, bit, remote_choice_map, div_eq_mul_inv, smul_smul]
      abel
    have hbF (σ : Bool) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
        oneTailBand (f σ) p w j = (AF σ).zero + 0 - (e (C (bitF σ j)) / χ) • E := by
      rw [hDF σ j hj hjM]
      simp only [U, χ, E, bitF, remote_choice_map, div_eq_mul_inv, smul_smul, add_zero]
    have hDriver (σ : Bool) : oneTailBand (h σ) p w t =
        (A σ).zero - (e (C (bit σ t)) / χ) • E := by
      rw [hbH σ t ht htM, hKt.1, neg_zero, ite_self, add_zero]
    have hEdges := ordinary_original_remote_calibrated_pair hF hH hWhole hNF hNH hN hp
      cF cFr cH cHr hi ht (show i + t < M by rwa [hIt]) E R (X i) (X k)
      A AF (fun σ => bit σ k) (fun σ => bit σ i) (fun σ => bit σ t)
      (fun σ => bitF σ k) (fun σ => bitF σ i) (fun σ => bitF σ t)
    have hPair := hEdges (fun σ => by
      apply ordinary_original_remote_edge_identification (h σ) e α ρ hρ R
        (if σ then -X i else X i) (if σ then -X k else X k) (A σ)
        (bit σ k) (bit σ i) (bit σ t) (hConn σ)
      · exact hbH σ i hi (by omega)
      · simpa only [hIt] using hbH σ k (by omega) hkM
      · exact hDriver σ) (fun σ => by
      apply ordinary_original_remote_edge_identification (f σ) e α ρ hρ R
        0 0 (AF σ) (bitF σ k) (bitF σ i) (bitF σ t) (hConnF σ)
      · exact hbF σ i hi (by omega)
      · simpa only [hIt] using hbF σ k (by omega) hkM
      · simpa only [add_zero] using hbF σ t ht htM)
    have hPole := ordinary_remote_EZZ_of_projected_edge e he α T E R (X i) (X k)
      T₀ E₀ R₀ (X₀ i) (X₀ k) (A false) (A true) (AF false) (AF true)
      (fun σ => bit σ k) (fun σ => bit σ i) (fun σ => bit σ t)
      (fun σ => bitF σ k) (fun σ => bitF σ i) (fun σ => bitF σ t)
      hT hU hR (hValues i hi (by omega)) (hValues k (by omega) hkM)
      hUnit hProd hBits hPair
    have hET' : E₀ * T₀ = P := hET
    have hTE' : T₀ * E₀ = V := hTE
    rw [hET', mul_assoc (X₀ k) T₀ E₀, hTE'] at hPole
    exact hPole
  have hBind := ordinary_original_eloop_after_remote_EZZ hF hH hWhole hNF hNH hN hp
    cF cFr cH cHr (e.comp (C : L →+* L[X])) b bF X₀ X U (fun σ => (A σ).zero)
    (fun σ => (AF σ).zero) P V ha haM hAs hReflect hCount hCorner hEZZ hWeak
  exact hBind hD hDF

end SkewRestorationBash
