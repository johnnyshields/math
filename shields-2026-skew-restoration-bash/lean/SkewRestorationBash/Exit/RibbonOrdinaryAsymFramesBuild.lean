/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFrames
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDec
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllocation

/-!
# The calibrated frames from a source decomposition

From a polynomial zero reference, the source decomposition over the tensor row, the pair count of
the mate's bits and the common outgoing row, the calibrated frames exist, with the mate's defect
produced from the pair identity.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section Build

variable {w : ℕ}

theorem toeplitzLower_map_ring {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (n : ℕ) :
    (Shields.toeplitzLower a n).map f = Shields.toeplitzLower (fun k => f (a k)) n := by
  ext i j
  simp only [Matrix.map_apply, Shields.toeplitzLower_apply]
  split_ifs <;> simp

theorem columnCoefficients_map_ring {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    {n : ℕ} (v : Fin n → R) :
    (fun k => f (columnCoefficients v k)) = columnCoefficients (fun i => f (v i)) := by
  funext k
  simp only [columnCoefficients]
  split_ifs <;> simp [hf]

/-- The Toeplitz connection of a zero reference, as a matrix over any ring. -/
noncomputable def zeroConnection {R : Type*} [CommRing R] (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) R) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) R :=
  Shields.toeplitzLower (columnCoefficients (Z *ᵥ (Pi.single (Fin.last w) (1 : R)))) (w + 1)

theorem zeroConnection_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) R) :
    (zeroConnection Z).map f = zeroConnection (Z.map f) := by
  unfold zeroConnection
  rw [toeplitzLower_map_ring]
  congr 1
  have h1 : (fun k => f (columnCoefficients (Z *ᵥ (Pi.single (Fin.last w) (1 : R))) k)) =
      columnCoefficients (fun i => f ((Z *ᵥ (Pi.single (Fin.last w) (1 : R))) i)) :=
    columnCoefficients_map_ring f (map_zero f) _
  rw [h1]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = Fin.last w <;> simp [Pi.single_apply, h]

end Build

section Frames

variable {w : ℕ}

/-- The native edge frame of a polynomial zero reference with its Toeplitz connection. -/
noncomputable def zeroFrame {α : markedCapLowerField w}
    (R U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Zp : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X])
    (hin : zeroConnection (Zp.map (noTailTopEval w)) * U =
      Matrix.map Zp (noTailTopEval w) * ordinaryStrideShift CohField (w + 1) w * U)
    (hout : U * ordinaryStrideShift CohField (w + 1) w * (Zp.map (noTailTopEval w)) +
      U * zeroConnection (Zp.map (noTailTopEval w)) = R) :
    RemoteNativeEdgeFrame (w := w) (noTailTopEval w) α (ordinaryStrideShift CohField (w + 1) w)
      U R where
  zero := Zp.map (noTailTopEval w)
  connection := zeroConnection (Zp.map (noTailTopEval w))
  zeroAt := Zp.map (evalRingHom α)
  connectionAt := (zeroConnection Zp).map (evalRingHom α)
  zero_value := ⟨Zp, 1, by simp, by simp, by simp⟩
  connection_value := ⟨zeroConnection Zp, 1, by simp, by
      rw [zeroConnection_map]; simp, by simp⟩
  incoming := hin
  outgoing := hout

end Frames

section Incoming

variable {w : ℕ}

theorem zeroConnection_incoming (Z U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (hU : U = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) 1) ρ) :
    zeroConnection Z * U = Z * ordinaryStrideShift CohField (w + 1) w * U := by
  subst hU
  rw [Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
  congr 1
  funext i
  have h1 : (zeroConnection Z *ᵥ Pi.single (0 : Fin (w + 1)) (1 : CohField)) i =
      (Z *ᵥ Pi.single (Fin.last w) (1 : CohField)) i := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zeroConnection, Shields.toeplitzLower_apply]
    rw [if_pos (by simp)]
    simp [columnCoefficients, i.isLt, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : ((Z * ordinaryStrideShift CohField (w + 1) w) *ᵥ
      Pi.single (0 : Fin (w + 1)) (1 : CohField)) i = (Z *ᵥ Pi.single (Fin.last w) (1 : CohField)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, ordinaryStrideShift,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro j _ hj
      have : ¬ (j.val = w) := fun h => hj (Fin.ext (by simpa using h))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

end Incoming

section Main

variable {w : ℕ}

/-- The calibrated frames from the source decomposition, modulo the common outgoing row. -/
theorem frames_of_decomposition {F H : Diagram} {N M p : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H) (hNF : span F = N + 1)
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p) (α : markedCapLowerField w)
    (r : Fin (w + 1) → (markedCapLowerField w)[X])
    (ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Zp : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X])
    (hZ : ∀ σ, ZF σ = (Zp σ).map (noTailTopEval w)) (b bF : Bool → ℕ → Bool)
    (hm : OrdinaryBitPairsMatch M b bF)
    (hdec : OrdinarySourceBandDecomposition hF hNF M p w
      ((noTailTopEval w (Polynomial.X - C α))⁻¹ •
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i))) ZF bF)
    (hE5 : Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * ZF false +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (ZF false) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * ZF true +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (ZF true)) :
    ∃ (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      OrdinaryCalibratedPinFrames (M := M) (p := p) hF hH hNF hNH (noTailTopEval w) α
        (fun i => noTailTopEval w (r i)) R b bF X ∧
      ∀ σ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
          ZF σ - eloopBit (b σ k) • ((noTailTopEval w (Polynomial.X - C α))⁻¹ •
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i))) + (if σ then -X k else X k) := by
  have hDecF := hDecF_of_decomposition hdec
  obtain ⟨X, hX⟩ := ordinary_mate_band_decomposition hF hH hWhole hNF hNH hN hpw _ ZF b bF
    hm.count hDecF
  set U := Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
    (fun i => noTailTopEval w (r i)) with hU
  let R := U * ordinaryStrideShift CohField (w + 1) w * ZF false + U * zeroConnection (ZF false)
  have hout : ∀ σ, U * ordinaryStrideShift CohField (w + 1) w * ZF σ +
      U * zeroConnection (ZF σ) = R := by
    intro σ
    cases σ
    · rfl
    · exact hE5.symm
  let fr : ∀ σ, RemoteNativeEdgeFrame (w := w) (noTailTopEval w) α
      (ordinaryStrideShift CohField (w + 1) w) U R := fun σ =>
    zeroFrame (α := α) R U (Zp σ) (by
        have := zeroConnection_incoming ((Zp σ).map (noTailTopEval w)) U _ hU
        exact this) (by
        have := hout σ
        rwa [hZ σ] at this)
  refine ⟨R, X, ⟨fr, fr, fun σ => rfl, fun σ => rfl, ?_, ?_⟩, hX⟩
  · intro σ k hk hkM
    rw [hX σ k hk hkM]
    have : (fr σ).zero = ZF σ := (hZ σ).symm
    rw [this]
  · intro σ k hk hkM
    rw [hDecF σ k hk hkM]
    have : (fr σ).zero = ZF σ := (hZ σ).symm
    rw [this]

end Main

section Corner

variable {w : ℕ}

/-- The corner of the mate's defect vanishes when occupied corners have the exact value. -/
theorem mate_defect_corner {F H : Diagram} {N M p : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (α : markedCapLowerField w)
    (r : Fin (w + 1) → (markedCapLowerField w)[X])
    (hr : noTailTopEval w (r (Fin.last w)) = 1)
    (ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hZ0 : ZF false 0 (Fin.last w) = 0) (b : Bool → ℕ → Bool)
    (hb : ∀ k, 0 < k → k < M →
      (b false k = true ↔
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) ≠ 0))
    (hlive : ∀ k, 0 < k → k < M →
      oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) ≠ 0 →
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) =
          -(noTailTopEval w (Polynomial.X - C α))⁻¹)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hX : ∀ σ k, 0 < k → k < M →
      oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
        ZF σ - eloopBit (b σ k) • ((noTailTopEval w (Polynomial.X - C α))⁻¹ •
          Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
            (fun i => noTailTopEval w (r i))) + (if σ then -X k else X k)) :
    ∀ k, 0 < k → k < M → X k 0 (Fin.last w) = 0 := by
  intro k hk hkM
  have h := congrFun (congrFun (hX false k hk hkM) 0) (Fin.last w)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.single_eq_same, one_mul, smul_eq_mul, if_false, Bool.false_eq_true, hr, hZ0] at h
  by_cases hbk : b false k = true
  · have hne := (hb k hk hkM).mp hbk
    have hv := hlive k hk hkM hne
    simp only [eloopBit, hbk, if_true] at h
    rw [hv] at h
    linear_combination -h
  · have hz : oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) = 0 := by
      by_contra hne
      exact hbk ((hb k hk hkM).mpr hne)
    have hbk' : b false k = false := by simpa using hbk
    simp only [eloopBit, hbk', Bool.false_eq_true, if_false, zero_mul] at h
    rw [hz] at h
    linear_combination -h

end Corner

section MateZero

variable {w : ℕ}

/-- The mate's marked bands over its own zero references, when the zero references have the
source's sum. -/
theorem ordinary_mate_band_decomposition_zm {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hsumZ : Zm false + Zm true = ZF false + ZF true)
    (b bF : Bool → ℕ → Bool)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k))
    (hDecF : ∀ σ k, 0 < k → k < M →
      oneTailBand (oneTailOriginalRead F hF hNF σ) p w k = ZF σ - eloopBit (bF σ k) • U) :
    ∃ X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      ∀ σ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
          Zm σ - eloopBit (b σ k) • U + (if σ then -X k else X k) := by
  have hX : ∀ k, ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k =
          Zm false - eloopBit (b false k) • U + X ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
          Zm true - eloopBit (b true k) • U + -X := by
    intro k
    by_cases hk : 0 < k ∧ k < M
    · have hpair := ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hp hk.2
      dsimp only at hpair
      have hsum : oneTailBand (oneTailOriginalRead H hH hNH false) p w k +
          oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
          Zm false + Zm true - (eloopBit (b false k) + eloopBit (b true k)) • U := by
        rw [hpair, hDecF false k hk.1 hk.2, hDecF true k hk.1 hk.2, hCount k hk.1 hk.2, add_smul,
          hsumZ]
        abel
      obtain ⟨X, h0, h1⟩ := band_decomposition_of_sum hsum
      exact ⟨X, fun _ _ => ⟨h0, h1⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose X hX using hX
  refine ⟨X, fun σ k hk hkM => ?_⟩
  cases σ
  · exact (hX k hk hkM).1
  · simpa only [Bool.false_eq_true, ite_false, ite_true] using (hX k hk hkM).2

end MateZero

section FramesMate

variable {w : ℕ}

/-- The calibrated frames with the mate's own zero references. -/
theorem frames_of_decomposition_mate {F H : Diagram} {N M p : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H) (hNF : span F = N + 1)
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hpw : w < p) (α : markedCapLowerField w)
    (r : Fin (w + 1) → (markedCapLowerField w)[X])
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Zp Zpm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X])
    (hZ : ∀ σ, ZF σ = (Zp σ).map (noTailTopEval w))
    (hZm : ∀ σ, Zm σ = (Zpm σ).map (noTailTopEval w))
    (hsumZ : Zm false + Zm true = ZF false + ZF true) (b bF : Bool → ℕ → Bool)
    (hm : OrdinaryBitPairsMatch M b bF)
    (hdec : OrdinarySourceBandDecomposition hF hNF M p w
      ((noTailTopEval w (Polynomial.X - C α))⁻¹ •
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i))) ZF bF)
    (hOutS : Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * ZF true +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (ZF true) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * ZF false +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (ZF false))
    (hOutM : ∀ σ, Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * Zm σ +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (Zm σ) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * ordinaryStrideShift CohField (w + 1) w * ZF false +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun i => noTailTopEval w (r i)) * zeroConnection (ZF false)) :
    ∃ (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      OrdinaryCalibratedPinFrames (M := M) (p := p) hF hH hNF hNH (noTailTopEval w) α
        (fun i => noTailTopEval w (r i)) R b bF X ∧
      ∀ σ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
          Zm σ - eloopBit (b σ k) • ((noTailTopEval w (Polynomial.X - C α))⁻¹ •
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i))) + (if σ then -X k else X k) := by
  have hDecF := hDecF_of_decomposition hdec
  obtain ⟨X, hX⟩ := ordinary_mate_band_decomposition_zm hF hH hWhole hNF hNH hN hpw _ ZF Zm hsumZ b
    bF hm.count hDecF
  set U := Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
    (fun i => noTailTopEval w (r i)) with hU
  let R := U * ordinaryStrideShift CohField (w + 1) w * ZF false + U * zeroConnection (ZF false)
  have houtS : ∀ σ, U * ordinaryStrideShift CohField (w + 1) w * ZF σ +
      U * zeroConnection (ZF σ) = R := by
    intro σ
    cases σ
    · rfl
    · exact hOutS
  let frS : ∀ σ, RemoteNativeEdgeFrame (w := w) (noTailTopEval w) α
      (ordinaryStrideShift CohField (w + 1) w) U R := fun σ =>
    zeroFrame (α := α) R U (Zp σ) (by
        have := zeroConnection_incoming ((Zp σ).map (noTailTopEval w)) U _ hU
        exact this) (by
        have := houtS σ
        rwa [hZ σ] at this)
  let frM : ∀ σ, RemoteNativeEdgeFrame (w := w) (noTailTopEval w) α
      (ordinaryStrideShift CohField (w + 1) w) U R := fun σ =>
    zeroFrame (α := α) R U (Zpm σ) (by
        have := zeroConnection_incoming ((Zpm σ).map (noTailTopEval w)) U _ hU
        exact this) (by
        have := hOutM σ
        rwa [hZm σ] at this)
  refine ⟨R, X, ⟨frM, frS, fun σ => rfl, fun σ => rfl, ?_, ?_⟩, hX⟩
  · intro σ k hk hkM
    rw [hX σ k hk hkM]
    have : (frM σ).zero = Zm σ := (hZm σ).symm
    rw [this]
  · intro σ k hk hkM
    rw [hDecF σ k hk hkM]
    have : (frS σ).zero = ZF σ := (hZ σ).symm
    rw [this]

end FramesMate

end SkewRestorationBash
