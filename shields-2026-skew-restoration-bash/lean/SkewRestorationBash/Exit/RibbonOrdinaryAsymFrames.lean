/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBands
import SkewRestorationBash.OrdinaryRemoteComplete

/-!
# The calibrated native frames at the interior pins

The remote return on the original marked grid needs, for the mate and for the source, one
calibrated native edge frame per direction.  Such a frame is a regular zero reference and a
Toeplitz connection at the specialized pole, with the incoming and outgoing receipts, such that
every interior marked band decomposes over it.  The statement of that existence is fixed here,
and the remote return is shown to consume exactly it.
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

/-- The calibrated frames: for each direction of the mate and of the source, a native edge frame
over the common tensor, with Toeplitz connection, over which every interior marked band
decomposes with the given bit allocations and defect. -/
def OrdinaryCalibratedPinFrames {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (e : L[X] →+* CohField) (α : L) (ρ : Vec CohField) (R : Mat CohField)
    (b bF : Bool → ℕ → Bool) (X : ℕ → Mat CohField) : Prop :=
  ∃ A AF : Bool → RemoteNativeEdgeFrame (w := w) e α (ordinaryStrideShift CohField (w + 1) w)
      (Matrix.vecMulVec (e₀ CohField) ρ) R,
    (∀ σ, (A σ).connection =
      Shields.toeplitzLower (columnCoefficients ((A σ).zero *ᵥ eₜ CohField)) (w + 1)) ∧
    (∀ σ, (AF σ).connection =
      Shields.toeplitzLower (columnCoefficients ((AF σ).zero *ᵥ eₜ CohField)) (w + 1)) ∧
    (∀ σ k, 0 < k → k < M → oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
      (A σ).zero - eloopBit (b σ k) •
        ((e (Polynomial.X - C α))⁻¹ • Matrix.vecMulVec (e₀ CohField) ρ) +
        (if σ then -X k else X k)) ∧
    (∀ σ k, 0 < k → k < M → oneTailBand (oneTailOriginalRead F hF hNF σ) p w k =
      (AF σ).zero - eloopBit (bF σ k) •
        ((e (Polynomial.X - C α))⁻¹ • Matrix.vecMulVec (e₀ CohField) ρ))

/-- The remote return consumes exactly the frames statement: given it, and the remaining
pole-value, bit and weak-flag data, the northeast defect vanishes at every interior index. -/
theorem ordinary_remote_return_of_calibrated_frames {F H : Diagram} {N M p a : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (e : L[X] →+* CohField) (he : Function.Injective e) (α : L)
    (b bF : Bool → ℕ → Bool) (X₀ : ℕ → Mat L) (X : ℕ → Mat CohField)
    (ρ : Vec CohField) (ρ₀ : Vec L) (hρ : ρ (Fin.last w) = 1) (hρ₀ : ρ₀ (Fin.last w) = 1)
    (R : Mat CohField)
    (hFrames : OrdinaryCalibratedPinFrames (M := M) (p := p) hF hH hNF hNH e α ρ R b bF X)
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
    ∀ j, 0 < j → j < M → ∀ i k : Seat, i ≤ k → X j i k = 0 := by
  obtain ⟨A, AF, hConn, hConnF, hD, hDF⟩ := hFrames
  exact ordinary_original_remote_marked_return hF hH hWhole hNF hNH hN hp cF cFr cH cHr e he α
    b bF X₀ X ρ ρ₀ hρ hρ₀ R A AF hConn hConnF hU hValues hZeroCorner ha haM hAs hReflect hCount
    hWeak hD hDF

end SkewRestorationBash
