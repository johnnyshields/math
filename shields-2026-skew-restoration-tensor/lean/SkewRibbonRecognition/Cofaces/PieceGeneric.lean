-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PieceGeneric.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PieceGeneric.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PieceGeneric.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedSecondCutoffs

/-!
# The cutoff piece over an arbitrary ring of data

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the order-`q'`
piece of the cutoff equation is a fixed polynomial expression `pieceG` in the array, the
Jacobi current and the `q'`-th components of the response and of `∂T`.  It commutes with ring
maps, so a vanishing piece in the landing field specializes to a vanishing expression in any
target ring once the data are polynomials in the returned letters.

* `pieceG`, `jacobiForm_map`, `pieceG_map`, `secondCutoffPiece_eq_pieceG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Finset

section Generic

variable {T T' : Type*} [CommRing T] [CommRing T']

/-- The order-`q'` piece, over arbitrary data. -/
def pieceG (M a τ : ℕ) (arr : ℕ → ℕ → T) (jac : ℕ → T) (R1 R2 : ℕ → ℕ → T) (q' : ℕ) : T :=
  (if τ ≤ q' then
    ∑ j ∈ Icc 1 M, ∑ k ∈ range M,
      arr j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0)) *
        (-(if ((q' - τ : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
          R1 (q' - τ) (((j : ℤ) + a - k - (q' - τ : ℕ)).toNat) else 0)))
   else 0)
  + ∑ m ∈ range (a + 1), (if q' ≤ m then R2 q' (m - q') else 0) * jac (a - m + 1 + τ)

theorem jacobiForm_map (φ : T →+* T') (a : ℕ → ℕ → T) (R : ℤ → T) (M b : ℕ) :
    φ (jacobiForm a R M b) = jacobiForm (fun j k => φ (a j k)) (fun l => φ (R l)) M b := by
  unfold jacobiForm
  simp only [map_sum, map_mul, map_sub, apply_ite φ, map_one, map_zero]

theorem pieceG_map (φ : T →+* T') (M a τ : ℕ) (arr : ℕ → ℕ → T) (jac : ℕ → T)
    (R1 R2 : ℕ → ℕ → T) (q' : ℕ) :
    φ (pieceG M a τ arr jac R1 R2 q') =
      pieceG M a τ (fun j k => φ (arr j k)) (fun b => φ (jac b)) (fun q p => φ (R1 q p))
        (fun q p => φ (R2 q p)) q' := by
  unfold pieceG
  by_cases h : τ ≤ q'
  · simp only [h, if_true, map_add, map_sum, map_mul, map_sub, map_neg, apply_ite φ, map_one, map_zero]
  · simp only [h, if_false, map_add, map_sum, map_mul, map_sub, map_neg, apply_ite φ, map_one,
      map_zero]

end Generic

variable {L : LandingData}

theorem secondCutoffPiece_eq_pieceG (s a τ : ℕ) (Ff dT : ℕ → CoordField (FineCoords L)) (q' : ℕ) :
    secondCutoffPiece L s a τ Ff dT q' =
      pieceG L.M a τ (mixedArray L s)
        (fun b => jacobiForm (mixedArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b)
        (fun q p => PowerSeries.coeff p (mixedTwistMap L s (Ff q)))
        (fun q p => PowerSeries.coeff p (mixedTwistMap L s (dT q))) q' := by
  unfold secondCutoffPiece pieceG
  rfl

end SkewRibbonRecognition.Comparison
