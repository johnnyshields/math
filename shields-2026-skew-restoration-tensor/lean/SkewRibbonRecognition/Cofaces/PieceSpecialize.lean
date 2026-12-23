-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PieceSpecialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PieceSpecialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PieceSpecialize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PieceGeneric
import SkewRibbonRecognition.Cofaces.MixedSpecialize
import SkewRibbonRecognition.Cofaces.MixedTwistGraded

/-!
# A vanishing cutoff piece specializes to a vanishing expression

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the cutoff piece
of the landing is the value at the returned letters of an explicit polynomial expression
(`piecePoly`) in the lifted array, the lifted Jacobi current and the polynomial representatives of
the weight components of the response and of `∂T`.  The letters being independent, a vanishing
piece is a vanishing polynomial, and so it vanishes under every ring map `ν` into any ring.

* `repPoly`, `jacPoly`, `piece_specialize`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial PowerSeries

variable {L : LandingData}

/-- The chosen polynomial representative of `[u^p]ψ(x)`. -/
noncomputable def repPoly (L : LandingData) (s : ℕ) (x : CoordField (FineCoords L)) (p : ℕ) :
    MvPolynomial ℕ+ (CoordField (FineCoords L)) :=
  Classical.choose (graded_mixedTwistMap (L := L) s x p)

theorem repPoly_spec (s : ℕ) (x : CoordField (FineCoords L)) (p : ℕ) :
    IsWeightedHomogeneous retWt (repPoly L s x p) p ∧
      MvPolynomial.eval₂ (fineMap L) (returnedLetters L) (repPoly L s x p) =
        PowerSeries.coeff p (mixedTwistMap L s x) :=
  Classical.choose_spec (graded_mixedTwistMap (L := L) s x p)

/-- The polynomial of the letter sequence `l ↦ R_l` (zero for `l < 1`). -/
noncomputable def letterPolyZ (L : LandingData) (l : ℤ) :
    MvPolynomial ℕ+ (CoordField (FineCoords L)) :=
  if h : 1 ≤ l then MvPolynomial.X ⟨l.toNat, by omega⟩ else 0

/-- The explicit polynomial of the Jacobi current `J_b`. -/
noncomputable def jacPoly (L : LandingData) (s b : ℕ) : MvPolynomial ℕ+ (CoordField (FineCoords L)) :=
  jacobiForm (arrPoly L s) (letterPolyZ L) L.M b

theorem eval₂_jacPoly (s b : ℕ) :
    MvPolynomial.eval₂ (fineMap L) (returnedLetters L) (jacPoly L s b) =
      jacobiForm (mixedArray L s)
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b := by
  have h := jacobiForm_map (MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L)) (arrPoly L s)
    (letterPolyZ L) L.M b
  simp only [MvPolynomial.coe_eval₂Hom] at h
  unfold jacPoly
  rw [h]
  unfold jacobiForm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [arrPoly_eval]
  congr 2
  unfold letterPolyZ
  by_cases hl : 1 ≤ (j : ℤ) - k + b - 1
  · simp only [hl, dif_pos, if_true]
    exact MvPolynomial.eval₂_X _ _ _
  · simp [hl]

/-- **A vanishing cutoff piece specializes to a vanishing expression.** -/
theorem piece_specialize (s a τ : ℕ) (Ff dT : ℕ → CoordField (FineCoords L)) (q' : ℕ)
    (h0 : secondCutoffPiece L s a τ Ff dT q' = 0)
    {E : Type*} [CommRing E] (ν : MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* E) :
    pieceG L.M a τ (fun j k => ν (arrPoly L s j k)) (fun b => ν (jacPoly L s b))
      (fun q p => ν (repPoly L s (Ff q) p)) (fun q p => ν (repPoly L s (dT q) p)) q' = 0 := by
  set φ := MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L) with hφ
  have hinj : Function.Injective φ := returnedLetters_independent
  have key : φ (pieceG L.M a τ (arrPoly L s) (jacPoly L s) (fun q p => repPoly L s (Ff q) p)
      (fun q p => repPoly L s (dT q) p) q') = 0 := by
    rw [pieceG_map]
    rw [secondCutoffPiece_eq_pieceG] at h0
    rw [← h0]
    congr 1
    · funext j k; exact arrPoly_eval s j k
    · funext b; exact eval₂_jacPoly s b
    · funext q p; exact (repPoly_spec s (Ff q) p).2
    · funext q p; exact (repPoly_spec s (dT q) p).2
  have hz : pieceG L.M a τ (arrPoly L s) (jacPoly L s) (fun q p => repPoly L s (Ff q) p)
      (fun q p => repPoly L s (dT q) p) q' = 0 := hinj (by rw [key, map_zero])
  have := congrArg ν hz
  rw [pieceG_map, map_zero] at this
  exact this

end SkewRibbonRecognition.Comparison
