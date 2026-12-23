-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedLetterEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedLetterEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedLetterEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Cofaces.AdjugateProper
import SkewRibbonRecognition.Completion.LineDeckBridge

/-!
# The coherent matrix at the mixed point is the Jacobi-Trudi matrix of the mixed letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` (the actual coarse
alphabet): evaluating the coherent letters at the mixed point `ρ ↦ -G'_s`, `x_ℓ ↦ R_ℓ` gives the
letter sequence `hMix 0 = -G'_s`, `hMix ℓ = R_ℓ`.  So the evaluated coherent matrix and its
adjugate are `fullMatrixOf hMix` and its adjugate, the objects of `adjugate_eq_coframes`.

* `hMix`, `evalOne_coherentLetter_hMix`, `evalOne_adjugate_coherent`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity.Coframe Matrix

variable {L : LandingData}

/-- The mixed letter sequence: `H_0 = ρ = -G'_s`, `H_ℓ = R_ℓ`. -/
noncomputable def hMix (L : LandingData) (s : ℕ) : ℕ → CoordField (LandingCoords L) :=
  fun k => if k = 0 then -landingX L (.inr (.inr (.inl (.inr s)))) else landingR L k

theorem evalOne_coherentLetter_hMix (s : ℕ) (l : ℤ) :
    evalOne (landingEvMix L s) (coherentLetter l) = letterOf (hMix L s) l := by
  by_cases hneg : l < 0
  · simp [letterOf, hneg, coherentLetter]
  by_cases h0 : l = 0
  · subst h0
    simp only [letterOf, lt_self_iff_false, ite_false, Int.toNat_zero, hMix, coherentLetter,
      dite_false, dite_true, evalOne_C]
    simp [landingEvMix_rho]
  · have hpos : 0 < l.toNat := by omega
    have hl : (l.toNat : ℤ) = l := by omega
    have := evalOne_coherentLetter_mix L s l.toNat (by omega)
    rw [hl] at this
    simp only [letterOf, hneg, ite_false, hMix, show l.toNat ≠ 0 by omega]
    exact this

theorem evalOne_coherentMatrix_hMix (s : ℕ) {n : ℕ} (P : Profile n) :
    (evalOne (landingEvMix L s)).mapMatrix (coherentMatrix P) =
      fullMatrixOf (hMix L s) (betaDiagramOf P) := by
  ext i j
  simp [fullMatrixOf, coherentMatrix, betaDiagramOf, evalOne_coherentLetter_hMix]

theorem evalOne_adjugate_coherent (s : ℕ) {n : ℕ} (P : Profile n) (c r : Fin (n + 1)) :
    evalOne (landingEvMix L s) (adjugate (coherentMatrix P) c r) =
      adjugate (fullMatrixOf (hMix L s) (betaDiagramOf P)) c r := by
  have h2 := congrFun (congrFun (RingHom.map_adjugate (evalOne (landingEvMix L s))
    (coherentMatrix P)) c) r
  change evalOne (landingEvMix L s) _ = _ at h2
  rw [h2, evalOne_coherentMatrix_hMix]

end SkewRibbonRecognition.Comparison
