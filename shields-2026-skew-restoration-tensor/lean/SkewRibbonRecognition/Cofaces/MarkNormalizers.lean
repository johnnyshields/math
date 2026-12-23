-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MarkNormalizers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MarkNormalizers.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MarkNormalizers.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Sources

/-!
# The returned normalizations of a mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:transpose`, `ph:ordinary-two-copy`): the normalizations
`g_t = Γ / A_{s,0}(W)` and `g_t^* = Γ / A_{v,t}(W)` with `Γ = A_{s,t}(W)`, read off the signed
cofactors `A_{i,j}(W)` of the end copy `W` of a mark.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewRibbonRecognition.Comparison SkewGluing

/-- `Γ = A_{s,t}(W)`. -/
noncomputable def markGamma (W : Diagram) (s t : ℤ) : Lambda := markCofactor W s t

/-- The lower normalization `g_t = Γ / A_{s,0}(W)` over the fraction field of `Λ`. -/
noncomputable def lowerNormalizer (W : Diagram) (s t : ℤ) : FractionRing Lambda :=
  algebraMap Lambda (FractionRing Lambda) (markGamma W s t) /
    algebraMap Lambda (FractionRing Lambda) (markCofactor W s 0)

/-- The upper normalizer `g_t^* = Γ / A_{v,t}(W)` for a mark of period `v`. -/
noncomputable def upperNormalizer (W : Diagram) (s t v : ℤ) : FractionRing Lambda :=
  algebraMap Lambda (FractionRing Lambda) (markGamma W s t) /
    algebraMap Lambda (FractionRing Lambda) (markCofactor W v t)

end SkewRibbonRecognition
