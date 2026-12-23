-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Charts/Corner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Charts/Corner.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Charts/Corner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.StrictArea
import CornerGluing.InteriorCofactor

/-!
# The extreme cofactor

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Marked charts and strict
descent" (`sec:charts`, `eq:corner`).

For a connected diagram `S` of span `N` with `r` rows, the partial derivative of `s_S` with respect
to `h_N` is `(-1)^(r-1)` times the Schur function of the interior `S⁻ = {x ∈ S : x + e ∈ S}`, the
product of the functions of its connected components.  Since `s_S` is linear in `h_N`, the
partial derivative is the coefficient `[h_N] s_S`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- The cell Schur function of a skew diagram agrees with the cofactor API's. -/
theorem cellSchur_eq_corner_skew {D : Diagram} (hs : SkewGluing.IsSkew D)
    (hs' : CornerGluing.IsSkew D) : SkewGluing.cellSchur D = CornerGluing.cellSchur D hs' := by
  have hE : SkewGluing.edgeComponents D = CornerGluing.edgeComponents D := rfl
  unfold SkewGluing.cellSchur CornerGluing.cellSchur
  rw [hE, ← Finset.prod_attach]
  refine Finset.prod_congr rfl fun C _ => ?_
  have hC : SkewGluing.IsConnectedSkew C.1 := by
    refine SkewGluing.isConnectedSkew_component hs ?_
    exact hE.symm.subst (motive := fun S => C.1 ∈ S) C.2
  rw [SkewGluing.connectedSchur_of_isConnectedSkew hC, ← SkewGluing.cellSchur_of_isConnectedSkew hC,
    SkewRibbonPeriod.cellSchur_eq_corner hC, CornerGluing.cellSchur_eq_connected hC]

/-- **`eq:corner`.**  The partial derivative of `s_S` with respect to `h_N`, `N = N_S`, is
`(-1)^(r(S)-1)` times the Schur function of the interior `S⁻`. -/
theorem corner_cofactor {S : Diagram} (hS : IsConnectedSkew S) (hN : 0 < span S) :
    MvPolynomial.pderiv (⟨span S, hN⟩ : ℕ+) (cellSchur S) =
      (-1 : Lambda) ^ (numRows S - 1) * cellSchur (SkewRibbonPeriod.interior S) := by
  obtain ⟨n, P, v, hv⟩ := hS.exists_profile
  have hrows : numRows S = n + 1 := by
    rw [hv]; exact numRows_translate_cells P v
  have hspan : ((span S : ℕ) : ℤ) = P.xi 0 := by
    rw [hv, span_translate]; exact Profile.span_cells P
  have hcg := CornerGluing.pderiv_cellSchur_eq_interiorSchur hS (SkewRibbonPeriod.toCornerProfile P)
    v hv
  have htop : (SkewRibbonPeriod.toCornerProfile P).topVar = ⟨span S, hN⟩ := by
    apply PNat.coe_injective
    apply Nat.cast_injective (R := ℤ)
    rw [CornerGluing.Profile.topVar_coe]
    exact hspan.symm
  rw [htop, ← SkewRibbonPeriod.cellSchur_eq_corner hS] at hcg
  refine hcg.trans ?_
  rw [hrows, Nat.add_sub_cancel]
  congr 1
  exact (cellSchur_eq_corner_skew (CornerGluing.IsSkew.interior hS.1) _).symm

end SkewRibbonRecognition
