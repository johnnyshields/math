-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndpointScalarExact.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndpointScalarExact.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndpointScalarExact.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.TopQuotientEq

/-!
# The endpoint scalar identity in the form `EndpointSpliceScalar`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-scalar`).

At an ordinary landing with contact phases `(v, 0)` and `δ > 0`, the conclusion of
`EndpointSpliceScalar` follows from the tail identity `h6` at `(v, 0)` and the equality
`C_{W,δ} = G_{W,δ}`; the top quotients `[H G_J]_N = [H C_J]_N` agree unconditionally
(`top_right_eq_left`).  `coeff_eq_zero_of_width` supplies `C_{W,δ} = G_{W,δ}` at `w = 0`
(`δ = v`), and `hCG_of_cofactor_eq` at `w > 0` from `A_{w,0}(W) = A_{v,δ}(W)`.

* `isUnit_properMatrix_frac`: the proper corner is invertible over the letters of `Λ`.
* `hCG_of_w_zero`, `hCG_of_cofactor_eq`: the two sources of `C_{W,δ} = G_{W,δ}`.
* `endpoint_scalar_exact`: the exact statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

theorem isUnit_properMatrix_frac {n : ℕ} (P : Profile n) :
    IsUnit (properMatrixOf fracLetters (betaDiagramOf P)).det := by
  rw [properMatrix_frac_eq, isUnit_iff_ne_zero]
  have h1 := SkewGluing.det_jtMatrix_ne_zero (properRows_strictAnti P)
    (properCols_strictAnti P) (fun i => P.zeta_le_xi_succ i)
  have h2 : (jtF (properRows P) (properCols P)).det = algebraMap Lambda (FractionRing Lambda)
      (SkewGluing.jtMatrix (properRows P) (properCols P)).det := (RingHom.map_det _ _).symm
  rw [h2]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr h1

section Ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
  (hph : μ.IsPhases (μ.width : ℤ) 0) (hW : μ.W.Nonempty)
include hl hc hph hW

/-- At `w = 0` (`δ = v`) both degree-`δ` coefficients of the coframes of `W` vanish. -/
theorem hCG_of_w_zero :
    (leftCoframe fracLetters (cellProfile μ.W).2).coeff μ.width =
      (rightCoframe fracLetters (cellProfile μ.W).2).coeff μ.width := by
  have hWc := pivot_connected_W hl hc hph hW
  have hxiW : (cellProfile μ.W).2.xi 0 = (μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  have hge : ∀ P : Profile (cellProfile μ.W).1, P.xi 0 = (μ.width : ℤ) →
      (rightCoframe fracLetters P).coeff μ.width = 0 := fun P hP => by
    unfold rightCoframe
    refine coframeOf_coeff_ge fracLetters (betaDiagramOf P) (betaDiagramOf_isNorm P) _ ?_
    change (P.xi 0).toNat ≤ μ.width
    omega
  rw [hge _ hxiW]
  change (rightCoframe fracLetters (cellProfile μ.W).2.rotate).coeff μ.width = 0
  exact hge _ (by rw [Profile.xi_rotate]; simp [Profile.zeta_last]; exact hxiW)

/-- At `w > 0` the cofactor equality `A_{w,0}(W) = A_{v,δ}(W)` gives `C_{W,δ} = G_{W,δ}`. -/
theorem hCG_of_cofactor_eq {d : ℕ} (hd0 : 0 < d)
    (h : markCofactor μ.W ((μ.width : ℤ) - d) 0 = markCofactor μ.W μ.width d) :
    (leftCoframe fracLetters (cellProfile μ.W).2).coeff d =
      (rightCoframe fracLetters (cellProfile μ.W).2).coeff d := by
  have hWc := pivot_connected_W hl hc hph hW
  have hxiW : (cellProfile μ.W).2.xi 0 = (μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  refine coeff_left_eq_right_of_cofactor_eq _ hd0 ?_
  rw [hxiW]
  exact h

set_option maxHeartbeats 800000 in
/-- **The endpoint scalar identity, in the exact form of `EndpointSpliceScalar`**, at contacts
`(v, 0)` with `0 < d = δ ≤ v`: from the tail identity `h6` and `C_{W,δ} = G_{W,δ}`. -/
theorem endpoint_scalar_exact {d : ℕ} (hdv : d ≤ μ.width)
    (hCG : (leftCoframe fracLetters (cellProfile μ.W).2).coeff d =
      (rightCoframe fracLetters (cellProfile μ.W).2).coeff d)
    (h6 : PowerSeries.coeff (span μ.E + d) (seriesOf fracLetters *
      ((coframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2)) (d + 1) -
        leftCoframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2) *
          Endpoints.truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2)) (d + 1) :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0) :
    PowerSeries.coeff (span μ.E + d) (seriesOf fracLetters *
      ((coframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile μ.W).2)) d -
        leftCoframeOf fracLetters (betaDiagramOf (cellProfile μ.E).2) *
          Endpoints.truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile μ.W).2)) d :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0 := by
  have eE := leftCoframe_eq_leftCoframeOf fracLetters (cellProfile μ.E).2
    (isUnit_properMatrix_frac _)
  have eW := leftCoframe_eq_leftCoframeOf fracLetters (cellProfile μ.W).2
    (isUnit_properMatrix_frac _)
  rw [← eE] at h6
  rw [← eE, ← eW]
  have hxiE : (cellProfile μ.E).2.xi 0 = (span μ.E : ℤ) := (span_eq_xi_zero hl.1.1).symm
  refine endpoint_scalar_of_tail hl hc hph hW hdv hCG ?_ h6
  have := top_right_eq_left (cellProfile μ.E).2
  rw [hxiE, Int.toNat_natCast] at this
  exact this

end Ordinary

end SkewRibbonRecognition
