-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionChannelFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionChannelFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionChannelFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelExpand

/-!
# The flag hypotheses of the four channels

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`): the two profile
hypotheses `ha`, `hb` of `e_globalScalar_channels` reduce to the two native flags.  The first
coordinate `ξ₀` of the profile of a connected skew diagram is its span, and the last coordinate
`ζ` of any profile is zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-- The span of a connected skew diagram is the first coordinate of its profile. -/
theorem span_eq_cellProfile_xi {D : Diagram} (hD : IsConnectedSkew D) :
    (span D : ℤ) = (cellProfile D).2.xi 0 := by
  obtain ⟨n, P, v, h⟩ := hD.exists_profile
  rw [cellProfile_of_eq_translate h, h, span_translate, Profile.span_cells]

/-- The last `ζ` coordinate of a profile of any diagram is zero. -/
theorem cellProfile_zeta_last (D : Diagram) :
    (cellProfile D).2.zeta (Fin.last _) = 0 := Profile.zeta_last _

variable {μ : MarkedInner} {s t : ℤ} {V : Diagram}

/-- The row flag `ha` of `e_globalScalar_channels` from the native flag. -/
theorem eRows_flag_xi (hl : μ.IsLegal) (hV : IsConnectedSkew V) (q : Fin (eIM μ V).card)
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width) :
    eRows (μ := μ) (s := s) V (Sum.inl q) = (cellProfile (μ.compose V)).2.xi 0 := by
  rw [← span_eq_cellProfile_xi (hl.isConnectedSkew_compose hV), MarkedInner.span_compose hV hl]
  rw [mul_comm]; exact hqflag

/-- The column flag `hb` of `e_globalScalar_channels` from the native flag. -/
theorem eCols_flag_zeta (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) (p : Fin (eIM μ V).card)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0) :
    eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _) := by
  rw [cellProfile_zeta_last]; exact hflag

end SkewRibbonRecognition
